"""Hermetic exact computation for Rosnes-Helmling Conjecture 1.

Everything here is exact integer or rational arithmetic run outside Lean.
For odd primes p <= 19, the numbers of all valid classes and of raw valid
symmetric classes are also proved in Lean. This script recounts these two by
two other routes (a shortest-path DP run on each of the 2^(p-1) masks with
m(0) = 0, and the reduced lower-subset sum). The unique counts in Table III of
arXiv:1708.06959v2 also need its Proposition 4, which is cited and is not in
Lean; the script checks the relabeling identity used there. The almost
doubly-symmetric row of Table III is not recounted. The script also runs an
exhaustive tight-rank audit of the main
equivalence over every valid class for small (p, d), and the p = 11 length-3
versus length-4 validity example.
"""

# Standard Library
from fractions import Fraction
import json
from pathlib import Path

# First Party
from ouropen_emit import Emitter

INF = 10**9
ODD_PRIMES = [3, 5, 7, 11, 13, 17, 19]
# Table III of arXiv:1708.06959v2, odd-prime columns.
T3_VALID = [3, 7, 17, 109, 261, 1621, 4085]
T3_UNIQUE_VALID = [2, 6, 16, 108, 260, 1620, 4084]
T3_UNIQUE_SYM = [1, 2, 4, 10, 16, 31, 46]
# (p, d) pairs of the exhaustive rank audit over every valid class.
RANK_AUDIT = [(3, 3), (5, 3), (7, 3), (11, 3), (13, 3), (3, 4), (5, 4),
              (7, 4), (11, 4), (3, 5), (5, 5), (7, 5), (3, 6), (5, 6)]


def t0_vec(p: int, mask: tuple[int, ...]) -> list[int]:
    return [j + mask[j] * p for j in range(p)]


def is_symmetric(p: int, t0: list[int]) -> bool:
    tmax = max(t0)
    sigma = t0.index(tmax)
    return all(t0[x] + t0[(sigma - x) % p] == tmax for x in range(p))


def is_subadditive(p: int, t0: list[int]) -> bool:
    """t0(x + y) <= t0(x) + t0(y) for all x, y (eq. subadd)."""
    for x in range(p):
        tx = t0[x]
        for y in range(x, p):
            if t0[(x + y) % p] > tx + t0[y]:
                return False
    return True


def is_valid_general_dp(p: int, mask: tuple[int, ...]) -> bool:
    """All-length validity by a shortest-path DP over Z/pZ.

    The prefix symbol c_i costs tmax - t0(c_i + sigma) >= 0 and the zero
    symbol costs 0. Order and zeros do not affect cost or sum, and zeros
    pad any prefix to length >= 2. Validity means that every path to the
    prefix sum -z costs at least t0(z), for every z. Distances are tentative.
    A violating path suffices for rejection even before a distance update.
    """
    if mask[0] != 0:
        return False
    t0 = [j + mask[j] * p for j in range(p)]
    tmax = max(t0)
    sigma = t0.index(tmax)
    costs = [tmax - t0[(j + sigma) % p] for j in range(p)]
    # First check the length-three words (-z, 0, z) for nonzero z.
    for z in range(1, p):
        if costs[p - z] < t0[z]:
            return False
    dist = costs[:]
    dist[0] = 0
    for _ in range(p - 1):
        changed = False
        for u in range(1, p):
            du = dist[u]
            for j in range(1, p):
                v = u + j
                if v >= p:
                    v -= p
                nd = du + costs[j]
                if nd < dist[v]:
                    if v != 0 and nd < t0[p - v]:
                        return False
                    dist[v] = nd
                    changed = True
        if not changed:
            break
    return all(dist[(-z) % p] >= t0[z] for z in range(p))


def valid_masks_exact(p: int) -> list[int]:
    """Bit codes b (m(j) = bit j-1 of b) of every all-length valid class.

    Enumerates m = 0 plus every mask passing the necessary length-3
    reflection bound t0(a) + t0(sigma - a) <= t0(sigma) (lem:reflect-bound):
    for the unique maximizer sigma = max{j : m(j) = 1}, m(j) = 0 for all
    j > sigma, m(sigma / 2) = 0 when sigma is even, and m(a) + m(sigma - a)
    <= 1 for 1 <= a < sigma - a. Any mask failing this bound violates
    validity at d = 3 on (-a, 0, a) with slack +p > 0. Every surviving
    mask is then decided by is_valid_general_dp. table_row repeats the
    decision on all 2^(p-1) masks, without this filter.
    """
    out: list[int] = [0]
    for sigma in range(1, p):
        pairs = [(a, sigma - a) for a in range(1, (sigma + 1) // 2)]
        mask = [0] * p
        mask[sigma] = 1

        def rec(idx: int, code: int) -> None:
            if idx == len(pairs):
                if is_valid_general_dp(p, tuple(mask)):
                    out.append(code)
                return
            a, b = pairs[idx]
            rec(idx + 1, code)
            mask[a] = 1
            rec(idx + 1, code | (1 << (a - 1)))
            mask[a] = 0
            mask[b] = 1
            rec(idx + 1, code | (1 << (b - 1)))
            mask[b] = 0

        rec(0, 1 << (sigma - 1))
    out.sort()
    return out


def reduced_census(p: int) -> tuple[int, int, list[int]]:
    """Valid count, valid symmetric count and subsets per peak, from lem:reduced.

    For each peak s < p and each B inside {1, ..., h}, h = (s - 1) // 2, let M
    be the additive monoid generated by B. If s is in M there is no valid mask.
    Otherwise there are 2^n, n = #{1 <= j <= h : j not in M}, and one of them is
    symmetric exactly when s is odd and |B| + n = h. The zero mask adds one.
    """
    valid = sym = 1
    subsets = []
    for s in range(1, p):
        h = (s - 1) // 2
        subsets.append(1 << h)
        for code in range(1 << h):
            gens = [j for j in range(1, h + 1) if (code >> (j - 1)) & 1]
            reach = [True] + [False] * s
            for x in range(1, s + 1):
                reach[x] = any(g <= x and reach[x - g] for g in gens)
            if reach[s]:
                continue
            n = sum(1 for j in range(1, h + 1) if not reach[j])
            valid += 1 << n
            sym += s % 2 == 1 and len(gens) + n == h
    return valid, sym, subsets


def mask_of(p: int, code: int) -> tuple[int, ...]:
    return tuple([0] + [(code >> k) & 1 for k in range(p - 1)])


def tight_words(p: int, d: int, mask: tuple[int, ...]):
    """Max slack, all tight codewords and the codeword count of C_d."""
    t0 = t0_vec(p, mask)
    tmax = max(t0)
    sigma = t0.index(tmax)
    t_sig = [t0[(j + sigma) % p] - tmax for j in range(p)]
    max_slack = -INF
    total = 0
    tight: list[tuple[int, ...]] = []

    def rec(pos: int, s_mod: int, slack: int, prefix: list[int]) -> None:
        nonlocal max_slack, total
        if pos == d - 1:
            total += 1
            last = (-s_mod) % p
            sl = slack + t0[last]
            max_slack = max(max_slack, sl)
            if sl == 0:
                tight.append(tuple(prefix + [last]))
            return
        for sym in range(p):
            prefix.append(sym)
            rec(pos + 1, (s_mod + sym) % p, slack + t_sig[sym], prefix)
            prefix.pop()

    rec(0, 0, 0, [])
    return max_slack, tight, total


def rank_over_q(p: int, d: int, words) -> int:
    """Exact rank over Q of the tight codeword differences.

    The zero-symbol column of each position equals minus the sum of the
    other p - 1 columns, so d(p - 1) columns carry the full rank.
    """
    ncols = d * (p - 1)
    pivots: dict[int, list[Fraction]] = {}
    for w in words:
        row = [Fraction(0)] * ncols
        for i, sym in enumerate(w):
            if sym != 0:
                row[i * (p - 1) + (sym - 1)] = Fraction(1)
        for col in range(ncols):
            val = row[col]
            if val == 0:
                continue
            if col in pivots:
                prow = pivots[col]
                for k in range(col, ncols):
                    row[k] -= val * prow[k]
            else:
                pivots[col] = [x / val for x in row]
                break
    return len(pivots)


def tight_rank_exact(p: int, d: int, mask: tuple[int, ...]):
    max_slack, tight, total = tight_words(p, d, mask)
    return max_slack, len(tight), rank_over_q(p, d, tight), total


def symmetric_masks(p: int) -> list[tuple[int, ...]]:
    """The 2^((p-1)/2) candidates of Lemma 7(3) of arXiv:1708.06959v2.

    Either m = 0, or sigma is odd with m(i) + m(sigma - i) = 1 for
    0 <= i <= sigma and m(i) = 0 for i > sigma.
    """
    out: list[tuple[int, ...]] = [tuple([0] * p)]
    for sigma in range(1, p, 2):
        half = (sigma - 1) // 2
        for bits in range(1 << half):
            m = [0] * p
            m[sigma] = 1
            for idx in range(half):
                i = idx + 1
                if (bits >> idx) & 1:
                    m[i] = 1
                else:
                    m[sigma - i] = 1
            out.append(tuple(m))
    return out


def alternating(p: int) -> tuple[int, ...]:
    return tuple(j % 2 for j in range(p))


def table_row(p: int) -> dict:
    """One odd-prime row of Table III plus the Case A / Case B split."""
    sym = symmetric_masks(p)
    if len(sym) != 1 << ((p - 1) // 2):
        raise AssertionError(f'symmetric candidate count at p={p}')
    valid_codes = valid_masks_exact(p)
    valid_set = {mask_of(p, c) for c in valid_codes}
    # The DP on every mask, m = 0 and those the reflection bound excludes too.
    for code in range(1 << (p - 1)):
        m = mask_of(p, code)
        if is_valid_general_dp(p, m) != (m in valid_set):
            raise AssertionError(f'validity mismatch at p={p}, m={m}')
    valid_sym = [m for m in sym if m in valid_set]
    for m in sym:
        t0 = t0_vec(p, m)
        if not is_symmetric(p, t0):
            raise AssertionError(f'Lemma 7(3) candidate not symmetric: {m}')
        if is_subadditive(p, t0) != (m in valid_set):
            raise AssertionError(f'subadditivity != validity at p={p}: {m}')
    sym_in_valid = sum(1 for m in valid_set if is_symmetric(p, t0_vec(p, m)))
    case_a, case_b = 0, []
    for m in valid_sym:
        t0 = t0_vec(p, m)
        if any(t0[a] + t0[(-a) % p] == p for a in range(1, p)):
            case_a += 1
        elif all(t0[a] + t0[(-a) % p] == 2 * p for a in range(1, p)):
            case_b.append(m)
        else:
            raise AssertionError(f'dichotomy failed at p={p}, m={m}')
    return {
        'p': p,
        'sym_total': len(sym),
        'all_valid': len(valid_codes),
        'unique_valid': len(valid_codes) - 1,
        'sym_in_valid': sym_in_valid,
        'raw_valid_sym': len(valid_sym),
        'unique_valid_sym': len(valid_sym) - 1,
        'case_a': case_a,
        'case_b': len(case_b),
        'case_b_is_alt': case_b == [alternating(p)],
        'valid_codes': valid_codes,
    }


def missing_final_symbol(p: int, tight) -> bool:
    """Some nonzero z never occurs as the final coordinate of a tight word."""
    finals = {w[-1] for w in tight}
    return any(z not in finals for z in range(1, p))


def rank_audit(rows: dict) -> list[dict]:
    """Main equivalence check on every valid class for each (p, d) in RANK_AUDIT."""
    out = []
    for p, d in RANK_AUDIT:
        target = d * (p - 1) - 1
        n_sym = n_nonsym = max_nonsym = 0
        for code in rows[p]['valid_codes']:
            m = mask_of(p, code)
            sl, tight, _ = tight_words(p, d, m)
            if sl != 0:
                raise AssertionError(f'valid class with slack {sl}: {p, d, m}')
            rk = rank_over_q(p, d, tight)
            if is_symmetric(p, t0_vec(p, m)):
                n_sym += 1
                if rk != target:
                    raise AssertionError(f'symmetric non-facet: {p, d, m, rk}')
            else:
                n_nonsym += 1
                max_nonsym = max(max_nonsym, rk)
                if rk >= target or not missing_final_symbol(p, tight):
                    raise AssertionError(f'non-symmetric facet: {p, d, m}')
        out.append({'p': p, 'd': d, 'target': target, 'sym': n_sym,
                    'nonsym': n_nonsym, 'max_nonsym_rank': max_nonsym})
    return out


def main() -> None:
    e = Emitter()

    # 1. Table III for odd primes p <= 19.
    rows = {p: table_row(p) for p in ODD_PRIMES}
    table = [rows[p] for p in ODD_PRIMES]
    e.check('table3_valid', [r['all_valid'] for r in table] == T3_VALID)
    e.check('table3_unique_valid',
            [r['unique_valid'] for r in table] == T3_UNIQUE_VALID)
    e.check('table3_unique_sym',
            [r['unique_valid_sym'] for r in table] == T3_UNIQUE_SYM)
    e.check('lemma7_census',
            all(r['sym_in_valid'] == r['raw_valid_sym'] for r in table))
    e.check('case_b_is_alternating', all(r['case_b_is_alt'] for r in table))
    reduced = {p: reduced_census(p) for p in ODD_PRIMES}
    e.check('reduced_census_matches_dp', all(
        reduced[r['p']][:2] == (r['all_valid'], r['raw_valid_sym'])
        for r in table))
    subsets = reduced[ODD_PRIMES[-1]][2]

    # 2. Proposition 4 relabeling: t_alt(2j mod p) = 2[j] for every j.
    e.check('prop4_relabel', all(
        t0_vec(p, alternating(p))[(2 * j) % p] == 2 * j
        for p in ODD_PRIMES for j in range(p)))

    # 3. Exhaustive audit of the rank-symmetry equivalence on RANK_AUDIT.
    audit = rank_audit(rows)
    n_sym = sum(a['sym'] for a in audit)
    n_nonsym = sum(a['nonsym'] for a in audit)

    # 4. Exact ranks at p = 3, d = 3 (masks A = 0 and B = (0, 0, 1)).
    m3_sym = (0, 0, 0)
    m3_nonsym = (0, 0, 1)
    sl_a, tw_a, rk_a, _ = tight_rank_exact(3, 3, m3_sym)
    sl_b, tw_b, rk_b, _ = tight_rank_exact(3, 3, m3_nonsym)
    e.check('p3_d3_ranks', (sl_a, tw_a, rk_a, sl_b, tw_b, rk_b)
            == (0, 6, 5, 0, 3, 2))
    e.check('p3_both_valid', is_valid_general_dp(3, m3_sym)
            and is_valid_general_dp(3, m3_nonsym))

    # 5. Every valid class at p = 5, d = 3.
    p5_sym, p5_nonsym = [], []
    for code in rows[5]['valid_codes']:
        m = mask_of(5, code)
        _, tw, rk, _ = tight_rank_exact(5, 3, m)
        (p5_sym if is_symmetric(5, t0_vec(5, m)) else p5_nonsym).append(
            (m, tw, rk))
    e.check('p5_all_valid_counts', (len(p5_sym), len(p5_nonsym)) == (3, 4))
    p5_facet_rk = p5_sym[0][2]
    e.check('p5_all_sym_same_facet_rank',
            all(rk == p5_facet_rk == 11 for _, _, rk in p5_sym))

    # 6. Length-3 versus length-4 validity: p = 11, m(3) = m(4) = 1.
    p_counter = 11
    m11 = tuple(1 if j in (3, 4) else 0 for j in range(p_counter))
    t0_m11 = t0_vec(p_counter, m11)
    e.check('m11_nonsym', not is_symmetric(p_counter, t0_m11))
    e.check('m11_invalid_all_len', not is_valid_general_dp(p_counter, m11))
    sl11, tw11, rk11, tot11 = tight_rank_exact(p_counter, 3, m11)
    e.check('m11_d3_facet_rank', (sl11, tw11, rk11, tot11)
            == (0, 46, 29, p_counter * p_counter))
    sigma11 = t0_m11.index(max(t0_m11))
    t_sig11 = [t0_m11[(j + sigma11) % p_counter] - t0_m11[sigma11]
               for j in range(p_counter)]
    viol_word = (10, 10, 10, 3)
    e.check('m11_viol_codeword', sum(viol_word) % p_counter == 0)
    viol_slack = (sum(t_sig11[x] for x in viol_word[:-1])
                  + t0_m11[viol_word[-1]])
    e.check('m11_viol_slack_11', viol_slack == 11)
    e.check('m11_missing_partner', 13 not in t0_m11)
    # Printed certificate: pair (a, b) is the word (-a, -b, a + b).
    cost11 = [-t_sig11[-a % p_counter] for a in range(p_counter)]
    e.check('m11_printed_tables',
            t0_m11 == [0, 1, 2, 14, 15, 5, 6, 7, 8, 9, 10]
            and cost11 == [0, 1, 13, 14, 15, 5, 6, 7, 8, 9, 10])
    one_sided = [a for a in range(p_counter) if a not in (0, 2)]
    pairs = ([(a, 0) for a in one_sided] + [(0, a) for a in one_sided]
             + [(1, 1)] + [(1, b) for b in range(5, 10)]
             + [(5, 5), (5, 9), (5, 10), (1, 2), (2, 1)])
    cert = [(-a % p_counter, -b % p_counter, (a + b) % p_counter)
            for a, b in pairs]
    _, all_tight, _ = tight_words(p_counter, 3, m11)
    e.check('m11_printed_pairs_tight',
            len(set(cert)) == 29
            and set(cert) <= {tuple(w) for w in all_tight})
    e.check('m11_printed_pairs_rank',
            rank_over_q(p_counter, 3, cert) == 29)
    # Case B is the alternating mask: t(2j) = 2[j] with sigma = -2.
    e.check('case_b_sigma_minus_two', all(
        t0_vec(p, alternating(p)).index(2 * p - 2) == p - 2
        for p in ODD_PRIMES))

    # Structured cache for the figure scripts.
    fig_rows = [{k: v for k, v in r.items() if k != 'valid_codes'}
                for r in table]
    fig_data = {
        'table_rows': fig_rows,
        'rank_audit': audit,
        'p3': {
            'target': 5,
            'sym': {'m': list(m3_sym), 'tw': tw_a, 'rk': rk_a},
            'nonsym': {'m': list(m3_nonsym), 'tw': tw_b, 'rk': rk_b},
        },
        'p5_target': 11,
        'p5_sym': [{'m': list(m), 'tw': tw, 'rk': rk}
                   for m, tw, rk in p5_sym],
        'p5_nonsym': [{'m': list(m), 'tw': tw, 'rk': rk}
                      for m, tw, rk in p5_nonsym],
        'm11': {
            'p': p_counter, 'mask': list(m11), 't0': t0_m11,
            'sigma': sigma11, 'd3_tw': tw11, 'd3_rk': rk11,
            'd3_target': 3 * (p_counter - 1) - 1,
            'd4_word': list(viol_word), 'd4_slack': viol_slack,
        },
    }
    (Path(__file__).resolve().parent / 'spc_facets_data.json').write_text(
        json.dumps(fig_data))

    e.emit('p_max_enum', ODD_PRIMES[-1],
           note='input_param: largest odd prime of the Table III range')
    e.emit('red_subsets_max', max(subsets),
           note='Largest number of lower subsets B for one peak s <= 18')
    e.emit('red_subsets_total', sum(subsets),
           note='Lower subsets B over all peaks s = 1..18')
    e.emit('odd_prime_count', len(ODD_PRIMES),
           note='Count of odd primes checked in the Table III range')
    e.emit('p_counter', p_counter,
           note='input_param: prime p = 11 for the length-3 vs length-4 '
           'validity example')
    e.emit('m11_sigma', sigma11, note='Maximizer sigma of the p = 11 mask')
    e.emit('m11_tmax', t0_m11[sigma11], note='Peak weight t0(sigma) = 15')
    e.emit('m11_d3_codewords', tot11,
           note='All SPC codewords p^2 = 121 at p = 11, d = 3')
    e.emit('m11_d3_tight', tw11, note='Tight codewords at p = 11, d = 3')
    e.emit('m11_d3_rank', rk11,
           note='Exact tight-difference rank 29 = 3(11-1)-1 at d = 3')
    e.emit('m11_d4_slack', viol_slack,
           note='Positive slack on (10,10,10,3) at d = 4')

    e.emit('p3_sym_tight', tw_a, note='Tight codewords, mask A, p=3, d=3')
    e.emit('p3_sym_rank', rk_a, note='Tight-difference rank, mask A')
    e.emit('p3_nonsym_tight', tw_b, note='Tight codewords, mask B, p=3, d=3')
    e.emit('p3_nonsym_rank', rk_b, note='Tight-difference rank, mask B')

    e.emit('p5_valid_sym_cnt', len(p5_sym),
           note='Raw valid symmetric masks at p = 5')
    e.emit('p5_valid_nonsym_cnt', len(p5_nonsym),
           note='Valid non-symmetric masks at p = 5')
    e.emit('p5_max_nonsym_rank', max(rk for _, _, rk in p5_nonsym),
           note='Largest rank among valid non-symmetric masks, p=5, d=3')

    e.emit('rk_pairs', len(audit),
           note='Number of (p, d) pairs in the exhaustive rank audit')
    e.emit('rk_classes', n_sym + n_nonsym,
           note='Valid (p, d, m) instances checked in the rank audit')
    e.emit('rk_sym', n_sym, note='Symmetric instances, all at facet rank')
    e.emit('rk_nonsym', n_nonsym,
           note='Non-symmetric instances, all below facet rank')
    e.emit('rk_dmax', max(a['d'] for a in audit),
           note='input_param: largest length d in the rank audit')
    e.emit('rk_pmax_d3', max(a['p'] for a in audit if a['d'] == 3),
           note='input_param: largest p audited at d = 3')
    e.emit('rk_pmax_d4', max(a['p'] for a in audit if a['d'] == 4),
           note='input_param: largest p audited at d = 4')
    e.emit('rk_pmax_d5', max(a['p'] for a in audit if a['d'] == 5),
           note='input_param: largest p audited at d = 5')
    e.emit('rk_pmax_d6', max(a['p'] for a in audit if a['d'] == 6),
           note='input_param: largest p audited at d = 6')

    for row in table:
        p = row['p']
        e.emit(f't3_sym_tot_p{p}', row['sym_total'],
               note=f'Symmetric candidates 2^((p-1)/2) at p={p}')
        e.emit(f't3_all_val_p{p}', row['all_valid'],
               note=f'All valid basic classes (Table III) at p={p}')
        e.emit(f't3_uniq_val_p{p}', row['unique_valid'],
               note=f'Unique valid classes (Table III) at p={p}')
        e.emit(f't3_raw_sym_p{p}', row['raw_valid_sym'],
               note=f'Raw valid symmetric classes at p={p}')
        e.emit(f't3_uniq_sym_p{p}', row['unique_valid_sym'],
               note=f'Unique valid symmetric classes (Table III) at p={p}')
        e.emit(f't3_casea_p{p}', row['case_a'],
               note=f'Valid symmetric classes in Case A at p={p}')
        e.emit(f't3_caseb_p{p}', row['case_b'],
               note=f'Valid symmetric classes in Case B at p={p}')

    e.save()
    print('ALL CHECKS PASSED')


if __name__ == '__main__':
    main()
