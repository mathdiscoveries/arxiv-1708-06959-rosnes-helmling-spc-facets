"""Generate hero_spc_facets.png (two-panel compact hero for Rosnes-Helmling Conjecture 1)."""

# Standard Library
import json
from pathlib import Path

# Third Party
import matplotlib
matplotlib.use('Agg')
import matplotlib.pyplot as plt
import numpy as np


NAVY = '#1B365D'
TEAL = '#00798C'
CRIMSON = '#C1292E'
AMBER = '#D97706'
SLATE = '#475569'
GRID_COL = '#E2E8F0'


def main() -> None:
    root = Path(__file__).resolve().parent.parent
    data = json.loads((root / 'spc_facets_data.json').read_text())
    rows = data['table_rows']

    plt.rcParams.update({
        'font.family': 'sans-serif',
        'font.sans-serif': ['DejaVu Sans', 'Helvetica', 'Arial'],
        'axes.edgecolor': SLATE,
        'axes.linewidth': 0.8,
        'xtick.color': '#1E293B',
        'ytick.color': '#1E293B',
    })

    fig, (ax1, ax2) = plt.subplots(
        1, 2, figsize=(7.60, 2.25), dpi=300,
        gridspec_kw={'width_ratios': [1.18, 1.08], 'wspace': 0.30},
    )
    fig.patch.set_facecolor('white')

    # --- Panel A: Table III valid symmetric facet classes across odd primes p <= 19 ---
    primes = [r['p'] for r in rows]
    x = np.arange(len(primes))
    case_a = [r['case_a'] for r in rows]
    case_b = [r['case_b'] for r in rows]
    uniq = [r['unique_valid_sym'] for r in rows]

    w = 0.56
    ax1.bar(x, case_a, width=w, color=TEAL, label=r'Case A ($\exists a: f(a)=p$)', zorder=3)
    ax1.bar(x, case_b, width=w, bottom=case_a, color=AMBER, label=r'Case B ($\forall a\neq 0: f(a)=2p$)', zorder=3)

    for xi, ca, cb, uq in zip(x, case_a, case_b, uniq):
        tot = ca + cb
        ax1.text(xi, tot + 1.2, f'{tot}\n({uq})', ha='center', va='bottom',
                 fontsize=5.8, fontweight='bold', color=NAVY, linespacing=1.05)

    ax1.set_xticks(x)
    ax1.set_xticklabels([f'p={p}' for p in primes], fontsize=6.6)
    ax1.set_ylim(0, 58)
    ax1.set_yticks([0, 15, 30, 45])
    ax1.tick_params(labelsize=6.7)
    ax1.set_ylabel('Raw valid sym. classes\n(Table III unique)', fontsize=6.8, labelpad=3)
    ax1.set_title(r'A. Valid symmetric classes by cycle dichotomy ($p \leq 19$)',
                  fontsize=7.6, fontweight='bold', color=NAVY, pad=5)
    ax1.grid(axis='y', color=GRID_COL, lw=0.6, zorder=0)
    ax1.legend(loc='upper left', fontsize=6.4, frameon=True, facecolor='white',
               edgecolor='#E2E8F0', framealpha=0.95, handletextpad=0.3, borderpad=0.32)
    ax1.spines['top'].set_visible(False)
    ax1.spines['right'].set_visible(False)

    # --- Panel B: Tight-difference rank gap at p = 3, 5 (d = 3) + p = 11 caveat ---
    p3 = data['p3']
    p3_tgt = p3['target']
    p3_sym_rk = p3['sym']['rk']
    p3_ns_rk = p3['nonsym']['rk']
    p5_tgt = data['p5_target']
    p5_sym_rk = data['p5_sym'][0]['rk']
    p5_ns_max = max(r['rk'] for r in data['p5_nonsym'])
    m11 = data['m11']
    m11_rk = m11['d3_rk']
    m11_tgt = m11['d3_target']
    m11_sl = m11['d4_slack']

    labels = [
        'p=3\nsym (A)',
        'p=3\nnonsym',
        f"p=5\nsym ({len(data['p5_sym'])})",
        'p=5\nnonsym',
        f"p={m11['p']}\n$m_{{11}}$*",
    ]
    ratios = [
        p3_sym_rk / float(p3_tgt),
        p3_ns_rk / float(p3_tgt),
        p5_sym_rk / float(p5_tgt),
        p5_ns_max / float(p5_tgt),
        m11_rk / float(m11_tgt),
    ]
    raw_txt = [
        f'{p3_sym_rk}/{p3_tgt}',
        f'{p3_ns_rk}/{p3_tgt}',
        f'{p5_sym_rk}/{p5_tgt}',
        f'max {p5_ns_max}/{p5_tgt}',
        f'{m11_rk}/{m11_tgt}',
    ]
    cols = [TEAL, SLATE, TEAL, SLATE, CRIMSON]

    xb = np.array([0, 1, 2, 3.15, 4.42])
    ax2.axhline(1.0, color=NAVY, ls='--', lw=0.9, zorder=2)
    bars = ax2.bar(xb, ratios, width=0.55, color=cols, zorder=3)
    for xi, rval, txt, c in zip(xb, ratios, raw_txt, cols):
        ax2.text(xi, rval + 0.04, txt, ha='center', va='bottom',
                 fontsize=6.3, fontweight='bold', color=c)

    ax2.text(5.65, 0.50, f'*Invalid at d=4\n(slack = +{m11_sl})', ha='center', va='center',
             fontsize=5.8, color=CRIMSON, fontweight='bold',
             bbox=dict(boxstyle='round,pad=0.22', facecolor='#FEF2F2', edgecolor=CRIMSON, lw=0.7))

    ax2.set_xlim(-0.5, 6.43)
    ax2.set_xticks(xb)
    ax2.set_xticklabels(labels, fontsize=6.0)
    ax2.set_ylim(0, 1.24)
    ax2.set_yticks([0.0, 0.5, 1.0])
    ax2.set_yticklabels(['0%', '50%', '100%\n(facet)'], fontsize=6.3)
    ax2.set_ylabel('Rank / facet target', fontsize=6.9, labelpad=2)
    ax2.set_title('B. Rank at d=3 (p=3, 5 valid at all lengths)',
                  fontsize=7.6, fontweight='bold', color=NAVY, pad=5)
    ax2.grid(axis='y', color=GRID_COL, lw=0.6, zorder=0)
    ax2.spines['top'].set_visible(False)
    ax2.spines['right'].set_visible(False)

    fig.subplots_adjust(left=0.095, right=0.985, top=0.85, bottom=0.20)
    out = Path(__file__).resolve().parent / 'hero_spc_facets.png'
    fig.savefig(out, dpi=300)
    plt.close(fig)


if __name__ == '__main__':
    main()
