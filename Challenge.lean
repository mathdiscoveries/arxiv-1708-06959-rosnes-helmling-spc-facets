/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Algebra.Group.Submonoid.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Mathlib.SetTheory.Cardinal.Finite

/-!
# Palomar Challenge: Rosnes–Helmling Conjecture 1 on Facet-Defining Building Block Classes for Prime-Field SPC Codeword Polytopes (`arXiv:1708.06959v2`)

Standalone Lean 4 specification (definitions verbatim as in `RosnesHelmlingSpcFacets/Defs.lean`,
matched by `Solution.lean` via `comparator.json`) with zero dependence on external
conjecture-harness libraries.

Primary source: E. Rosnes and M. Helmling, *Adaptive Linear Programming Decoding of Nonbinary
Linear Codes Over Prime Fields*, `arXiv:1708.06959v2` (and *IEEE Trans. Info. Theory*
66(3):1281–1317, March 2020, doi:`10.1109/TIT.2019.2955504`):
- `t0`, `tBlock`, `IsSigma`: Definitions 8–9 and Lemma 6 (`arXiv:1708.06959v2`)
- `blockSlack`: Lemma 9 eq. (21) and Corollary 6 eq. (22) (`arXiv:1708.06959v2`)
- `IsSymmetricBlockClass`: Definition 10 (`arXiv:1708.06959v2`)
- `IsValidBlockClass`: Definition 12 and Theorem 2 (`arXiv:1708.06959v2`)
- `IsFacetDefiningAt`: tight-span rank predicate (`finrank = d(p - 1) - 1`) for the canonical
  inequality (`blockSlack = 0`); transport to the full inequality family `Θ^m` uses cited results
  of `arXiv:1708.06959v2` (Definition 12 / Theorem 2, Proposition 1, Lemma 9, Corollary 6, and
  Lemma 16), which are outside Lean
- `rosnes_helmling_facet_iff_symmetric`: canonical tight-span rank biconditional for Conjecture 1
  (`conj:facetsymmetric`) at odd primes `p ≥ 3` (the binary case `p = 2` is settled in Section VI-A
  of `arXiv:1708.06959v2`; transport to the full inequality family is cited outside Lean).
- `p11_length3_facet_not_symmetric`: explicit $p = 11$ non-symmetric counterexample showing that
  validity and facet rank $29 = 3(11 - 1) - 1$ at length $d = 3$ do not imply symmetry without
  all-length validity (violated at $d = 4$ on $(10, 10, 10, 3)$ with slack $11$).
- `isValidBlockClass_iff_not_mem_closure`: additive-submonoid validity criterion for nonzero masks
  (with the zero mask handled separately).
- `reduced_lower_subset_counts`: reduced lower-subset completion criterion and exact valid and
  valid-symmetric completion counts: if $s \in M = \mathrm{AddSubmonoid.closure}(B)$, both counts
  are $0$; if $s \notin M$, there are $2^n$ valid completions and a unique valid-symmetric
  completion (count $1$, else $0$) iff $s$ is odd and $|B| + n = h$.
- `valid_and_symmetric_counts_le_19`: exact valid and raw valid-symmetric block class counts
  directly on `IsSigma`, `IsValidBlockClass`, and `IsSymmetricBlockClass` for all seven odd primes
  $3 \le p \le 19$.
- `caseB_iff_alternating_mask`: for every odd prime `p ≥ 3`, Case B of the opposite-weight
  dichotomy holds precisely for the alternating mask $m'(j) = (j.\mathrm{val} \bmod 2 = 1)$ with
  $\sigma = -2$, peak $2p - 2$, and step identity $t^m_{0, x - 2} = t^m_{0, x} - 2$ for $x \ne 0$.
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets

/-- Base building-block entries `t^m_{0, j} = [j]_ℤ + m(j) * p`
(Definitions 8–9 of `arXiv:1708.06959v2`). -/
def t0 (p : ℕ) [NeZero p] (m : ZMod p → Bool) (j : ZMod p) : ℤ :=
  (j.val : ℤ) + if m j then (p : ℤ) else 0

/-- Shifted building-block entries `t^m_{k, j} = t^m_{0, j + k} - t^m_{0, k}`
(Definitions 8–9 of `arXiv:1708.06959v2`). -/
def tBlock (p : ℕ) [NeZero p] (m : ZMod p → Bool) (k j : ZMod p) : ℤ :=
  t0 p m (j + k) - t0 p m k

/-- `σ ∈ ZMod p` is the maximizer of `t^m_{0, j}` over `j ∈ ZMod p`
(Definitions 8–9 and Lemma 6 of `arXiv:1708.06959v2`; uniqueness holds automatically
since `t^m_{0, j} ≡ j (mod p)`). -/
def IsSigma (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  ∀ j : ZMod p, t0 p m j ≤ t0 p m σ

/-- Slack `∑_{i=0}^{d-2} t^m_{σ, c_i} + t^m_{0, c_{d-1}}` of a codeword `c ∈ (ZMod p)^d`
(Lemma 9 eq. (21) and Corollary 6 eq. (22) of `arXiv:1708.06959v2`). -/
def blockSlack (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p)
    (c : Fin d → ZMod p) : ℤ :=
  (∑ i : Fin (d - 1), tBlock p m σ (c ⟨i.1, Nat.lt_of_lt_of_le i.2 (Nat.sub_le d 1)⟩)) +
    tBlock p m 0 (c ⟨d - 1, Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hd) Nat.zero_lt_one⟩)

/-- A basic building block class `T^m` is *valid* if `m 0 = false` and the canonical
inequality has nonpositive slack (`blockSlack ≤ 0`) on the length-`d` all-ones SPC code for all
`d ≥ 3` (related to the full inequality family via cited Definition 12 and Theorem 2 of
`arXiv:1708.06959v2`, outside Lean). -/
def IsValidBlockClass (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  m 0 = false ∧
  ∀ (d : ℕ) (hd : 3 ≤ d) (c : Fin d → ZMod p),
    (∑ i : Fin d, c i) = 0 →
      blockSlack p d (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) hd)) m σ c ≤ 0

/-- A basic building block class `T^m` is *symmetric* if `set(t_0) = t_{0,σ} - set(t_0)`
(Definition 10 of `arXiv:1708.06959v2`). -/
def IsSymmetricBlockClass (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  ∀ x : ZMod p, ∃ y : ZMod p, t0 p m x + t0 p m y = t0 p m σ

/-- Difference `F_v(c) - F_v(0)` in `ℝ^{d × ZMod p}` of the constant-weight embedding
of a codeword `c` relative to the all-zero codeword. -/
noncomputable def cwDiff (p d : ℕ) [NeZero p] (c : Fin d → ZMod p) : (Fin d × ZMod p) → ℝ :=
  fun ⟨i, a⟩ => (if c i = a then (1 : ℝ) else 0) - (if (0 : ZMod p) = a then (1 : ℝ) else 0)

/-- The set of shifted constant-weight embeddings `F_v(c) - F_v(0)` of tight codewords
`c ∈ C` satisfying `blockSlack c = 0`. -/
def tightDiffSet (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p) :
    Set ((Fin d × ZMod p) → ℝ) :=
  { v | ∃ c : Fin d → ZMod p,
      (∑ i : Fin d, c i) = 0 ∧
      blockSlack p d hd m σ c = 0 ∧
      v = cwDiff p d c }

/-- Canonical tight-span rank predicate at length `d`: the tight codeword differences
`F_v(c) - F_v(0)` for the canonical inequality (`blockSlack c = 0`) span a real subspace of
dimension `d * (p - 1) - 1`. Transport from this canonical rank condition to facet-definingness of
the full inequality family `Θ^m` for `P_d` uses cited results of `arXiv:1708.06959v2`
(Definition 12 / Theorem 2, Proposition 1, Lemma 9, Corollary 6, and Lemma 16), which are outside
Lean. -/
def IsFacetDefiningAt (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ (tightDiffSet p d hd m σ)) = d * (p - 1) - 1

/--
**Canonical Tight-Span Rank Biconditional for Rosnes–Helmling Conjecture 1
(`arXiv:1708.06959v2`, `conj:facetsymmetric`):**
For every odd prime $p \ge 3$, every code length $d \ge 3$, and every valid basic
building block class $\mathcal{T}^m$ (with maximizer $\sigma$ of $t^m_0$),
the canonical inequality satisfies the tight-span rank condition
`IsFacetDefiningAt p d ... m σ` (dimension $d(p - 1) - 1$) if and only if
$\mathcal{T}^m$ is symmetric. Transport from this canonical inequality to the full
inequality family $\Theta^m$ for $\mathcal{P}_d$ relies on cited results of
`arXiv:1708.06959v2` (Definition 12 / Theorem 2, Proposition 1, Lemma 9, Corollary 6,
and Lemma 16), which are not formalized in Lean.
-/
theorem rosnes_helmling_facet_iff_symmetric
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (d : ℕ) (hd : 3 ≤ d)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hσ : IsSigma p m σ)
    (hvalid : IsValidBlockClass p m σ) :
    IsFacetDefiningAt p d
      (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) hd)) m σ ↔
      IsSymmetricBlockClass p m σ := by
  sorry

/--
**Length-$3$ vs. All-Length Validity Counterexample ($p = 11$):**
At $p = 11$, the non-symmetric mask $m(j) = (j = 3 \lor j = 4)$ with maximizer $\sigma = 4$
satisfies $m(0) = \mathrm{false}$, nonpositive slack $\Delta_3(c) \le 0$ for every length-$3$
SPC codeword $c \in \mathcal{C}_3$, and facet dimension $29 = 3(11 - 1) - 1$ at $d = 3$
(`IsFacetDefiningAt`), yet fails all-length validity (`¬ IsValidBlockClass`) at $d = 4$ on
$c = (10, 10, 10, 3) \in \mathcal{C}_4$ with slack $\Delta_4(c) = 11 > 0$.
-/
theorem p11_length3_facet_not_symmetric :
    ∃ (m : ZMod 11 → Bool) (σ : ZMod 11),
      (∀ j : ZMod 11, m j = decide (j = (3 : ZMod 11) ∨ j = (4 : ZMod 11))) ∧
      σ = (4 : ZMod 11) ∧
      m 0 = false ∧
      IsSigma 11 m σ ∧
      ¬ IsSymmetricBlockClass 11 m σ ∧
      (∀ c : Fin 3 → ZMod 11, (∑ i : Fin 3, c i) = 0 →
        blockSlack 11 3 (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)) m σ c ≤ 0) ∧
      IsFacetDefiningAt 11 3 (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2)) m σ ∧
      ¬ IsValidBlockClass 11 m σ ∧
      (∃ c : Fin 4 → ZMod 11,
        c 0 = (10 : ZMod 11) ∧ c 1 = (10 : ZMod 11) ∧
        c 2 = (10 : ZMod 11) ∧ c 3 = (3 : ZMod 11) ∧
        (∑ i : Fin 4, c i) = 0 ∧
        blockSlack 11 4
          (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)))
          m σ c = 11) := by
  sorry

/--
**Additive-Monoid Validity Correspondence:**
For $p \ge 3$, a mask $m : \mathbb{Z}/p\mathbb{Z} \to \mathrm{Bool}$ with $m(0) = \mathrm{false}$,
and its maximizer $\sigma$ (`IsSigma`):
- If $m(\sigma) = \mathrm{false}$ (the zero mask $m \equiv \mathrm{false}$), the class is both
  valid and symmetric.
- If $m(\sigma) = \mathrm{true}$ (nonzero mask with largest supported index $s = [\sigma]_{\mathbb{Z}}$),
  putting $A = \{ s - i : 1 \le i < s,\; m(i) = \mathrm{true} \}$, the class is valid across all
  code lengths $d \ge 3$ (`IsValidBlockClass`) if and only if $s$ does not belong to the additive
  submonoid of $\mathbb{N}$ generated by $A$.
-/
theorem isValidBlockClass_iff_not_mem_closure
    (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hm0 : m 0 = false) (hσ : IsSigma p m σ) :
    (m σ = false → IsValidBlockClass p m σ ∧ IsSymmetricBlockClass p m σ) ∧
    (m σ = true →
      (IsValidBlockClass p m σ ↔
        σ.val ∉ AddSubmonoid.closure
          { a : ℕ | ∃ i : ℕ, 1 ≤ i ∧ i < σ.val ∧ m (i : ZMod p) = true ∧ a = σ.val - i })) := by
  sorry

/--
**Reduced Lower-Subset Count Correspondence:**
Fix $p \ge 3$, $1 \le s < p$, $h = \lfloor (s - 1) / 2 \rfloor$, and a lower generator subset
$B \subseteq \{1, \dots, h\}$. Let $M = \mathrm{AddSubmonoid.closure}(B) \subseteq \mathbb{N}$
and $n = |\{ j \in \{1, \dots, h\} : j \notin M \}|$.
1. A mask $m$ with $m(0) = \mathrm{false}$, maximizer $\sigma = s$, $m(s) = \mathrm{true}$, and
   lower generators $A \cap [1, h] = B$ is valid (`IsValidBlockClass`) if and only if $s \notin M$,
   $m(s / 2) = \mathrm{false}$ whenever $s$ is even, and $m(j) = \mathrm{true} \implies j \notin M$
   for every $1 \le j \le h$.
2. If $s \in M$, both the valid and valid-symmetric completion counts for $(s, B)$ are $0$.
3. If $s \notin M$, there are exactly $2^n$ valid completions, and a valid symmetric completion
   exists if and only if $s$ is odd and $|B| + n = h$, in which case it is unique (count $1$,
   otherwise $0$).
-/
theorem reduced_lower_subset_counts
    (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (s : ℕ) (hs1 : 1 ≤ s) (hsp : s < p)
    (B : Finset ℕ) (hB : ∀ b ∈ B, 1 ≤ b ∧ b ≤ (s - 1) / 2) :
    (∀ m : ZMod p → Bool,
      m 0 = false → IsSigma p m (s : ZMod p) → m (s : ZMod p) = true →
      (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 → (m ((s - j : ℕ) : ZMod p) = true ↔ j ∈ B)) →
      (IsValidBlockClass p m (s : ZMod p) ↔
        s ∉ AddSubmonoid.closure (B : Set ℕ) ∧
        (s % 2 = 0 → m ((s / 2 : ℕ) : ZMod p) = false) ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 →
          m (j : ZMod p) = true → j ∉ AddSubmonoid.closure (B : Set ℕ)))) ∧
    (s ∈ AddSubmonoid.closure (B : Set ℕ) →
      Nat.card { m : ZMod p → Bool //
        m 0 = false ∧ IsSigma p m (s : ZMod p) ∧ m (s : ZMod p) = true ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 → (m ((s - j : ℕ) : ZMod p) = true ↔ j ∈ B)) ∧
        IsValidBlockClass p m (s : ZMod p) } = 0 ∧
      Nat.card { m : ZMod p → Bool //
        m 0 = false ∧ IsSigma p m (s : ZMod p) ∧ m (s : ZMod p) = true ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 → (m ((s - j : ℕ) : ZMod p) = true ↔ j ∈ B)) ∧
        IsValidBlockClass p m (s : ZMod p) ∧ IsSymmetricBlockClass p m (s : ZMod p) } = 0) ∧
    (s ∉ AddSubmonoid.closure (B : Set ℕ) →
      Nat.card { m : ZMod p → Bool //
        m 0 = false ∧ IsSigma p m (s : ZMod p) ∧ m (s : ZMod p) = true ∧
        (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 → (m ((s - j : ℕ) : ZMod p) = true ↔ j ∈ B)) ∧
        IsValidBlockClass p m (s : ZMod p) } =
        2 ^ Nat.card { j : ℕ // 1 ≤ j ∧ j ≤ (s - 1) / 2 ∧ j ∉ AddSubmonoid.closure (B : Set ℕ) } ∧
      ((s % 2 = 1 ∧ B.card +
          Nat.card { j : ℕ // 1 ≤ j ∧ j ≤ (s - 1) / 2 ∧ j ∉ AddSubmonoid.closure (B : Set ℕ) } =
          (s - 1) / 2) →
        Nat.card { m : ZMod p → Bool //
          m 0 = false ∧ IsSigma p m (s : ZMod p) ∧ m (s : ZMod p) = true ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 → (m ((s - j : ℕ) : ZMod p) = true ↔ j ∈ B)) ∧
          IsValidBlockClass p m (s : ZMod p) ∧ IsSymmetricBlockClass p m (s : ZMod p) } = 1) ∧
      (¬ (s % 2 = 1 ∧ B.card +
          Nat.card { j : ℕ // 1 ≤ j ∧ j ≤ (s - 1) / 2 ∧ j ∉ AddSubmonoid.closure (B : Set ℕ) } =
          (s - 1) / 2) →
        Nat.card { m : ZMod p → Bool //
          m 0 = false ∧ IsSigma p m (s : ZMod p) ∧ m (s : ZMod p) = true ∧
          (∀ j : ℕ, 1 ≤ j → j ≤ (s - 1) / 2 → (m ((s - j : ℕ) : ZMod p) = true ↔ j ∈ B)) ∧
          IsValidBlockClass p m (s : ZMod p) ∧ IsSymmetricBlockClass p m (s : ZMod p) } = 0)) := by
  sorry

/--
**Exact Valid and Raw Valid-Symmetric Class Census for Odd Primes $3 \le p \le 19$:**
Stated directly on the original predicates `IsSigma`, `IsValidBlockClass`, and
`IsSymmetricBlockClass` (including the zero mask $m \equiv \mathrm{false}$): for
$p \in \{3, 5, 7, 11, 13, 17, 19\}$, the counts of valid and raw valid-symmetric basic building
block classes are $(3, 2)$, $(7, 3)$, $(17, 5)$, $(109, 11)$, $(261, 17)$, $(1621, 32)$, and
$(4085, 47)$ respectively.
-/
theorem valid_and_symmetric_counts_le_19 :
    (Nat.card { m : ZMod 3 → Bool // ∃ σ, IsSigma 3 m σ ∧ IsValidBlockClass 3 m σ } = 3 ∧
     Nat.card { m : ZMod 3 → Bool //
       ∃ σ, IsSigma 3 m σ ∧ IsValidBlockClass 3 m σ ∧ IsSymmetricBlockClass 3 m σ } = 2) ∧
    (Nat.card { m : ZMod 5 → Bool // ∃ σ, IsSigma 5 m σ ∧ IsValidBlockClass 5 m σ } = 7 ∧
     Nat.card { m : ZMod 5 → Bool //
       ∃ σ, IsSigma 5 m σ ∧ IsValidBlockClass 5 m σ ∧ IsSymmetricBlockClass 5 m σ } = 3) ∧
    (Nat.card { m : ZMod 7 → Bool // ∃ σ, IsSigma 7 m σ ∧ IsValidBlockClass 7 m σ } = 17 ∧
     Nat.card { m : ZMod 7 → Bool //
       ∃ σ, IsSigma 7 m σ ∧ IsValidBlockClass 7 m σ ∧ IsSymmetricBlockClass 7 m σ } = 5) ∧
    (Nat.card { m : ZMod 11 → Bool // ∃ σ, IsSigma 11 m σ ∧ IsValidBlockClass 11 m σ } = 109 ∧
     Nat.card { m : ZMod 11 → Bool //
       ∃ σ, IsSigma 11 m σ ∧ IsValidBlockClass 11 m σ ∧ IsSymmetricBlockClass 11 m σ } = 11) ∧
    (Nat.card { m : ZMod 13 → Bool // ∃ σ, IsSigma 13 m σ ∧ IsValidBlockClass 13 m σ } = 261 ∧
     Nat.card { m : ZMod 13 → Bool //
       ∃ σ, IsSigma 13 m σ ∧ IsValidBlockClass 13 m σ ∧ IsSymmetricBlockClass 13 m σ } = 17) ∧
    (Nat.card { m : ZMod 17 → Bool // ∃ σ, IsSigma 17 m σ ∧ IsValidBlockClass 17 m σ } = 1621 ∧
     Nat.card { m : ZMod 17 → Bool //
       ∃ σ, IsSigma 17 m σ ∧ IsValidBlockClass 17 m σ ∧ IsSymmetricBlockClass 17 m σ } = 32) ∧
    (Nat.card { m : ZMod 19 → Bool // ∃ σ, IsSigma 19 m σ ∧ IsValidBlockClass 19 m σ } = 4085 ∧
     Nat.card { m : ZMod 19 → Bool //
       ∃ σ, IsSigma 19 m σ ∧ IsValidBlockClass 19 m σ ∧ IsSymmetricBlockClass 19 m σ } = 47) := by
  sorry

/--
**Case B Characterization for Odd Primes:**
For every odd prime $p \ge 3$, a basic building block class $(m, \sigma)$ satisfies Case B of the
opposite-weight dichotomy ($m(0) = \mathrm{false}$, `IsSymmetricBlockClass`, and
$t^m_{0, a} + t^m_{0, -a} = 2p$ for all $a \ne 0$) if and only if $m$ is the alternating mask
$m'(j) = (j.\mathrm{val} \bmod 2 = 1)$ and $\sigma = -2$. Moreover, for this class,
$t^m_{0, \sigma} = 2p - 2$, $t^m_{0, x - 2} = t^m_{0, x} - 2$ for every $x \ne 0$, `IsSigma`,
and `IsValidBlockClass` all hold.
-/
theorem caseB_iff_alternating_mask
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (m : ZMod p → Bool) (σ : ZMod p) :
    ((m 0 = false ∧ IsSymmetricBlockClass p m σ ∧
      (∀ a : ZMod p, a ≠ 0 → t0 p m a + t0 p m (-a) = 2 * (p : ℤ))) ↔
      ((∀ j : ZMod p, m j = decide (j.val % 2 = 1)) ∧ σ = (-2 : ZMod p))) ∧
    ((∀ j : ZMod p, m j = decide (j.val % 2 = 1)) → σ = (-2 : ZMod p) →
      t0 p m σ = 2 * (p : ℤ) - 2 ∧
      (∀ x : ZMod p, x ≠ 0 → t0 p m (x - 2) = t0 p m x - 2) ∧
      IsSigma p m σ ∧
      IsValidBlockClass p m σ) := by
  sorry

end RosnesHelmlingSpcFacets
