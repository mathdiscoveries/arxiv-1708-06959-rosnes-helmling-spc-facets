/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Real.Basic
public import Mathlib.Data.ZMod.Basic
public import Mathlib.LinearAlgebra.Dimension.Finrank

/-!
# Definitions for Prime-Field SPC Codeword Polytope Building Block Classes (`arXiv:1708.06959v2`)

Definitions verbatim as in `Challenge.lean` (v2 numbering of Rosnes and Helmling,
`arXiv:1708.06959v2`):
- `t0`, `tBlock`, `IsSigma`: Definitions 8–9 and Lemma 6
- `blockSlack`: Lemma 9 eq. (21) and Corollary 6 eq. (22)
- `IsSymmetricBlockClass`: Definition 10
- `IsValidBlockClass`: Definition 12 and Theorem 2
- `IsFacetDefiningAt`: Proposition 1 and Lemma 16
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

/-- A function `v : ZMod p → ℝ` is tight-pair-additive for `m` if `v 0 = 0` and
`v a + v b = v (a + b)` whenever `t0 p m a + t0 p m b = t0 p m (a + b)`. -/
def IsTightPairAdditive (p : ℕ) [NeZero p] (m : ZMod p → Bool) (v : ZMod p → ℝ) : Prop :=
  v 0 = 0 ∧
  ∀ a b : ZMod p, t0 p m a + t0 p m b = t0 p m (a + b) → v a + v b = v (a + b)

end RosnesHelmlingSpcFacets
