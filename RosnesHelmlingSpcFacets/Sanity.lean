/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RosnesHelmlingSpcFacets
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith

/-!
# Sanity Tests and Hypothesis-Satisfiability Witnesses (`RosnesHelmlingSpcFacets.Sanity`)

Affirmative and negative unit tests for all nine domain definitions in `Challenge.lean`
(`t0`, `tBlock`, `IsSigma`, `blockSlack`, `IsValidBlockClass`, `IsSymmetricBlockClass`,
`cwDiff`, `tightDiffSet`, `IsFacetDefiningAt`), the explicit hypothesis-satisfiability
witness for `rosnes_helmling_facet_iff_symmetric`, the valid non-symmetric `p = 3` class
`m(2) = true` (`σ = 2`), and the `p = 11` non-symmetric class with mask supported exactly on `{3, 4}` (`σ = 4`)
demonstrating that all-length validity (`d' ≥ 3`) is needed because it is valid and
facet-defining at `d = 3` (rank `29`) yet fails at `d = 4` on `(10, 10, 10, 3)` with slack `11`.
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets.Sanity

open RosnesHelmlingSpcFacets

/-- The `p = 3` valid non-symmetric class `m(2) = true` (`σ = 2`, `t0 = (0, 1, 5)`). -/
def m3_single (j : ZMod 3) : Bool :=
  decide (j = (2 : ZMod 3))

/-- The `p = 11` non-symmetric class with mask supported exactly on `{3, 4}` (`σ = 4`). -/
def m11 (j : ZMod 11) : Bool :=
  decide (j = (3 : ZMod 11) ∨ j = (4 : ZMod 11))

/-- Affirmative `t0` check: `t0 3 (fun _ => false) 2 = 2`. -/
theorem t0_p3_zero_two : t0 3 (fun _ => false) (2 : ZMod 3) = 2 := by
  decide

/-- Negative `t0` check: `t0 3 (fun _ => false) 2 ≠ 0`. -/
theorem t0_p3_zero_two_ne_zero : t0 3 (fun _ => false) (2 : ZMod 3) ≠ 0 := by
  decide

/-- Affirmative `tBlock` check: `tBlock 3 (fun _ => false) 2 1 = -2`. -/
theorem tBlock_p3_zero_two_one :
    tBlock 3 (fun _ => false) (2 : ZMod 3) (1 : ZMod 3) = -2 := by
  decide

/-- Negative `tBlock` check: `tBlock 3 (fun _ => false) 2 1 ≠ 0`. -/
theorem tBlock_p3_zero_two_one_ne_zero :
    tBlock 3 (fun _ => false) (2 : ZMod 3) (1 : ZMod 3) ≠ 0 := by
  decide

/-- Affirmative `IsSigma` check at `p = 3`, `m ≡ false`, `σ = 2`. -/
theorem isSigma_p3_zero : IsSigma 3 (fun _ => false) (2 : ZMod 3) := by
  intro j
  fin_cases j <;> decide

/-- Negative `IsSigma` check: `0` is not the maximizer of `t0` for `p = 3`, `m ≡ false`. -/
theorem not_isSigma_p3_zero_at_0 : ¬ IsSigma 3 (fun _ => false) (0 : ZMod 3) := by
  intro h
  have h1 := h (1 : ZMod 3)
  revert h1
  decide

/-- Affirmative `IsSymmetricBlockClass` check at `p = 3`, `m ≡ false`, `σ = 2`. -/
theorem isSymmetricBlockClass_p3_zero :
    IsSymmetricBlockClass 3 (fun _ => false) (2 : ZMod 3) := by
  intro x
  fin_cases x
  · exact ⟨2, by decide⟩
  · exact ⟨1, by decide⟩
  · exact ⟨0, by decide⟩

/-- Negative `IsSymmetricBlockClass` check at `p = 3`, `m3_single`, `σ = 2`. -/
theorem not_isSymmetricBlockClass_p3_single :
    ¬ IsSymmetricBlockClass 3 m3_single (2 : ZMod 3) := by
  intro hsym
  rcases hsym (1 : ZMod 3) with ⟨y, hy⟩
  fin_cases y <;> revert hy <;> decide

/-- Affirmative `IsValidBlockClass` check at `p = 3`, `m ≡ false`, `σ = 2` via reflection
subadditivity. -/
theorem isValidBlockClass_p3_zero :
    IsValidBlockClass 3 (fun _ => false) (2 : ZMod 3) := by
  apply valid_of_reflection_subadditive rfl
  · intro x; fin_cases x <;> decide
  · intro x y; fin_cases x <;> fin_cases y <;> decide

/-- Affirmative `IsSigma` check at `p = 3`, `m3_single`, `σ = 2`. -/
theorem isSigma_p3_single : IsSigma 3 m3_single (2 : ZMod 3) := by
  intro j
  fin_cases j <;> decide

/-- Affirmative `IsValidBlockClass` check for the valid non-symmetric `p = 3` class
`m3_single` (`σ = 2`). -/
theorem isValidBlockClass_p3_single : IsValidBlockClass 3 m3_single (2 : ZMod 3) := by
  refine ⟨by decide, ?_⟩
  intro d hd c hc
  let g : ZMod 3 → ℤ := fun x => -tBlock 3 m3_single (2 : ZMod 3) (-x)
  have hg0 : g 0 = 0 := by dsimp [g]; decide
  have hga : ∀ x y : ZMod 3, g (x + y) ≤ g x + g y := by
    intro x y; fin_cases x <;> fin_cases y <;> (dsimp [g]; decide)
  have hle : ∀ x : ZMod 3, t0 3 m3_single x ≤ g x := by
    intro x; fin_cases x <;> (dsimp [g]; decide)
  let f : Fin (d - 1) → ZMod 3 := fun i => -c ⟨i.val, by omega⟩
  have bound (s : Finset (Fin (d - 1))) :
      g (∑ i ∈ s, f i) ≤ ∑ i ∈ s, g (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [hg0]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact le_trans (hga _ _) (add_le_add_right ih _)
  have hlast : c ⟨d - 1, by omega⟩ = ∑ i, f i := by
    have h := (fin_sum_prefix_last d (by omega) c).trans hc
    rw [show (∑ i, f i) = -(∑ i : Fin (d - 1), c ⟨i.val, by omega⟩) from
      Finset.sum_neg_distrib (fun i : Fin (d - 1) => c ⟨i.val, by omega⟩)]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have hshift (i : Fin (d - 1)) :
      tBlock 3 m3_single (2 : ZMod 3) (c ⟨i.val, by omega⟩) = -g (f i) := by
    simp [g, f]
  unfold blockSlack
  simp_rw [hshift]
  rw [Finset.sum_neg_distrib, tBlock_zero_eq 3 m3_single (by decide), hlast]
  have h1 := bound Finset.univ
  have h2 := hle (∑ i, f i)
  omega

/-- Affirmative `cwDiff` check: the all-zero codeword has zero constant-weight difference. -/
theorem cwDiff_p3_zero_origin :
    cwDiff 3 3 (fun _ => (0 : ZMod 3)) (0, (0 : ZMod 3)) = 0 := by
  simp [cwDiff]

/-- Negative `cwDiff` check: a nonzero codeword entry has nonzero constant-weight difference. -/
theorem cwDiff_p3_nonzero_entry :
    cwDiff 3 3 ![(1 : ZMod 3), 2, 0] (0, (1 : ZMod 3)) ≠ 0 := by
  have h01 : (0 : ZMod 3) ≠ (1 : ZMod 3) := by decide
  have heq : cwDiff 3 3 ![(1 : ZMod 3), 2, 0] (0, (1 : ZMod 3)) = 1 := by
    simp [cwDiff, h01]
  rw [heq]
  exact one_ne_zero

/-- Affirmative `tightDiffSet` check: the zero difference belongs to `tightDiffSet`. -/
theorem zero_mem_tightDiffSet_p3_d3 :
    cwDiff 3 3 (fun _ => (0 : ZMod 3)) ∈
      tightDiffSet 3 3 (by omega) (fun _ => false) (2 : ZMod 3) := by
  refine ⟨fun _ => (0 : ZMod 3), by simp, ?_, rfl⟩
  unfold blockSlack
  rw [Fin.sum_univ_two]
  decide

/-- Negative `tightDiffSet` check: the constant-`2` vector is not in `tightDiffSet`. -/
theorem const_two_not_mem_tightDiffSet_p3_d3 :
    (fun _ => (2 : ℝ)) ∉
      tightDiffSet 3 3 (by omega) (fun _ => false) (2 : ZMod 3) := by
  rintro ⟨c, _, _, h⟩
  have h0 := congrFun h (0, (0 : ZMod 3))
  by_cases hc : c 0 = (0 : ZMod 3)
  · have heq : cwDiff 3 3 c (0, (0 : ZMod 3)) = 0 := by simp [cwDiff, hc]
    linarith
  · have heq : cwDiff 3 3 c (0, (0 : ZMod 3)) = -1 := by simp [cwDiff, hc]
    linarith

/-- Affirmative `IsFacetDefiningAt` check at `p = 3`, `d = 3`, `m ≡ false`, `σ = 2`. -/
theorem isFacetDefiningAt_p3_d3_zero :
    IsFacetDefiningAt 3 3 (by omega) (fun _ => false) (2 : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  exact (rosnes_helmling_facet_iff_symmetric 3 (by omega) 3 (by omega)
    (fun _ => false) (2 : ZMod 3) isSigma_p3_zero isValidBlockClass_p3_zero).mpr
    isSymmetricBlockClass_p3_zero

/-- Negative `IsFacetDefiningAt` check: the valid non-symmetric class `m3_single` at `p = 3`,
`d = 3`, `σ = 2` is not facet-defining. -/
theorem not_isFacetDefiningAt_p3_d3_single :
    ¬ IsFacetDefiningAt 3 3 (by omega) m3_single (2 : ZMod 3) := by
  have : Fact (Nat.Prime 3) := ⟨by decide⟩
  intro hfacet
  have hsym := (rosnes_helmling_facet_iff_symmetric 3 (by omega) 3 (by omega)
    m3_single (2 : ZMod 3) isSigma_p3_single isValidBlockClass_p3_single).mp hfacet
  exact not_isSymmetricBlockClass_p3_single hsym

/-- Hypothesis-satisfiability witness for `rosnes_helmling_facet_iff_symmetric`
at `p = 3`, `d = 3`, `m ≡ false`, `σ = 2`. -/
theorem witness_rosnes_helmling_facet_iff_symmetric :
    ∃ (p : ℕ) (hpf : Fact (Nat.Prime p)) (_ : 3 ≤ p)
      (d : ℕ) (_ : 3 ≤ d)
      (m : ZMod p → Bool) (σ : ZMod p)
      (_ : @IsSigma p ⟨hpf.out.ne_zero⟩ m σ)
      (_ : @IsValidBlockClass p ⟨hpf.out.ne_zero⟩ m σ), True := by
  have hpf : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨3, hpf, by omega, 3, by omega, fun _ => false, (2 : ZMod 3),
    isSigma_p3_zero, isValidBlockClass_p3_zero, trivial⟩

/-- Affirmative `IsSigma` check for the `p = 11` class with mask supported exactly on `{3, 4}` (`σ = 4`). -/
theorem isSigma_p11_witness : IsSigma 11 m11 (4 : ZMod 11) := by
  intro j
  fin_cases j <;> decide

/-- Negative `IsSymmetricBlockClass` check for the mask supported exactly on `{3, 4}` at `p = 11` with `σ = 4`
(value `13 = 15 - 2` is not attained by `t0`). -/
theorem not_isSymmetricBlockClass_p11_witness :
    ¬ IsSymmetricBlockClass 11 m11 (4 : ZMod 11) := by
  intro hsym
  rcases hsym (2 : ZMod 11) with ⟨y, hy⟩
  fin_cases y <;> revert hy <;> decide

/-- Affirmative `blockSlack` check at `p = 11`, `d = 4`: codeword `(10, 10, 10, 3)` has slack `11`. -/
theorem blockSlack_p11_witness_d4 :
    blockSlack 11 4 (by omega) m11 (4 : ZMod 11) ![(10 : ZMod 11), 10, 10, 3] = 11 := by
  unfold blockSlack
  rw [Fin.sum_univ_three]
  decide

/-- Negative `blockSlack` check at `p = 11`, `d = 4`: codeword `(10, 10, 10, 3)` is not tight. -/
theorem blockSlack_p11_witness_d4_ne_zero :
    blockSlack 11 4 (by omega) m11 (4 : ZMod 11) ![(10 : ZMod 11), 10, 10, 3] ≠ 0 := by
  rw [blockSlack_p11_witness_d4]
  decide

/-- Negative `IsValidBlockClass` check for the mask supported exactly on `{3, 4}` at `p = 11` with `σ = 4`:
violated at `d = 4` by `(10, 10, 10, 3)` with slack `11 > 0`. -/
theorem not_isValidBlockClass_p11_witness :
    ¬ IsValidBlockClass 11 m11 (4 : ZMod 11) := by
  intro hvalid
  have hsum : (∑ i : Fin 4, (![(10 : ZMod 11), 10, 10, 3] : Fin 4 → ZMod 11) i) = 0 := by
    rw [Fin.sum_univ_four]
    decide
  have hle := hvalid.2 4 (by omega) ![(10 : ZMod 11), 10, 10, 3] hsum
  rw [blockSlack_p11_witness_d4] at hle
  omega

/-- Affirmative `blockSlack` check at `p = 11`, `d = 3`: codeword `(10, 10, 2)` is tight. -/
theorem blockSlack_p11_witness_d3_tight :
    blockSlack 11 3 (by omega) m11 (4 : ZMod 11) ![(10 : ZMod 11), 10, 2] = 0 := by
  unfold blockSlack
  rw [Fin.sum_univ_two]
  decide

/-- Negative `blockSlack` check at `p = 11`, `d = 3`: codeword `(1, 1, 9)` is not tight
(its slack is `-11`). -/
theorem blockSlack_p11_witness_d3_ne_zero :
    blockSlack 11 3 (by omega) m11 (4 : ZMod 11) ![(1 : ZMod 11), 1, 9] ≠ 0 := by
  unfold blockSlack
  rw [Fin.sum_univ_two]
  decide

/-- Affirmative `IsFacetDefiningAt` check for the `p = 11` non-symmetric witness at `d = 3`
(rank `29 = 3 * (11 - 1) - 1`). -/
theorem isFacetDefiningAt_p11_witness_d3 :
    IsFacetDefiningAt 11 3 (by omega) m11 (4 : ZMod 11) := by
  rcases p11_length3_facet_not_symmetric with
    ⟨m, σ, hm, rfl, _, _, _, _, hfacet, _, _⟩
  have hmeq : m = m11 := funext hm
  rw [← hmeq]
  exact hfacet

/-- Hypothesis-satisfiability witness for `isValidBlockClass_iff_not_mem_closure`
at `p = 3`, `m3_single`, `σ = 2`. -/
theorem witness_isValidBlockClass_iff_not_mem_closure :
    ∃ (p : ℕ) (_ : NeZero p) (_ : 3 ≤ p)
      (m : ZMod p → Bool) (σ : ZMod p)
      (_ : m 0 = false) (_ : IsSigma p m σ), True := by
  refine ⟨3, inferInstance, by omega, m3_single, (2 : ZMod 3), by decide, isSigma_p3_single, trivial⟩

/-- Hypothesis-satisfiability witness for `reduced_lower_subset_counts`
at `p = 5`, `s = 3`, `B = {1}`. -/
theorem witness_reduced_lower_subset_counts :
    ∃ (p : ℕ) (_ : NeZero p) (_ : 3 ≤ p)
      (s : ℕ) (_ : 1 ≤ s) (_ : s < p)
      (B : Finset ℕ) (_ : ∀ b ∈ B, 1 ≤ b ∧ b ≤ (s - 1) / 2), True := by
  refine ⟨5, inferInstance, by omega, 3, by omega, by omega, {1}, by simp, trivial⟩

/-- Hypothesis-satisfiability witness for `caseB_iff_alternating_mask`
at `p = 3`, alternating mask, `σ = -2`. -/
theorem witness_caseB_iff_alternating_mask :
    ∃ (p : ℕ) (_ : Fact (Nat.Prime p)) (_ : 3 ≤ p)
      (m : ZMod p → Bool) (σ : ZMod p), True := by
  have hpf : Fact (Nat.Prime 3) := ⟨by decide⟩
  refine ⟨3, hpf, by omega, fun j => decide (j.val % 2 = 1), (-2 : ZMod 3), trivial⟩

end RosnesHelmlingSpcFacets.Sanity
