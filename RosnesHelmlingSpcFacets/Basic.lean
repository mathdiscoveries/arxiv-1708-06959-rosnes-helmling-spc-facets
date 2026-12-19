/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RosnesHelmlingSpcFacets.Defs
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push
import Mathlib.Tactic.Ring

/-!
# Foundational Algebraic Lemmas, Non-Symmetry Obstruction, and Reflection Validity (`RosnesHelmlingSpcFacets.Basic`)

Proves basic properties of `t0` and `tBlock`, the concatenation obstruction for
non-symmetric valid classes (`exists_missing_last_coord_of_not_sym`), the `m ≡ false`
rigidity lemma (`additive_unique_of_m_false`), and reflection-subadditivity sufficiency
for all-length validity (`valid_of_reflection_subadditive`, `subadditive_iff_peak_triples`).
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets

lemma t0_zero (p : ℕ) [NeZero p] (m : ZMod p → Bool) (hm0 : m 0 = false) :
    t0 p m 0 = 0 := by
  simp [t0, hm0]

lemma t0_nonneg (p : ℕ) [NeZero p] (m : ZMod p → Bool) (j : ZMod p) :
    0 ≤ t0 p m j := by
  unfold t0
  split_ifs <;> positivity

lemma t0_pos_of_ne_zero (p : ℕ) [NeZero p] (m : ZMod p → Bool) {j : ZMod p} (hj : j ≠ 0) :
    0 < t0 p m j := by
  have hval : 0 < j.val := by
    by_contra h
    push Not at h
    have hv0 : j.val = 0 := Nat.eq_zero_of_le_zero h
    apply hj
    rw [← ZMod.natCast_zmod_val j, hv0, Nat.cast_zero]
  unfold t0
  split_ifs <;> omega

lemma tBlock_zero_eq (p : ℕ) [NeZero p] (m : ZMod p → Bool) (hm0 : m 0 = false) (j : ZMod p) :
    tBlock p m 0 j = t0 p m j := by
  simp [tBlock, t0_zero p m hm0]

lemma tBlock_self_zero (p : ℕ) [NeZero p] (m : ZMod p → Bool) (k : ZMod p) :
    tBlock p m k 0 = 0 := by
  simp [tBlock]

lemma t0_add_t0_sub_le_of_valid (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p)
    (hvalid : IsValidBlockClass p m σ) (a : ZMod p) :
    t0 p m a + t0 p m (σ - a) ≤ t0 p m σ := by
  rcases hvalid with ⟨hm0, hle⟩
  let c : Fin 3 → ZMod p := ![(-a), 0, a]
  have hsum : (∑ i : Fin 3, c i) = 0 := by
    simp [c, Fin.sum_univ_three]
  have hslack := hle 3 (by omega) c hsum
  have hexp : blockSlack p 3 (by omega) m σ c =
      tBlock p m σ (-a) + tBlock p m σ 0 + tBlock p m 0 a := by
    unfold blockSlack
    rw [show (∑ i : Fin (3 - 1), tBlock p m σ (c ⟨i.1, by omega⟩)) =
        tBlock p m σ (c 0) + tBlock p m σ (c 1) by
      rw [Fin.sum_univ_two]; rfl]
    simp [c]
  rw [hexp, tBlock_self_zero, tBlock_zero_eq p m hm0] at hslack
  unfold tBlock at hslack
  have hsub : -a + σ = σ - a := by ring
  rw [hsub] at hslack
  omega

lemma exists_strict_sym_gap_of_not_sym (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p)
    (hvalid : IsValidBlockClass p m σ) (hnsym : ¬ IsSymmetricBlockClass p m σ) :
    ∃ a : ZMod p, a ≠ 0 ∧ σ - a ≠ 0 ∧ t0 p m a + t0 p m (σ - a) < t0 p m σ := by
  unfold IsSymmetricBlockClass at hnsym
  push Not at hnsym
  rcases hnsym with ⟨a, ha⟩
  have hle := t0_add_t0_sub_le_of_valid p m σ hvalid a
  have hne := ha (σ - a)
  have hlt : t0 p m a + t0 p m (σ - a) < t0 p m σ := lt_of_le_of_ne hle hne
  refine ⟨a, ?_, ?_, hlt⟩
  · rintro rfl
    simp [t0_zero p m hvalid.1] at hlt
  · intro h0
    have hσa : a = σ := by
      have := congrArg (· + a) h0
      simpa using this.symm
    rw [h0, hσa, t0_zero p m hvalid.1] at hlt
    omega

/-- Splitting a sum over `Fin n` into the first `n - 1` terms plus the last term. -/
lemma fin_sum_prefix_last {M : Type*} [AddCommMonoid M] (n : ℕ) (hn : 1 ≤ n) (g : Fin n → M) :
    (∑ i : Fin (n - 1), g ⟨i.1, by omega⟩) + g ⟨n - 1, by omega⟩ = ∑ i : Fin n, g i := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : n ≠ 0)
  rw [Fin.sum_univ_castSucc]
  rfl

/-- If `T^m` is valid and non-symmetric, then for every `d ≥ 3` there is a nonzero residue
`z : ZMod p` that never appears in coordinate `d - 1` of any tight length-`d` codeword. -/
lemma exists_missing_last_coord_of_not_sym
    (p : ℕ) [NeZero p] (d : ℕ) (hd : 3 ≤ d)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hvalid : IsValidBlockClass p m σ)
    (hnsym : ¬ IsSymmetricBlockClass p m σ) :
    ∃ z : ZMod p, z ≠ 0 ∧
      ∀ c : Fin d → ZMod p,
        (∑ i : Fin d, c i) = 0 →
        blockSlack p d (by omega) m σ c = 0 →
        c ⟨d - 1, by omega⟩ ≠ z := by
  rcases exists_strict_sym_gap_of_not_sym p m σ hvalid hnsym with ⟨a, ha0, hba0, hlt⟩
  by_contra hall
  push Not at hall
  rcases hall a ha0 with ⟨c₁, hc₁sum, hc₁tight, hc₁last⟩
  rcases hall (σ - a) hba0 with ⟨c₂, hc₂sum, hc₂tight, hc₂last⟩
  let D : ℕ := 2 * d - 1
  let c : Fin D → ZMod p := fun i =>
    if h1 : i.1 < d - 1 then c₁ ⟨i.1, by omega⟩
    else if h2 : i.1 < 2 * d - 2 then c₂ ⟨i.1 - (d - 1), by omega⟩
    else σ
  have hsum_split : ∀ {M : Type} [AddCommMonoid M] (f : ZMod p → M),
      (∑ i : Fin (D - 1), f (c ⟨i.1, by omega⟩)) =
      (∑ i : Fin (d - 1), f (c₁ ⟨i.1, by omega⟩)) +
      (∑ i : Fin (d - 1), f (c₂ ⟨i.1, by omega⟩)) := by
    intro M _ f
    have hD1 : D - 1 = (d - 1) + (d - 1) := by omega
    let g : ℕ → M := fun k => if hk : k < D then f (c ⟨k, hk⟩) else 0
    have hL : (∑ i : Fin (D - 1), f (c ⟨i.1, by omega⟩)) =
        ∑ k ∈ Finset.range (D - 1), g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      have hiD : i.1 < D := by omega
      simp [g, hiD]
    have hR1 : (∑ i : Fin (d - 1), f (c₁ ⟨i.1, by omega⟩)) =
        ∑ k ∈ Finset.range (d - 1), g k := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      have hiD : i.1 < D := by omega
      simp [g, c, hiD, i.2]
    have hR2 : (∑ i : Fin (d - 1), f (c₂ ⟨i.1, by omega⟩)) =
        ∑ k ∈ Finset.range (d - 1), g ((d - 1) + k) := by
      rw [← Fin.sum_univ_eq_sum_range]
      apply Finset.sum_congr rfl
      intro i _
      have hiD : (d - 1) + i.1 < D := by omega
      have hnot1 : ¬ ((d - 1) + i.1 < d - 1) := by omega
      have h2 : (d - 1) + i.1 < 2 * d - 2 := by omega
      have hsub : (d - 1) + i.1 - (d - 1) = i.1 := by omega
      simp [g, c, hiD, hnot1, h2, hsub]
    rw [hL, hD1, Finset.sum_range_add, ← hR1, ← hR2]
  have hc_last : c ⟨D - 1, by omega⟩ = σ := by
    have h1 : ¬ (D - 1 < d - 1) := by omega
    have h2 : ¬ (D - 1 < 2 * d - 2) := by omega
    simp [c, h1, h2]
  have hc1_pref : (∑ i : Fin (d - 1), c₁ ⟨i.1, by omega⟩) = -a := by
    have h := fin_sum_prefix_last d (by omega) c₁
    rw [hc₁sum, hc₁last] at h
    exact eq_neg_of_add_eq_zero_left h
  have hc2_pref : (∑ i : Fin (d - 1), c₂ ⟨i.1, by omega⟩) = -(σ - a) := by
    have h := fin_sum_prefix_last d (by omega) c₂
    rw [hc₂sum, hc₂last] at h
    exact eq_neg_of_add_eq_zero_left h
  have hc_sum : (∑ i : Fin D, c i) = 0 := by
    rw [← fin_sum_prefix_last D (by omega) c]
    have hs := hsum_split (fun x : ZMod p => x)
    rw [hs, hc1_pref, hc2_pref, hc_last]
    ring
  have hslack_le := hvalid.2 D (by omega) c hc_sum
  unfold blockSlack at hc₁tight hc₂tight hslack_le
  have hts := hsum_split (tBlock p m σ)
  rw [hts, hc_last, tBlock_zero_eq p m hvalid.1] at hslack_le
  rw [hc₁last, tBlock_zero_eq p m hvalid.1] at hc₁tight
  rw [hc₂last, tBlock_zero_eq p m hvalid.1] at hc₂tight
  omega

/-- Base case `m ≡ false`: every tight-pair-additive function is a scalar multiple of `t0`. -/
lemma additive_unique_of_m_false
    (p : ℕ) [NeZero p] (hp : 3 ≤ p)
    (m : ZMod p → Bool) (hm : ∀ j : ZMod p, m j = false)
    (v : ZMod p → ℝ)
    (hv0 : v 0 = 0)
    (hvadd : ∀ a b : ZMod p, t0 p m a + t0 p m b = t0 p m (a + b) → v a + v b = v (a + b)) :
    ∃ γ : ℝ, ∀ x : ZMod p, v x = γ * (t0 p m x : ℝ) := by
  refine ⟨v 1, ?_⟩
  have hval : ∀ k : ℕ, k < p → v (k : ZMod p) = v 1 * (k : ℝ) := by
    intro k hk
    induction k with
    | zero => simp [hv0]
    | succ k ih =>
      have hk' : k < p := by omega
      have h1 : (1 : ZMod p).val = 1 := by
        simpa using ZMod.val_natCast_of_lt (a := 1) (n := p) (by omega)
      have htk : t0 p m (k : ZMod p) = (k : ℤ) := by
        simp [t0, hm, ZMod.val_natCast_of_lt hk']
      have ht1 : t0 p m (1 : ZMod p) = 1 := by
        simp [t0, hm, h1]
      have hcast : ((k : ZMod p) + 1) = ((k + 1 : ℕ) : ZMod p) := by push_cast; rfl
      have htks : t0 p m ((k : ZMod p) + 1) = (k : ℤ) + 1 := by
        rw [hcast]
        unfold t0
        rw [hm, ZMod.val_natCast_of_lt hk]
        simp
      have htight : t0 p m (k : ZMod p) + t0 p m 1 = t0 p m ((k : ZMod p) + 1) := by
        rw [htk, ht1, htks]
      have hstep := hvadd (k : ZMod p) 1 htight
      rw [← hcast, ← hstep, ih hk']
      push_cast
      ring
  intro x
  have hxt : t0 p m x = (x.val : ℤ) := by simp [t0, hm]
  rw [hxt]
  have hx := hval x.val (ZMod.val_lt x)
  rw [ZMod.natCast_zmod_val] at hx
  simpa using hx

/-- In reflection coordinates, all-length validity reduces to subadditivity of `t0`. -/
lemma valid_of_reflection_subadditive {p : ℕ} [NeZero p] {m : ZMod p → Bool} {σ : ZMod p}
    (hm : m 0 = false)
    (hr : ∀ x, t0 p m x + t0 p m (σ - x) = t0 p m σ)
    (ha : ∀ x y, t0 p m (x + y) ≤ t0 p m x + t0 p m y) :
    IsValidBlockClass p m σ := by
  refine ⟨hm, ?_⟩
  intro d hd c hc
  let f : Fin (d - 1) → ZMod p := fun i => -c ⟨i.val, by omega⟩
  have bound (s : Finset (Fin (d - 1))) :
      t0 p m (∑ i ∈ s, f i) ≤ ∑ i ∈ s, t0 p m (f i) := by
    induction s using Finset.induction_on with
    | empty => simp [t0_zero p m hm]
    | @insert i s hi ih =>
      rw [Finset.sum_insert hi, Finset.sum_insert hi]
      exact le_trans (ha _ _) (add_le_add_right ih _)
  have hlast : c ⟨d - 1, by omega⟩ = ∑ i, f i := by
    have h := (fin_sum_prefix_last d (by omega) c).trans hc
    rw [show (∑ i, f i) = -(∑ i : Fin (d - 1), c ⟨i.val, by omega⟩) from
      Finset.sum_neg_distrib (fun i : Fin (d - 1) => c ⟨i.val, by omega⟩)]
    exact eq_neg_of_add_eq_zero_left ((add_comm _ _).trans h)
  have hshift (i : Fin (d - 1)) :
      tBlock p m σ (c ⟨i.val, by omega⟩) = -t0 p m (f i) := by
    have h := hr (f i)
    rw [show σ - f i = c ⟨i.val, by omega⟩ + σ by simp [f, add_comm]] at h
    unfold tBlock
    omega
  unfold blockSlack
  simp_rw [hshift]
  rw [Finset.sum_neg_distrib, tBlock_zero_eq p m hm, hlast]
  have := bound Finset.univ
  omega

/-- For symmetric weights, subadditivity of `t0` is equivalent to the peak-triple lower bound. -/
lemma subadditive_iff_peak_triples {p : ℕ} [NeZero p] {m : ZMod p → Bool} {σ : ZMod p}
    (hr : ∀ x, t0 p m x + t0 p m (σ - x) = t0 p m σ) :
    (∀ x y, t0 p m (x + y) ≤ t0 p m x + t0 p m y) ↔
    ∀ x y z : ZMod p, x + y + z = σ →
      t0 p m σ ≤ t0 p m x + t0 p m y + t0 p m z := by
  constructor
  · intro ha x y z h
    rw [show z = σ - (x + y) by rw [← h]; abel]
    linarith [hr (x + y), ha x y]
  · intro ht x y
    linarith [hr (x + y), ht x y (σ - (x + y)) (by abel)]

end RosnesHelmlingSpcFacets
