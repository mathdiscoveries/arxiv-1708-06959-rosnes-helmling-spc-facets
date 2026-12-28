/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RosnesHelmlingSpcFacets.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Data.Fin.VecNotation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.LinearAlgebra.Dimension.Finrank
import Mathlib.LinearAlgebra.Dimension.StrongRankCondition
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.LinearAlgebra.StdBasis
import Mathlib.Tactic.Abel
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Proof of the Canonical Tight-Span Rank Biconditional (`RosnesHelmlingSpcFacets.Assembly`)

Establishes both directions of the canonical tight-span rank biconditional (`IsFacetDefiningAt ↔
IsSymmetricBlockClass`) for Conjecture 1 (`conj:facetsymmetric`) of Rosnes and Helmling
(`arXiv:1708.06959v2`) for every odd prime `p ≥ 3` and every code length `d ≥ 3` (transport from
this canonical inequality to the full inequality family `Θ^m` uses cited Definition 12 / Theorem 2,
Proposition 1, Lemma 9, Corollary 6, and Lemma 16 of `arXiv:1708.06959v2`, outside Lean):
- Forward (`facet_imp_symmetric`): any valid non-symmetric class omits a nonzero final
  coordinate among tight codewords, producing a second linearly independent annihilator
  functional and forcing the tight-difference span dimension to be at most `d(p - 1) - 2`.
- Reverse (`cyclic_weights`, `cycle_rigidity`, `symmetric_facet_of_additive_unique`):
  every valid symmetric class admits a nonzero tight step `a ∈ ZMod p` whose additive cycle
  generates the prime field and forces every tight-pair-additive functional to be a scalar
  multiple of `t0`, yielding unique facet normal and dimension `d(p - 1) - 1`.
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets

private lemma cycle_const {p : ℕ} [Fact (Nat.Prime p)] (a : ZMod p) (ha : a ≠ 0)
    (w : ZMod p → ℝ) (h : ∀ x, w x ≤ w (x + a)) (x y : ZMod p) : w x ≤ w y := by
  have hi : ∀ n : ℕ, w x ≤ w (x + (n : ZMod p) * a) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ, add_mul, one_mul, ← add_assoc]
      exact ih.trans (h _)
  have he := hi ((y - x) / a).val
  rwa [ZMod.natCast_zmod_val, div_mul_cancel₀ _ ha, show x + (y - x) = y by abel] at he

private lemma cycle_unique
    {p : ℕ} [Fact (Nat.Prime p)] (m : ZMod p → Bool) (hm : m 0 = false)
    (a : ZMod p) (ha : a ≠ 0)
    (hedge : ∀ x, t0 p m x + t0 p m a = t0 p m (x + a) ∨
      t0 p m (x + a) + t0 p m (-a) = t0 p m x)
    (v : ZMod p → ℝ) (hv0 : v 0 = 0)
    (hv : ∀ x y, t0 p m x + t0 p m y = t0 p m (x + y) → v x + v y = v (x + y)) :
    ∃ γ : ℝ, ∀ x : ZMod p, v x = γ * (t0 p m x : ℝ) := by
  let r := v a / (t0 p m a : ℝ)
  let w := fun x => v x - r * (t0 p m x : ℝ)
  have pos : 0 < a.val := by
    by_contra! h
    apply ha
    rw [← ZMod.natCast_zmod_val a, show a.val = 0 by omega, Nat.cast_zero]
  have ht : 0 < t0 p m a := by unfold t0; split <;> omega
  have wa : w a = 0 := by
    have ht' : (t0 p m a : ℝ) ≠ 0 := by exact_mod_cast ht.ne'
    exact sub_eq_zero.mpr (div_mul_cancel₀ _ ht').symm
  have wz : w 0 = 0 := by simp [w, hv0, t0, hm]
  have pair : ∀ x y, t0 p m x + t0 p m y = t0 p m (x + y) →
      w x + w y = w (x + y) := by
    intro x y h
    dsimp [w]
    rw [← hv x y h, ← h, Int.cast_add]
    ring
  have step (x) : w x = w (x + a) ∨ w (x + a) + w (-a) = w x := by
    rcases hedge x with h | h
    · left
      simpa only [wa, add_zero] using pair x a h
    · right
      have he : x + a + -a = x := by simp
      simpa only [he] using pair (x + a) (-a) (by rw [he]; exact h)
  refine ⟨r, fun x => sub_eq_zero.mp (show w x = 0 from ?_)⟩
  rcases le_total (w (-a)) 0 with h | h
  · have hc := cycle_const a ha w (by intro z; rcases step z with e | e <;> linarith)
    exact (le_antisymm (hc x 0) (hc 0 x)).trans wz
  · have hc := cycle_const a ha (fun z => -w z) (by
      intro z
      rcases step z with e | e <;> linarith)
    exact (neg_injective (le_antisymm (hc x 0) (hc 0 x))).trans wz

private lemma weight_cast {p : ℕ} [Fact (Nat.Prime p)] (m : ZMod p → Bool) (x : ZMod p) :
    (t0 p m x : ZMod p) = x := by
  unfold t0
  split <;> simp

private lemma reflect_weight {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hs : IsSymmetricBlockClass p m σ) (x : ZMod p) :
    t0 p m x + t0 p m (σ - x) = t0 p m σ := by
  obtain ⟨y, hy⟩ := hs x
  have hc := congrArg (fun n : ℤ => (n : ZMod p)) hy
  simp only [Int.cast_add, weight_cast] at hc
  rw [show σ - x = y by rw [← hc]; abel]
  exact hy

private lemma weight_subadd {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hv : IsValidBlockClass p m σ)
    (hs : IsSymmetricBlockClass p m σ) (a b : ZMod p) :
    t0 p m (a + b) ≤ t0 p m a + t0 p m b := by
  have hc := hv.2 3 (by decide) ![-a, -b, a + b] (by simp [Fin.sum_univ_three]; abel)
  unfold blockSlack at hc
  change (∑ i : Fin 2, _) + _ ≤ 0 at hc
  rw [Fin.sum_univ_two] at hc
  change tBlock p m σ (-a) + tBlock p m σ (-b) + tBlock p m 0 (a + b) ≤ 0 at hc
  have hz : t0 p m 0 = 0 := t0_zero p m hv.1
  unfold tBlock at hc
  rw [add_zero, hz, show -a + σ = σ - a by abel, show -b + σ = σ - b by abel] at hc
  linarith [reflect_weight hs a, reflect_weight hs b]

private lemma weight_upper {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hp : 3 ≤ p) (hs : IsSymmetricBlockClass p m σ) :
    t0 p m σ ≤ 2 * (p : ℤ) - 2 := by
  have h2 : (2 : ZMod p) ≠ 0 := by
    have h : ¬ p ∣ 2 := fun hd => by have := Nat.le_of_dvd (by decide : 0 < 2) hd; omega
    simpa using mt (ZMod.natCast_eq_zero_iff 2 p).mp h
  have he : σ - σ / 2 = σ / 2 := by
    apply sub_eq_iff_eq_add.mpr
    rw [← mul_two, div_mul_cancel₀ _ h2]
  have hh := reflect_weight hs (σ / 2)
  rw [he] at hh
  have hb : t0 p m σ < 2 * (p : ℤ) := by
    have := ZMod.val_lt σ
    unfold t0
    split <;> omega
  omega

private lemma opposite_weights {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hp : 3 ≤ p) (hm : m 0 = false) (hs : IsSymmetricBlockClass p m σ) :
    (∃ a : ZMod p, a ≠ 0 ∧ t0 p m a + t0 p m (-a) = (p : ℤ)) ∨
    (∀ a : ZMod p, a ≠ 0 → t0 p m a + t0 p m (-a) = 2 * (p : ℤ)) := by
  by_cases h : ∃ a : ZMod p, a ≠ 0 ∧ t0 p m a + t0 p m (-a) = (p : ℤ)
  · exact Or.inl h
  right
  let f := fun a : ZMod p => t0 p m a + t0 p m (-a)
  let g := fun a : ZMod p => 2 * (p : ℤ) - (if a = 0 then 2 * (p : ℤ) else 0)
  have le (a : ZMod p) : g a ≤ f a := by
    by_cases ha : a = 0
    · simp [g, f, ha, t0, hm]
    have hpos : 0 < f a := by
      have ha' : 0 < a.val := by
        by_contra! h'
        exact ha (by rw [← ZMod.natCast_zmod_val a, show a.val = 0 by omega]; simp)
      unfold f t0
      split_ifs <;> omega
    have hd : (p : ℤ) ∣ f a := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp
      (by simp [f, weight_cast])
    have hne : f a ≠ p := fun he => h ⟨a, ha, he⟩
    have hle := Int.le_of_dvd hpos hd
    have hsub := Int.le_of_dvd (show 0 < f a - p by omega) (dvd_sub hd (dvd_refl _))
    simp only [g, ha, ↓reduceIte]
    omega
  have hf : ∑ a, f a = (p : ℤ) * t0 p m σ := by
    have hn : ∑ a, t0 p m (-a) = ∑ a, t0 p m a := Equiv.sum_comp (Equiv.neg (ZMod p)) (t0 p m)
    have hr : ∑ a, t0 p m (σ - a) = ∑ a, t0 p m a := Equiv.sum_comp (Equiv.subLeft σ) (t0 p m)
    unfold f
    rw [Finset.sum_add_distrib, hn]
    calc
      _ = ∑ a, (t0 p m a + t0 p m (σ - a)) := by rw [Finset.sum_add_distrib, hr]
      _ = _ := by simp [reflect_weight hs, ZMod.card]
  have hg : ∑ a, g a = (p : ℤ) * (2 * (p : ℤ) - 2) := by
    simp [g, Finset.sum_sub_distrib, ZMod.card]
    ring
  intro a ha
  have ge : g a = 2 * (p : ℤ) := by simp [g, ha]
  change f a = _
  rw [← ge]
  by_contra ne
  have hlt := Finset.sum_lt_sum (s := Finset.univ) (fun i _ => le i)
    ⟨a, Finset.mem_univ _, lt_of_le_of_ne (le a) (Ne.symm ne)⟩
  rw [hf, hg] at hlt
  exact (not_lt_of_ge (mul_le_mul_of_nonneg_left (weight_upper hp hs) (by positivity))) hlt

private lemma tight_cycle {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hp : 3 ≤ p) (hv : IsValidBlockClass p m σ) (hs : IsSymmetricBlockClass p m σ) :
    ∃ a : ZMod p, a ≠ 0 ∧ ∀ x,
      t0 p m x + t0 p m a = t0 p m (x + a) ∨
      t0 p m (x + a) + t0 p m (-a) = t0 p m x := by
  have hz : t0 p m 0 = 0 := t0_zero p m hv.1
  rcases opposite_weights hp hv.1 hs with ⟨a, ha, h⟩ | h
  · refine ⟨a, ha, fun x => ?_⟩
    have h1 := weight_subadd hv hs x a
    have h2 := weight_subadd hv hs (x + a) (-a)
    rw [add_neg_cancel_right] at h2
    by_cases he : t0 p m x + t0 p m a = t0 p m (x + a)
    · exact Or.inl he
    right
    have hd : (p : ℤ) ∣ t0 p m x + t0 p m a - t0 p m (x + a) :=
      (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp (by simp [weight_cast])
    have := Int.le_of_dvd (show 0 < t0 p m x + t0 p m a - t0 p m (x + a) by omega) hd
    omega
  · have hn : σ ≠ 0 := by
      intro he
      have he' := reflect_weight hs 1
      rw [he, zero_sub, hz] at he'
      have := h 1 one_ne_zero
      omega
    refine ⟨σ, hn, fun x => ?_⟩
    by_cases hx : x = 0
    · left; simp [hx, hz]
    right
    have hr := reflect_weight hs (-x)
    rw [sub_neg_eq_add, add_comm σ x] at hr
    linarith [h σ hn, h x hx]

private lemma dim_normals {E : Type} [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    (W : Submodule ℝ E) :
    Module.finrank ℝ W + Module.finrank ℝ W.dualAnnihilator = Module.finrank ℝ E := by
  have hr := W.subtype.dualMap.finrank_range_add_finrank_ker
  have hsur : Function.Surjective W.subtype.dualMap :=
    LinearMap.dualMap_surjective_of_injective W.subtype_injective
  rw [LinearMap.range_eq_top.mpr hsur, finrank_top] at hr
  have hk : LinearMap.ker W.subtype.dualMap = W.dualAnnihilator := by
    ext f
    rw [LinearMap.mem_ker, Submodule.mem_dualAnnihilator]
    constructor
    · intro h x hx
      exact DFunLike.congr_fun h (⟨x, hx⟩ : W)
    · intro h
      ext x
      exact h x x.property
  rw [hk] at hr
  simpa using hr

private noncomputable def evalRows {p n : ℕ} [NeZero p] (w : Fin n × ZMod p → ℝ) :
    Module.Dual ℝ (Fin n × ZMod p → ℝ) where
  toFun := fun x => w ⬝ᵥ x
  map_add' := dotProduct_add w
  map_smul' := fun r x => dotProduct_smul r w x

private lemma evalRows_single {p n : ℕ} [NeZero p] (w : Fin n × ZMod p → ℝ) (j : Fin n × ZMod p) :
    evalRows w (Pi.single j 1) = w j := by
  change w ⬝ᵥ Pi.single j 1 = _
  rw [dotProduct_single, mul_one]

private lemma evalRows_onto {p n : ℕ} [NeZero p] (φ : Module.Dual ℝ (Fin n × ZMod p → ℝ)) :
    ∃ w, φ = evalRows w := by
  refine ⟨fun j => φ (Pi.single j 1), ?_⟩
  apply (Pi.basisFun ℝ (Fin n × ZMod p)).ext
  intro i
  rw [Pi.basisFun_apply, evalRows_single]

private lemma evalRows_cw {p n : ℕ} [NeZero p] (w : Fin n × ZMod p → ℝ) (c : Fin n → ZMod p) :
    evalRows w (cwDiff p n c) = ∑ i, (w (i, c i) - w (i, 0)) := by
  change (∑ j, w j * cwDiff p n c j) = _
  rw [Fintype.sum_prod_type]
  apply Finset.sum_congr rfl
  intro i _
  simp [cwDiff, mul_sub, Finset.sum_sub_distrib, mul_ite]

private lemma evalRows_tight {p n : ℕ} [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) (hd : 1 ≤ n)
    (w : Fin n × ZMod p → ℝ) :
    evalRows w ∈ (Submodule.span ℝ (tightDiffSet p n hd m σ)).dualAnnihilator ↔
    ∀ c : Fin n → ZMod p, (∑ i, c i) = 0 → blockSlack p n hd m σ c = 0 →
      ∑ i, (w (i, c i) - w (i, 0)) = 0 := by
  rw [Submodule.mem_dualAnnihilator]
  constructor
  · intro h c hc hs
    rw [← evalRows_cw]
    exact h _ (Submodule.subset_span ⟨c, hc, hs, rfl⟩)
  · intro h
    have he : Submodule.span ℝ (tightDiffSet p n hd m σ) ≤ LinearMap.ker (evalRows w) := by
      apply Submodule.span_le.mpr
      rintro _ ⟨c, hc, hs, rfl⟩
      rw [SetLike.mem_coe, LinearMap.mem_ker, evalRows_cw]
      exact h c hc hs
    exact fun _ hx => he hx

private noncomputable def rowMap {p n : ℕ} [NeZero p] (L : Fin n × ZMod p → ℝ) :
    ((Fin n → ℝ) × ℝ) →ₗ[ℝ] Module.Dual ℝ (Fin n × ZMod p → ℝ) where
  toFun := fun q => evalRows (fun j => q.1 j.1 + q.2 * L j)
  map_add' := by
    intro x y
    apply (Pi.basisFun ℝ (Fin n × ZMod p)).ext
    intro i
    simp only [Pi.basisFun_apply, LinearMap.add_apply, evalRows_single, Prod.fst_add,
      Prod.snd_add, Pi.add_apply]
    ring
  map_smul' := by
    intro r x
    apply (Pi.basisFun ℝ (Fin n × ZMod p)).ext
    intro i
    simp [Pi.basisFun_apply, evalRows_single]
    ring

private lemma normals_criterion {p n : ℕ} [NeZero p] (hp : 3 ≤ p) (hn : 3 ≤ n)
    (m : ZMod p → Bool) (σ : ZMod p) (L : Fin n × ZMod p → ℝ)
    (hz : ∀ i, L (i, 0) = 0) (hne : ∃ j, L j ≠ 0)
    (ht : ∀ c : Fin n → ZMod p, blockSlack p n (by omega) m σ c = 0 →
      ∑ i, L (i, c i) = 0) :
    IsFacetDefiningAt p n (by omega) m σ ↔
    ∀ w : Fin n × ZMod p → ℝ,
      (∀ c : Fin n → ZMod p, (∑ i, c i) = 0 → blockSlack p n (by omega) m σ c = 0 →
       ∑ i, (w (i, c i) - w (i, 0)) = 0) →
      ∃ r : ℝ, ∀ i a, w (i, a) - w (i, 0) = r * L (i, a) := by
  let W := Submodule.span ℝ (tightDiffSet p n (by omega) m σ)
  have inj : Function.Injective (rowMap L) := by
    rintro ⟨u, r⟩ ⟨v, s⟩ h
    have he (i) (a : ZMod p) : u i + r * L (i, a) = v i + s * L (i, a) := by
      have he' := DFunLike.congr_fun h (Pi.single (i, a) 1)
      simpa only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, evalRows_single] using he'
    have huv : u = v := funext fun i => by simpa [hz] using he i 0
    subst v
    obtain ⟨⟨i, a⟩, hj⟩ := hne
    have hrs := mul_right_cancel₀ hj (add_left_cancel (he i a))
    rw [hrs]
  have incl : LinearMap.range (rowMap L) ≤ W.dualAnnihilator := by
    rintro _ ⟨⟨u, r⟩, rfl⟩
    apply (evalRows_tight m σ (by omega) (fun j => u j.1 + r * L j)).mpr
    intro c _ hs
    simp [hz, ← Finset.mul_sum, ht c hs]
  have dim := dim_normals W
  rw [Module.finrank_pi, Fintype.card_prod, Fintype.card_fin, ZMod.card] at dim
  have dr := LinearMap.finrank_range_of_inj inj
  rw [Module.finrank_prod, Module.finrank_pi, Fintype.card_fin, Module.finrank_self] at dr
  have hpn : n * (p - 1) = n * p - n := by rw [Nat.mul_sub, mul_one]
  have hlarge : n * 3 ≤ n * p := Nat.mul_le_mul_left _ hp
  change Module.finrank ℝ W = n * (p - 1) - 1 ↔ _
  constructor
  · intro h w hw
    have heq := Submodule.eq_of_le_of_finrank_eq incl (by omega)
    have hw' : evalRows w ∈ W.dualAnnihilator := (evalRows_tight m σ _ w).mpr hw
    rw [← heq] at hw'
    obtain ⟨⟨u, r⟩, hr⟩ := hw'
    have hentry (i) (a : ZMod p) : u i + r * L (i, a) = w (i, a) := by
      have he' := DFunLike.congr_fun hr (Pi.single (i, a) 1)
      simpa only [rowMap, LinearMap.coe_mk, AddHom.coe_mk, evalRows_single] using he'
    refine ⟨r, fun i a => ?_⟩
    rw [← hentry, ← hentry, hz]
    ring
  · intro h
    have heq : LinearMap.range (rowMap L) = W.dualAnnihilator := by
      apply le_antisymm incl
      intro φ hφ
      obtain ⟨w, rfl⟩ := evalRows_onto φ
      obtain ⟨r, hr⟩ := h w ((evalRows_tight m σ _ w).mp hφ)
      refine ⟨(fun i => w (i, 0), r), ?_⟩
      change evalRows (fun j => w (j.1, 0) + r * L j) = evalRows w
      congr 1
      funext ⟨i, a⟩
      dsimp
      linarith [hr i a]
    rw [heq] at dr
    omega

private lemma prefix_bound {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hv : IsValidBlockClass p m σ) (hn : 2 ≤ n)
    (u : Fin n → ZMod p) (x : ZMod p) (hs : (∑ i, u i) + x = 0) :
    (∑ i, tBlock p m σ (u i)) + t0 p m x ≤ 0 := by
  let c : Fin (n + 1) → ZMod p := Fin.snoc u x
  have hc : (∑ i, c i) = 0 := by
    rw [Fin.sum_univ_castSucc]
    simpa only [c, Fin.snoc_castSucc, Fin.snoc_last] using hs
  have h := hv.2 (n + 1) (by omega) c hc
  change (∑ i : Fin n, tBlock p m σ (c i.castSucc)) +
    tBlock p m 0 (c (Fin.last n)) ≤ 0 at h
  have hz : t0 p m 0 = 0 := t0_zero p m hv.1
  have hh : tBlock p m 0 x = t0 p m x := by simp [tBlock, hz]
  simpa only [c, Fin.snoc_castSucc, Fin.snoc_last, hh] using h

private lemma prefix_missing {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hv : IsValidBlockClass p m σ) (hn : 2 ≤ n)
    (hns : ¬ IsSymmetricBlockClass p m σ) :
    ∃ z : ZMod p, z ≠ 0 ∧ ∀ u : Fin n → ZMod p,
      (∑ i, u i) + z = 0 → (∑ i, tBlock p m σ (u i)) + t0 p m z ≠ 0 := by
  have hz : t0 p m 0 = 0 := t0_zero p m hv.1
  by_contra! h
  apply hns
  intro x
  refine ⟨σ - x, ?_⟩
  by_cases hx : x = 0
  · simp [hx, hz]
  by_cases hy : σ - x = 0
  · rw [hy, hz, sub_eq_zero.mp hy, add_zero]
  obtain ⟨u, hu, hu'⟩ := h x hx
  obtain ⟨v, hv₁, hv₂⟩ := h (σ - x) hy
  have hs : (∑ i, Fin.append u v i) + σ = 0 := by
    rw [Fin.sum_univ_add]
    simp only [Fin.append_left, Fin.append_right]
    linear_combination hu + hv₁
  have le := prefix_bound hv (by omega : 2 ≤ n + n) (Fin.append u v) σ hs
  rw [Fin.sum_univ_add] at le
  simp only [Fin.append_left, Fin.append_right] at le
  have hb := prefix_bound hv (by decide : 2 ≤ 2) ![-x, 0] x (by simp [Fin.sum_univ_two])
  rw [Fin.sum_univ_two] at hb
  change tBlock p m σ (-x) + tBlock p m σ 0 + t0 p m x ≤ 0 at hb
  unfold tBlock at hb
  rw [zero_add, show -x + σ = σ - x by abel] at hb
  omega

private lemma sigma_nonzero {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hm : m 0 = false) (hσ : IsSigma p m σ) : σ ≠ 0 := by
  intro he
  have ht := hσ 1
  have hv : 0 < (1 : ZMod p).val := by
    by_contra! hc
    have h1 := ZMod.natCast_zmod_val (1 : ZMod p)
    rw [show (1 : ZMod p).val = 0 by omega, Nat.cast_zero] at h1
    exact zero_ne_one h1
  rw [he, show t0 p m 0 = 0 by simp [t0, hm]] at ht
  unfold t0 at ht
  split at ht <;> omega

private lemma sum_two_positions {p n : ℕ} [Fact (Nat.Prime p)] {G : Type} [AddCommGroup G]
    (f : Fin n → ZMod p → G) (hz : ∀ i, f i 0 = 0) (i j : Fin n) (hij : i ≠ j)
    (a b : ZMod p) :
    (∑ k, f k (if k = i then a else if k = j then b else 0)) = f i a + f j b := by
  have he (k : Fin n) : f k (if k = i then a else if k = j then b else 0) =
      (if k = i then f i a else 0) + (if k = j then f j b else 0) := by
    by_cases h : k = i
    · simp [h, hij]
    by_cases h' : k = j
    · simp [h', Ne.symm hij]
    simp [h, h', hz]
  simp_rw [he]
  simp [Finset.sum_add_distrib]

private lemma prefix_rigidity {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hn : 2 ≤ n)
    (reflected : ∀ a, t0 p m a + t0 p m (σ - a) = t0 p m σ)
    (unique : ∀ v : ZMod p → ℝ, v 0 = 0 →
      (∀ x y, t0 p m x + t0 p m y = t0 p m (x + y) → v x + v y = v (x + y)) →
      ∃ r : ℝ, ∀ x, v x = r * (t0 p m x : ℝ))
    (u : Fin n → ZMod p → ℝ) (v : ZMod p → ℝ)
    (hu : ∀ i, u i 0 = 0) (hv : v 0 = 0)
    (h : ∀ y : Fin n → ZMod p, ∀ x, (∑ i, y i) + x = 0 →
      (∑ i, tBlock p m σ (y i)) + t0 p m x = 0 → (∑ i, u i (y i)) + v x = 0) :
    ∃ r : ℝ, (∀ i a, u i a = r * (tBlock p m σ a : ℝ)) ∧
      ∀ x, v x = r * (t0 p m x : ℝ) := by
  have hb (x) : tBlock p m σ (-x) = -t0 p m x := by
    unfold tBlock
    rw [show -x + σ = σ - x by abel]
    linarith [reflected x]
  have hz : tBlock p m σ 0 = 0 := by simp [tBlock]
  have pair (i j : Fin n) (hij : i ≠ j) (x y)
      (he : t0 p m x + t0 p m y = t0 p m (x + y)) :
      u i (-x) + u j (-y) + v (x + y) = 0 := by
    rw [← sum_two_positions u hu i j hij (-x) (-y)]
    apply h
    · rw [sum_two_positions (fun _ z => z) (fun _ => rfl) i j hij (-x) (-y)]
      abel
    · rw [sum_two_positions (fun _ => tBlock p m σ) (fun _ => hz) i j hij (-x) (-y),
        hb, hb, ← he]
      abel
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨1, by omega⟩
  have hij : i ≠ j := by simp [i, j]
  have unit (k : Fin n) (x) : u k (-x) + v x = 0 := by
    obtain ⟨l, hl⟩ : ∃ l : Fin n, k ≠ l := by
      by_cases hk : k = i
      · exact ⟨j, hk.symm ▸ hij⟩
      exact ⟨i, hk⟩
    have h0 : t0 p m 0 = 0 := by simpa using reflected 0
    simpa [hu] using pair k l hl x 0 (by simp [h0])
  obtain ⟨r, hr⟩ := unique v hv (by
    intro x y hxy
    linarith [pair i j hij x y hxy, unit i x, unit j y])
  refine ⟨r, ?_, hr⟩
  intro k a
  have hh := unit k (-a)
  rw [neg_neg, hr] at hh
  have ht := hb (-a)
  rw [neg_neg] at ht
  rw [ht, Int.cast_neg]
  linarith

private noncomputable def coeff {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) (m : ZMod p → Bool)
    (σ : ZMod p) (j : Fin (n + 1) × ZMod p) : ℝ :=
  if j.1 = Fin.last n then (t0 p m j.2 : ℝ) else (tBlock p m σ j.2 : ℝ)

private lemma coeff_head {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} {m : ZMod p → Bool} {σ : ZMod p}
    (i : Fin n) (a : ZMod p) :
    coeff n m σ (i.castSucc, a) = (tBlock p m σ a : ℝ) := by
  simp [coeff]

private lemma coeff_tail {p : ℕ} [Fact (Nat.Prime p)] {n : ℕ} {m : ZMod p → Bool} {σ : ZMod p}
    (a : ZMod p) :
    coeff n m σ (Fin.last n, a) = (t0 p m a : ℝ) := by
  simp [coeff]

private lemma slack_prefix {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hm : m 0 = false) (c : Fin (n + 1) → ZMod p) :
    blockSlack p (n + 1) (by omega) m σ c =
      (∑ i : Fin n, tBlock p m σ (c i.castSucc)) + t0 p m (c (Fin.last n)) := by
  have ht : ∀ a, tBlock p m 0 a = t0 p m a := tBlock_zero_eq p m hm
  unfold blockSlack
  rw [ht]
  rfl

private def NormalUnique {p : ℕ} [Fact (Nat.Prime p)] (n : ℕ) (m : ZMod p → Bool)
    (σ : ZMod p) : Prop :=
  ∀ w : Fin (n + 1) × ZMod p → ℝ,
    (∀ c : Fin (n + 1) → ZMod p, (∑ i, c i) = 0 →
      blockSlack p (n + 1) (by omega) m σ c = 0 →
      ∑ i, (w (i, c i) - w (i, 0)) = 0) →
    ∃ r : ℝ, ∀ i a, w (i, a) - w (i, 0) = r * coeff n m σ (i, a)

private lemma nonzero_peak {p : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hm : m 0 = false) (hσ : IsSigma p m σ) :
    (t0 p m σ : ℝ) ≠ 0 := by
  have hn : t0 p m σ ≠ 0 := by
    intro h
    apply sigma_nonzero hm hσ
    rw [← weight_cast m σ, h, Int.cast_zero]
  exact_mod_cast hn

private lemma dimension_iff {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hp : 3 ≤ p) (hn : 2 ≤ n) (hm : m 0 = false) (hσ : IsSigma p m σ) :
    IsFacetDefiningAt p (n + 1) (by omega) m σ ↔ NormalUnique n m σ := by
  apply normals_criterion hp (by omega) m σ (coeff n m σ)
  · intro i
    simp [coeff, tBlock, t0, hm]
  · exact ⟨(Fin.last n, σ), by rw [coeff_tail]; exact nonzero_peak hm hσ⟩
  · intro c h
    rw [slack_prefix hm] at h
    rw [Fin.sum_univ_castSucc]
    simp only [coeff_head, coeff_tail]
    exact_mod_cast h

private lemma necessary {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hn : 2 ≤ n) (hσ : IsSigma p m σ) (hv : IsValidBlockClass p m σ)
    (hu : NormalUnique n m σ) : IsSymmetricBlockClass p m σ := by
  by_contra hns
  obtain ⟨z, hz, hmiss⟩ := prefix_missing hv hn hns
  let w : Fin (n + 1) × ZMod p → ℝ :=
    fun j => if j.1 = Fin.last n ∧ j.2 = z then 1 else 0
  have ht (c : Fin (n + 1) → ZMod p) (hs : (∑ i, c i) = 0)
      (hc : blockSlack p (n + 1) (by omega) m σ c = 0) :
      ∑ i, (w (i, c i) - w (i, 0)) = 0 := by
    rw [Fin.sum_univ_castSucc] at hs
    rw [slack_prefix hv.1] at hc
    have hnz : c (Fin.last n) ≠ z := by
      intro he
      rw [he] at hs hc
      exact hmiss (fun i => c i.castSucc) hs hc
    rw [Fin.sum_univ_castSucc]
    simp [w, hnz, Ne.symm hz]
  obtain ⟨r, hr⟩ := hu w ht
  let i : Fin n := ⟨0, by omega⟩
  have h1 := hr i.castSucc (-σ)
  have h2 := hr (Fin.last n) z
  have h0 : t0 p m 0 = 0 := t0_zero p m hv.1
  simp [w, coeff_head, tBlock, h0] at h1
  simp [w, coeff_tail, Ne.symm hz] at h2
  have hnz := nonzero_peak hv.1 hσ
  have hr0 : r = 0 := by
    by_contra hrn
    simp [hrn] at h1
    exact hnz (by rw [h1, Int.cast_zero])
  simp [hr0] at h2

private lemma sufficient {p n : ℕ} [Fact (Nat.Prime p)] {m : ZMod p → Bool} {σ : ZMod p}
    (hn : 2 ≤ n) (hv : IsValidBlockClass p m σ) (hs : IsSymmetricBlockClass p m σ)
    (unique : ∀ v : ZMod p → ℝ, IsTightPairAdditive p m v →
      ∃ r : ℝ, ∀ x, v x = r * (t0 p m x : ℝ)) : NormalUnique n m σ := by
  intro w hw
  let u : Fin n → ZMod p → ℝ := fun i a => w (i.castSucc, a) - w (i.castSucc, 0)
  let v : ZMod p → ℝ := fun a => w (Fin.last n, a) - w (Fin.last n, 0)
  have h (y : Fin n → ZMod p) (x : ZMod p) (he : (∑ i, y i) + x = 0)
      (ht : (∑ i, tBlock p m σ (y i)) + t0 p m x = 0) :
      (∑ i, u i (y i)) + v x = 0 := by
    let c : Fin (n + 1) → ZMod p := Fin.snoc y x
    have hsum : (∑ i, c i) = 0 := by
      rw [Fin.sum_univ_castSucc]
      simpa only [c, Fin.snoc_castSucc, Fin.snoc_last] using he
    have hsl : blockSlack p (n + 1) (by omega) m σ c = 0 := by
      rw [slack_prefix hv.1]
      simpa only [c, Fin.snoc_castSucc, Fin.snoc_last] using ht
    have hw' := hw c hsum hsl
    rw [Fin.sum_univ_castSucc] at hw'
    simpa only [c, Fin.snoc_castSucc, Fin.snoc_last, u, v] using hw'
  obtain ⟨r, hu, hv'⟩ := prefix_rigidity hn (reflect_weight hs)
    (fun v h0 hpair => unique v ⟨h0, hpair⟩) u v (by simp [u]) (by simp [v]) h
  refine ⟨r, ?_⟩
  intro i x
  cases i using Fin.lastCases with
  | last => rw [coeff_tail]; exact hv' x
  | cast j => rw [coeff_head]; exact hu j x

/-- Forward direction of Rosnes–Helmling Conjecture 1: every facet-defining valid basic
building block class over an odd prime field `F_p` (`p ≥ 3`) is symmetric. -/
theorem facet_imp_symmetric
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (d : ℕ) (hd : 3 ≤ d)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hσ : IsSigma p m σ)
    (hvalid : IsValidBlockClass p m σ)
    (hfacet : IsFacetDefiningAt p d (by omega) m σ) :
    IsSymmetricBlockClass p m σ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : 2 ≤ n := by omega
  exact necessary hn hσ hvalid ((dimension_iff hp hn hvalid.1 hσ).mp hfacet)

/-- Dual linear-algebra reduction: for a valid symmetric basic building block class,
1-variable tight-pair-additive rigidity implies facet-definingness at every length `d ≥ 3`. -/
theorem symmetric_facet_of_additive_unique
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (d : ℕ) (hd : 3 ≤ d)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hσ : IsSigma p m σ)
    (hvalid : IsValidBlockClass p m σ)
    (hsym : IsSymmetricBlockClass p m σ)
    (huniq : ∀ v : ZMod p → ℝ, IsTightPairAdditive p m v →
      ∃ γ : ℝ, ∀ x : ZMod p, v x = γ * (t0 p m x : ℝ)) :
    IsFacetDefiningAt p d (by omega) m σ := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show d ≠ 0 by omega)
  have hn : 2 ≤ n := by omega
  exact (dimension_iff hp hn hvalid.1 hσ).mpr (sufficient hn hvalid hsym huniq)

/-- Every valid symmetric basic building block class over an odd prime field `F_p` (`p ≥ 3`)
has subadditive weights `t0` and admits a nonzero tight cycle step `a ∈ ZMod p`. -/
theorem cyclic_weights
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hvalid : IsValidBlockClass p m σ)
    (hsym : IsSymmetricBlockClass p m σ) :
    (∀ a b, t0 p m (a + b) ≤ t0 p m a + t0 p m b) ∧
    (∃ a : ZMod p, a ≠ 0 ∧ ∀ x,
      t0 p m x + t0 p m a = t0 p m (x + a) ∨
      t0 p m (x + a) + t0 p m (-a) = t0 p m x) := by
  exact ⟨weight_subadd hvalid hsym, tight_cycle hp hvalid hsym⟩

/-- Cyclic additive rigidity on `ZMod p` for prime `p`: a single nonzero tight step `a`
forces every tight-pair-additive functional `v` to be a scalar multiple of `t0`. -/
theorem cycle_rigidity
    (p : ℕ) [Fact (Nat.Prime p)] (m : ZMod p → Bool) (hm : m 0 = false)
    (a : ZMod p) (ha : a ≠ 0)
    (hedge : ∀ x, t0 p m x + t0 p m a = t0 p m (x + a) ∨
      t0 p m (x + a) + t0 p m (-a) = t0 p m x)
    (v : ZMod p → ℝ) (hv : IsTightPairAdditive p m v) :
    ∃ γ : ℝ, ∀ x : ZMod p, v x = γ * (t0 p m x : ℝ) := by
  exact cycle_unique m hm a ha hedge v hv.1 hv.2

/-- Sufficient direction of the dual normal-uniqueness characterization of `IsFacetDefiningAt`
at length `n + 1 ≥ 3` for primes `p ≥ 3`. The equivalence is `dimension_iff`.
With `m 0 = false` and `IsSigma p m σ`, this direction needs no all-length validity assumption. -/
theorem isFacetDefiningAt_of_normal_unique
    {p n : ℕ} [Fact (Nat.Prime p)] (hp : 3 ≤ p) (hn : 2 ≤ n)
    {m : ZMod p → Bool} {σ : ZMod p}
    (hm : m 0 = false) (hσ : IsSigma p m σ)
    (huniq : ∀ w : Fin (n + 1) × ZMod p → ℝ,
      (∀ c : Fin (n + 1) → ZMod p, (∑ i, c i) = 0 →
        blockSlack p (n + 1) (by omega) m σ c = 0 →
        ∑ i, (w (i, c i) - w (i, 0)) = 0) →
      ∃ r : ℝ,
        (∀ (i : Fin n) (a : ZMod p),
          w (i.castSucc, a) - w (i.castSucc, 0) = r * (tBlock p m σ a : ℝ)) ∧
        (∀ a : ZMod p,
          w (Fin.last n, a) - w (Fin.last n, 0) = r * (t0 p m a : ℝ))) :
    IsFacetDefiningAt p (n + 1) (by omega) m σ := by
  apply (dimension_iff hp hn hm hσ).mpr
  intro w hw
  obtain ⟨r, hhead, htail⟩ := huniq w hw
  refine ⟨r, fun i a => ?_⟩
  cases i using Fin.lastCases with
  | last => rw [coeff_tail]; exact htail a
  | cast j => rw [coeff_head]; exact hhead j a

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
  constructor
  · exact facet_imp_symmetric p hp d hd m σ hσ hvalid
  · intro hsym
    apply symmetric_facet_of_additive_unique p hp d hd m σ hσ hvalid hsym
    intro v hv
    obtain ⟨_, a, ha, he⟩ := cyclic_weights p hp m σ hvalid hsym
    exact cycle_rigidity p m hvalid.1 a ha he v hv

end RosnesHelmlingSpcFacets
