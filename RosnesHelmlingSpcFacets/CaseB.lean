/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RosnesHelmlingSpcFacets.Defs
import RosnesHelmlingSpcFacets.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Case B Characterization for Odd Primes (`RosnesHelmlingSpcFacets.CaseB`)

Proves that for every odd prime `p ≥ 3`, Case B of the opposite-weight dichotomy
(`m 0 = false`, `IsSymmetricBlockClass p m σ`, and `t0 p m a + t0 p m (-a) = 2 * p`
for every nonzero `a : ZMod p`) characterizes precisely the alternating mask
`m'(j) = decide (j.val % 2 = 1)` with maximizer `σ = -2`, peak `2 * p - 2`,
step recurrence `t0 p m (x - 2) = t0 p m x - 2` for `x ≠ 0`, `IsSigma`, and
`IsValidBlockClass`.
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets

private lemma odd_of_prime_ge_three {p : ℕ} [Fact (Nat.Prime p)] (hp : 3 ≤ p) :
    p % 2 = 1 := by
  have hndvd : ¬ 2 ∣ p := by
    intro h
    rcases (Fact.out : Nat.Prime p).eq_one_or_self_of_dvd 2 h with h1 | h2 <;> omega
  omega

private lemma weight_cast_neZero {p : ℕ} [NeZero p] (m : ZMod p → Bool) (x : ZMod p) :
    (t0 p m x : ZMod p) = x := by
  unfold t0
  split_ifs <;> simp

private lemma reflect_weight_neZero {p : ℕ} [NeZero p] {m : ZMod p → Bool} {σ : ZMod p}
    (hs : IsSymmetricBlockClass p m σ) (x : ZMod p) :
    t0 p m x + t0 p m (σ - x) = t0 p m σ := by
  obtain ⟨y, hy⟩ := hs x
  have hc := congrArg (fun n : ℤ => (n : ZMod p)) hy
  simp only [Int.cast_add, weight_cast_neZero] at hc
  rw [show σ - x = y by rw [← hc]; abel]
  exact hy

private lemma exists_two_mul_rep {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1) (x : ZMod p) :
    ∃ k : ℕ, k < p ∧ ((2 * k : ℕ) : ZMod p) = x := by
  have hlt : x.val < p := ZMod.val_lt x
  by_cases hev : x.val % 2 = 0
  · refine ⟨x.val / 2, by omega, ?_⟩
    rw [show 2 * (x.val / 2) = x.val by omega, ZMod.natCast_zmod_val]
  · refine ⟨(x.val + p) / 2, by omega, ?_⟩
    rw [show 2 * ((x.val + p) / 2) = x.val + p by omega, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero]

private lemma t0_alternating_two_mul {p : ℕ} [NeZero p] (hp_odd : p % 2 = 1)
    {m : ZMod p → Bool} (hm : ∀ j : ZMod p, m j = decide (j.val % 2 = 1))
    {k : ℕ} (hk : k < p) :
    t0 p m ((2 * k : ℕ) : ZMod p) = 2 * (k : ℤ) := by
  by_cases h2k : 2 * k < p
  · have hv : ((2 * k : ℕ) : ZMod p).val = 2 * k := ZMod.val_natCast_of_lt h2k
    unfold t0
    rw [hm, hv]
    have hmod : (2 * k) % 2 = 0 := by omega
    simp [hmod]
  · have hcast : ((2 * k : ℕ) : ZMod p) = ((2 * k - p : ℕ) : ZMod p) := by
      conv_lhs => rw [show (2 * k : ℕ) = (2 * k - p) + p by omega]
      rw [Nat.cast_add, ZMod.natCast_self, add_zero]
    have hv : ((2 * k : ℕ) : ZMod p).val = 2 * k - p := by
      rw [hcast]
      exact ZMod.val_natCast_of_lt (by omega)
    unfold t0
    rw [hm, hv]
    have hmod : (2 * k - p) % 2 = 1 := by omega
    simp [hmod]
    omega

private lemma neg_two_eq_two_mul_pred {p : ℕ} [NeZero p] (hp : 3 ≤ p) :
    (-2 : ZMod p) = ((2 * (p - 1) : ℕ) : ZMod p) := by
  have h : ((2 * (p - 1) : ℕ) : ZMod p) + ((2 : ℕ) : ZMod p) = 0 := by
    rw [← Nat.cast_add, show 2 * (p - 1) + 2 = 2 * p by omega,
        Nat.cast_mul, ZMod.natCast_self, mul_zero]
  simp only [Nat.cast_ofNat] at h
  exact (eq_neg_of_add_eq_zero_left h).symm

private lemma caseB_forward
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hm0 : m 0 = false) (hsym : IsSymmetricBlockClass p m σ)
    (hB : ∀ a : ZMod p, a ≠ 0 → t0 p m a + t0 p m (-a) = 2 * (p : ℤ)) :
    (∀ j : ZMod p, m j = decide (j.val % 2 = 1)) ∧ σ = (-2 : ZMod p) := by
  have hp_odd : p % 2 = 1 := odd_of_prime_ge_three hp
  have hsum1 : (∑ a : ZMod p, (t0 p m a + t0 p m (-a))) = (p : ℤ) * t0 p m σ := by
    have hn : (∑ a : ZMod p, t0 p m (-a)) = ∑ a : ZMod p, t0 p m a :=
      Equiv.sum_comp (Equiv.neg (ZMod p)) (t0 p m)
    have hr : (∑ a : ZMod p, t0 p m (σ - a)) = ∑ a : ZMod p, t0 p m a :=
      Equiv.sum_comp (Equiv.subLeft σ) (t0 p m)
    rw [Finset.sum_add_distrib, hn]
    calc
      (∑ a : ZMod p, t0 p m a) + ∑ a : ZMod p, t0 p m a
          = ∑ a : ZMod p, (t0 p m a + t0 p m (σ - a)) := by
            rw [Finset.sum_add_distrib, hr]
      _ = (p : ℤ) * t0 p m σ := by
            simp [reflect_weight_neZero hsym, ZMod.card]
  have hsum2 : (∑ a : ZMod p, (t0 p m a + t0 p m (-a))) = (p : ℤ) * (2 * (p : ℤ) - 2) := by
    have hpt : ∀ a : ZMod p,
        t0 p m a + t0 p m (-a) = 2 * (p : ℤ) - (if a = 0 then 2 * (p : ℤ) else 0) := by
      intro a
      by_cases ha : a = 0
      · simp [ha, t0_zero p m hm0]
      · simp [ha, hB a ha]
    simp_rw [hpt]
    simp [Finset.sum_sub_distrib, ZMod.card]
    ring
  have hp_ne : (p : ℤ) ≠ 0 := by omega
  have hpeak : t0 p m σ = 2 * (p : ℤ) - 2 :=
    mul_left_cancel₀ hp_ne (hsum1.symm.trans hsum2)
  have hσval : σ.val = p - 2 := by
    have hlt := ZMod.val_lt σ
    unfold t0 at hpeak
    split_ifs at hpeak <;> omega
  have hσeq : σ = (-2 : ZMod p) := by
    have h : ((p - 2 : ℕ) : ZMod p) + ((2 : ℕ) : ZMod p) = 0 := by
      rw [← Nat.cast_add, Nat.sub_add_cancel (by omega : 2 ≤ p), ZMod.natCast_self]
    simp only [Nat.cast_ofNat] at h
    rw [← ZMod.natCast_zmod_val σ, hσval]
    exact eq_neg_of_add_eq_zero_left h
  have hstep : ∀ x : ZMod p, x ≠ 0 → t0 p m (x - 2) = t0 p m x - 2 := by
    intro x hx
    have hr := reflect_weight_neZero hsym (-x)
    rw [hpeak, hσeq, show (-2 : ZMod p) - -x = x - 2 by abel] at hr
    have hb := hB x hx
    omega
  have htwo : ∀ k : ℕ, k < p → t0 p m ((2 * k : ℕ) : ZMod p) = 2 * (k : ℤ) := by
    intro k
    induction k with
    | zero =>
      intro _
      simp [t0_zero p m hm0]
    | succ k ih =>
      intro hk
      let x : ZMod p := ((2 * (k + 1) : ℕ) : ZMod p)
      have hx0 : x ≠ 0 := by
        intro hx
        have hdvd : p ∣ 2 * (k + 1) := (ZMod.natCast_eq_zero_iff (2 * (k + 1)) p).mp hx
        rcases (Fact.out : Nat.Prime p).dvd_mul.mp hdvd with h2 | hk1
        · have := Nat.le_of_dvd (by decide : 0 < 2) h2; omega
        · have := Nat.le_of_dvd (by omega : 0 < k + 1) hk1; omega
      have hsub : x - 2 = ((2 * k : ℕ) : ZMod p) := by
        dsimp [x]
        push_cast
        ring
      have hs := hstep x hx0
      rw [hsub, ih (by omega)] at hs
      change t0 p m x = 2 * ((k + 1 : ℕ) : ℤ)
      push_cast
      omega
  refine ⟨?_, hσeq⟩
  intro j
  have hlt := ZMod.val_lt j
  by_cases hev : j.val % 2 = 0
  · have ht := htwo (j.val / 2) (by omega)
    rw [show 2 * (j.val / 2) = j.val by omega, ZMod.natCast_zmod_val] at ht
    unfold t0 at ht
    cases hmj : m j
    · simp [hev]
    · simp [hmj] at ht; omega
  · have ht := htwo ((j.val + p) / 2) (by omega)
    rw [show 2 * ((j.val + p) / 2) = j.val + p by omega, Nat.cast_add,
        ZMod.natCast_zmod_val, ZMod.natCast_self, add_zero] at ht
    unfold t0 at ht
    have hodd : j.val % 2 = 1 := by omega
    cases hmj : m j
    · simp [hmj] at ht; omega
    · simp [hodd]

private lemma alternating_properties
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hm : ∀ j : ZMod p, m j = decide (j.val % 2 = 1))
    (hσ : σ = (-2 : ZMod p)) :
    m 0 = false ∧
    IsSymmetricBlockClass p m σ ∧
    (∀ a : ZMod p, a ≠ 0 → t0 p m a + t0 p m (-a) = 2 * (p : ℤ)) ∧
    t0 p m σ = 2 * (p : ℤ) - 2 ∧
    (∀ x : ZMod p, x ≠ 0 → t0 p m (x - 2) = t0 p m x - 2) ∧
    IsSigma p m σ ∧
    IsValidBlockClass p m σ := by
  subst hσ
  have hp_odd : p % 2 = 1 := odd_of_prime_ge_three hp
  have hm0 : m 0 = false := by
    rw [hm]
    simp
  have hpeak : t0 p m (-2 : ZMod p) = 2 * (p : ℤ) - 2 := by
    rw [neg_two_eq_two_mul_pred hp, t0_alternating_two_mul hp_odd hm (by omega)]
    omega
  have hrefl : ∀ x : ZMod p, t0 p m x + t0 p m ((-2 : ZMod p) - x) = t0 p m (-2 : ZMod p) := by
    intro x
    obtain ⟨k, hk, rfl⟩ := exists_two_mul_rep hp_odd x
    by_cases hkp : k = p - 1
    · subst hkp
      rw [← neg_two_eq_two_mul_pred hp, sub_self, t0_zero p m hm0, add_zero]
    · have hsub : (-2 : ZMod p) - ((2 * k : ℕ) : ZMod p) =
          ((2 * (p - 1 - k) : ℕ) : ZMod p) := by
        rw [neg_two_eq_two_mul_pred hp]
        apply sub_eq_iff_eq_add.mpr
        rw [← Nat.cast_add, show 2 * (p - 1 - k) + 2 * k = 2 * (p - 1) by omega]
      rw [hsub, t0_alternating_two_mul hp_odd hm hk,
          t0_alternating_two_mul hp_odd hm (by omega), hpeak]
      omega
  have hsym : IsSymmetricBlockClass p m (-2 : ZMod p) := fun x => ⟨(-2 : ZMod p) - x, hrefl x⟩
  have hB : ∀ a : ZMod p, a ≠ 0 → t0 p m a + t0 p m (-a) = 2 * (p : ℤ) := by
    intro a ha
    obtain ⟨k, hk, rfl⟩ := exists_two_mul_rep hp_odd a
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact ha (by simp)
    have hneg : -((2 * k : ℕ) : ZMod p) = ((2 * (p - k) : ℕ) : ZMod p) := by
      have h : ((2 * (p - k) : ℕ) : ZMod p) + ((2 * k : ℕ) : ZMod p) = 0 := by
        rw [← Nat.cast_add, show 2 * (p - k) + 2 * k = 2 * p by omega,
            Nat.cast_mul, ZMod.natCast_self, mul_zero]
      exact (eq_neg_of_add_eq_zero_left h).symm
    rw [hneg, t0_alternating_two_mul hp_odd hm hk,
        t0_alternating_two_mul hp_odd hm (by omega)]
    omega
  have hstep : ∀ x : ZMod p, x ≠ 0 → t0 p m (x - 2) = t0 p m x - 2 := by
    intro x hx
    obtain ⟨k, hk, rfl⟩ := exists_two_mul_rep hp_odd x
    have hk0 : k ≠ 0 := by
      rintro rfl
      exact hx (by simp)
    have hsub : ((2 * k : ℕ) : ZMod p) - 2 = ((2 * (k - 1) : ℕ) : ZMod p) := by
      rw [show (2 * k : ℕ) = 2 * (k - 1) + 2 by omega]
      push_cast
      ring
    rw [hsub, t0_alternating_two_mul hp_odd hm (by omega),
        t0_alternating_two_mul hp_odd hm hk]
    omega
  have hsig : IsSigma p m (-2 : ZMod p) := by
    intro j
    obtain ⟨k, hk, rfl⟩ := exists_two_mul_rep hp_odd j
    rw [t0_alternating_two_mul hp_odd hm hk, hpeak]
    omega
  have hsubadd : ∀ x y : ZMod p, t0 p m (x + y) ≤ t0 p m x + t0 p m y := by
    intro x y
    obtain ⟨k₁, hk₁, rfl⟩ := exists_two_mul_rep hp_odd x
    obtain ⟨k₂, hk₂, rfl⟩ := exists_two_mul_rep hp_odd y
    have hsum : ((2 * k₁ : ℕ) : ZMod p) + ((2 * k₂ : ℕ) : ZMod p) =
        ((2 * ((k₁ + k₂) % p) : ℕ) : ZMod p) := by
      have hdiv : ((2 * (p * ((k₁ + k₂) / p)) : ℕ) : ZMod p) = 0 := by
        simp [Nat.cast_mul]
      calc ((2 * k₁ : ℕ) : ZMod p) + ((2 * k₂ : ℕ) : ZMod p)
          = ((2 * (k₁ + k₂) : ℕ) : ZMod p) := by rw [← Nat.cast_add, ← Nat.mul_add]
        _ = ((2 * ((k₁ + k₂) % p + p * ((k₁ + k₂) / p)) : ℕ) : ZMod p) :=
              congrArg (fun n : ℕ => ((2 * n : ℕ) : ZMod p))
                (by simpa [Nat.mul_comm] using (Nat.mod_add_div (k₁ + k₂) p).symm)
        _ = ((2 * ((k₁ + k₂) % p) : ℕ) : ZMod p) +
              ((2 * (p * ((k₁ + k₂) / p)) : ℕ) : ZMod p) := by
              rw [Nat.mul_add, Nat.cast_add]
        _ = ((2 * ((k₁ + k₂) % p) : ℕ) : ZMod p) := by rw [hdiv, add_zero]
    rw [hsum, t0_alternating_two_mul hp_odd hm (Nat.mod_lt _ (by omega)),
        t0_alternating_two_mul hp_odd hm hk₁,
        t0_alternating_two_mul hp_odd hm hk₂]
    have hmod : (k₁ + k₂) % p ≤ k₁ + k₂ := Nat.mod_le (k₁ + k₂) p
    omega
  have hval : IsValidBlockClass p m (-2 : ZMod p) :=
    valid_of_reflection_subadditive hm0 hrefl hsubadd
  exact ⟨hm0, hsym, hB, hpeak, hstep, hsig, hval⟩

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
  constructor
  · constructor
    · rintro ⟨hm0, hsym, hB⟩
      exact caseB_forward p hp m σ hm0 hsym hB
    · rintro ⟨hm, hσ⟩
      rcases alternating_properties p hp m σ hm hσ with ⟨hm0, hsym, hB, _, _, _, _⟩
      exact ⟨hm0, hsym, hB⟩
  · intro hm hσ
    rcases alternating_properties p hp m σ hm hσ with ⟨_, _, _, hpeak, hstep, hsig, hval⟩
    exact ⟨hpeak, hstep, hsig, hval⟩

end RosnesHelmlingSpcFacets
