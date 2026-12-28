/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RosnesHelmlingSpcFacets.Assembly
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

/-!
# Length-3 Facet-Rank-29 Non-Symmetric Witness at `p = 11` (`RosnesHelmlingSpcFacets.WitnessP11`)

Formalizes the concrete `p = 11` counterexample showing that validity at the target code length
`d = 3` alone does not suffice for the forward implication of `rosnes_helmling_facet_iff_symmetric`:
for `m(j) = decide (j = 3 ∨ j = 4)` and `σ = 4`,
- `m 0 = false`, `IsSigma 11 m 4`, and `¬ IsSymmetricBlockClass 11 m 4`;
- `blockSlack 11 3 _ m 4 c ≤ 0` for all `121` length-3 SPC codewords `c` (eliminating `c 2` by
  parity);
- `IsFacetDefiningAt 11 3 _ m 4` (tight-difference span has exact dimension `29 = 3(11 - 1) - 1`),
  proved via `isFacetDefiningAt_of_normal_unique` and linear elimination over `ℝ` on `29` explicit
  tight length-3 codewords;
- `¬ IsValidBlockClass 11 m 4`, witnessed at `d = 4` by `(10, 10, 10, 3)` with slack `11`.
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets

/-- The `p = 11` non-symmetric mask supported exactly on `{3, 4}` (`σ = 4`). -/
def m11Mask (j : ZMod 11) : Bool :=
  decide (j = (3 : ZMod 11) ∨ j = (4 : ZMod 11))

private def tb11 : ℕ → ℤ
  | 0 => 0
  | 1 => -10
  | 2 => -9
  | 3 => -8
  | 4 => -7
  | 5 => -6
  | 6 => -5
  | 7 => -15
  | 8 => -14
  | 9 => -13
  | _ => -1

private def t011 : ℕ → ℤ
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 14
  | 4 => 15
  | 5 => 5
  | 6 => 6
  | 7 => 7
  | 8 => 8
  | 9 => 9
  | _ => 10

private lemma zmod11_exhaust (a : ZMod 11) :
    a = 0 ∨ a = 1 ∨ a = 2 ∨ a = 3 ∨ a = 4 ∨
    a = 5 ∨ a = 6 ∨ a = 7 ∨ a = 8 ∨ a = 9 ∨ a = 10 := by
  have hlt : a.val < 11 := ZMod.val_lt a
  rw [← ZMod.natCast_zmod_val a]
  generalize hv : a.val = k
  rw [hv] at hlt
  match k with
  | 0  => simp
  | 1  => simp
  | 2  => simp
  | 3  => simp
  | 4  => simp
  | 5  => simp
  | 6  => simp
  | 7  => simp
  | 8  => simp
  | 9  => simp
  | 10 => simp
  | n + 11 => omega

private lemma m11Mask_zero : m11Mask 0 = false := by
  decide

private lemma tBlock_m11Mask_eq (x : ZMod 11) : tBlock 11 m11Mask 4 x = tb11 x.val := by
  rcases zmod11_exhaust x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma t0_m11Mask_eq (x : ZMod 11) : t0 11 m11Mask x = t011 x.val := by
  rcases zmod11_exhaust x with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma isSigma_m11Mask : IsSigma 11 m11Mask (4 : ZMod 11) := by
  intro j
  rw [t0_m11Mask_eq, t0_m11Mask_eq]
  rcases zmod11_exhaust j with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    decide

private lemma not_sym_m11Mask : ¬ IsSymmetricBlockClass 11 m11Mask (4 : ZMod 11) := by
  intro hsym
  rcases hsym (2 : ZMod 11) with ⟨y, hy⟩
  rw [t0_m11Mask_eq, t0_m11Mask_eq, t0_m11Mask_eq] at hy
  rcases zmod11_exhaust y with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
    (revert hy; decide)

private def p11D3Check : Bool :=
  (List.range 11).all fun x =>
    (List.range 11).all fun y =>
      decide (tb11 x + tb11 y + t011 ((22 - x - y) % 11) ≤ 0)

private lemma p11D3Check_true : p11D3Check = true := by
  decide

private lemma p11_pair_nat {x y : ℕ} (hx : x < 11) (hy : y < 11) :
    tb11 x + tb11 y + t011 ((22 - x - y) % 11) ≤ 0 := by
  have h0 := p11D3Check_true
  unfold p11D3Check at h0
  have h1 := List.all_eq_true.mp h0 x (List.mem_range.mpr hx)
  have h2 := List.all_eq_true.mp h1 y (List.mem_range.mpr hy)
  exact of_decide_eq_true h2

/-- At `p = 11`, the mask supported exactly on `{3, 4}` (`σ = 4`) has nonpositive slack on every length-3 SPC
codeword (eliminating the third coordinate by parity across all `121` pairs in `(ZMod 11)²`). -/
theorem p11_d3_valid :
    ∀ c : Fin 3 → ZMod 11, (∑ i : Fin 3, c i) = 0 →
      blockSlack 11 3 (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))
        m11Mask (4 : ZMod 11) c ≤ 0 := by
  intro c hc
  have hc2 : c 2 = -(c 0 + c 1) := by
    rw [Fin.sum_univ_three] at hc
    calc
      c 2 = (c 0 + c 1 + c 2) - (c 0 + c 1) := by abel
      _ = -(c 0 + c 1) := by rw [hc, zero_sub]
  have hx : (c 0).val < 11 := ZMod.val_lt (c 0)
  have hy : (c 1).val < 11 := ZMod.val_lt (c 1)
  have hsum : 22 - (c 0).val - (c 1).val + ((c 0).val + (c 1).val) = 22 := by omega
  have hcast : ((22 - (c 0).val - (c 1).val : ℕ) : ZMod 11) + (c 0 + c 1) = 0 := by
    calc
      ((22 - (c 0).val - (c 1).val : ℕ) : ZMod 11) + (c 0 + c 1)
          = ((22 - (c 0).val - (c 1).val : ℕ) : ZMod 11) +
            (((c 0).val : ZMod 11) + ((c 1).val : ZMod 11)) := by
              rw [ZMod.natCast_zmod_val, ZMod.natCast_zmod_val]
      _ = ((22 - (c 0).val - (c 1).val + ((c 0).val + (c 1).val) : ℕ) : ZMod 11) := by
            rw [Nat.cast_add, Nat.cast_add]
      _ = ((22 : ℕ) : ZMod 11) := by rw [hsum]
      _ = 0 := by decide
  have hneg : (-(c 0 + c 1)).val = (22 - (c 0).val - (c 1).val) % 11 := by
    rw [← eq_neg_of_add_eq_zero_left hcast, ZMod.val_natCast]
  unfold blockSlack
  change (∑ i : Fin 2, tBlock 11 m11Mask 4 (c ⟨i.1, _⟩)) + tBlock 11 m11Mask 0 (c 2) ≤ 0
  rw [Fin.sum_univ_two]
  change tBlock 11 m11Mask 4 (c 0) + tBlock 11 m11Mask 4 (c 1) + tBlock 11 m11Mask 0 (c 2) ≤ 0
  rw [hc2, tBlock_m11Mask_eq, tBlock_m11Mask_eq,
      tBlock_zero_eq 11 m11Mask m11Mask_zero, t0_m11Mask_eq, hneg]
  exact p11_pair_nat hx hy

/-- At `p = 11`, the mask supported exactly on `{3, 4}` (`σ = 4`) attains exact tight-difference rank
`29 = 3(11 - 1) - 1` at `d = 3`, proved by `isFacetDefiningAt_of_normal_unique` and linear
elimination over `ℝ` on `29` explicit tight codewords. -/
theorem p11_d3_facet :
    IsFacetDefiningAt 11 3 (Nat.le_trans (Nat.le_succ 1) (Nat.le_succ 2))
      m11Mask (4 : ZMod 11) := by
  have : Fact (Nat.Prime 11) := ⟨by decide⟩
  apply isFacetDefiningAt_of_normal_unique (p := 11) (n := 2) (by omega) (by omega)
    m11Mask_zero isSigma_m11Mask
  intro w hw
  let u0 : ZMod 11 → ℝ := fun a => w ((0 : Fin 3), a) - w ((0 : Fin 3), 0)
  let u1 : ZMod 11 → ℝ := fun a => w ((1 : Fin 3), a) - w ((1 : Fin 3), 0)
  let v  : ZMod 11 → ℝ := fun a => w ((2 : Fin 3), a) - w ((2 : Fin 3), 0)
  have hu0z : u0 0 = 0 := sub_self _
  have hu1z : u1 0 = 0 := sub_self _
  have hvz  : v 0 = 0 := sub_self _
  have htight (x y z : ZMod 11) (hsum : x + y + z = 0)
      (hsl : tb11 x.val + tb11 y.val + t011 z.val = 0) :
      u0 x + u1 y + v z = 0 := by
    have h := hw ![x, y, z]
      (by
        change (∑ i : Fin 3, (![x, y, z] : Fin 3 → ZMod 11) i) = 0
        rw [Fin.sum_univ_three]
        exact hsum)
      (by
        unfold blockSlack
        change (∑ i : Fin 2, tBlock 11 m11Mask 4 ((![x, y, z] : Fin 3 → ZMod 11) ⟨i.1, _⟩)) +
          tBlock 11 m11Mask 0 ((![x, y, z] : Fin 3 → ZMod 11) 2) = 0
        rw [Fin.sum_univ_two]
        change tBlock 11 m11Mask 4 x + tBlock 11 m11Mask 4 y + tBlock 11 m11Mask 0 z = 0
        rw [tBlock_m11Mask_eq, tBlock_m11Mask_eq,
            tBlock_zero_eq 11 m11Mask m11Mask_zero, t0_m11Mask_eq]
        exact hsl)
    change (∑ i : Fin 3, (w (i, (![x, y, z] : Fin 3 → ZMod 11) i) - w (i, 0))) = 0 at h
    rw [Fin.sum_univ_three] at h
    exact h
  -- 18 zero-padded tight rows relating u0, u1 to v
  have e_0_1  : u0 0 + u1 1  + v 10 = 0 := htight 0  1  10 (by decide) (by decide)
  have e_0_2  : u0 0 + u1 2  + v 9  = 0 := htight 0  2  9  (by decide) (by decide)
  have e_0_3  : u0 0 + u1 3  + v 8  = 0 := htight 0  3  8  (by decide) (by decide)
  have e_0_4  : u0 0 + u1 4  + v 7  = 0 := htight 0  4  7  (by decide) (by decide)
  have e_0_5  : u0 0 + u1 5  + v 6  = 0 := htight 0  5  6  (by decide) (by decide)
  have e_0_6  : u0 0 + u1 6  + v 5  = 0 := htight 0  6  5  (by decide) (by decide)
  have e_0_7  : u0 0 + u1 7  + v 4  = 0 := htight 0  7  4  (by decide) (by decide)
  have e_0_8  : u0 0 + u1 8  + v 3  = 0 := htight 0  8  3  (by decide) (by decide)
  have e_0_10 : u0 0 + u1 10 + v 1  = 0 := htight 0  10 1  (by decide) (by decide)
  have e_1_0  : u0 1  + u1 0 + v 10 = 0 := htight 1  0  10 (by decide) (by decide)
  have e_2_0  : u0 2  + u1 0 + v 9  = 0 := htight 2  0  9  (by decide) (by decide)
  have e_3_0  : u0 3  + u1 0 + v 8  = 0 := htight 3  0  8  (by decide) (by decide)
  have e_4_0  : u0 4  + u1 0 + v 7  = 0 := htight 4  0  7  (by decide) (by decide)
  have e_5_0  : u0 5  + u1 0 + v 6  = 0 := htight 5  0  6  (by decide) (by decide)
  have e_6_0  : u0 6  + u1 0 + v 5  = 0 := htight 6  0  5  (by decide) (by decide)
  have e_7_0  : u0 7  + u1 0 + v 4  = 0 := htight 7  0  4  (by decide) (by decide)
  have e_8_0  : u0 8  + u1 0 + v 3  = 0 := htight 8  0  3  (by decide) (by decide)
  have e_10_0 : u0 10 + u1 0 + v 1  = 0 := htight 10 0  1  (by decide) (by decide)
  -- 11 coupling tight rows determining all 10 nonzero v-coordinates and u0 9, u1 9
  have e_10_10 : u0 10 + u1 10 + v 2  = 0 := htight 10 10 2  (by decide) (by decide)
  have e_6_6   : u0 6  + u1 6  + v 10 = 0 := htight 6  6  10 (by decide) (by decide)
  have e_1_6   : u0 1  + u1 6  + v 4  = 0 := htight 1  6  4  (by decide) (by decide)
  have e_2_10  : u0 2  + u1 10 + v 10 = 0 := htight 2  10 10 (by decide) (by decide)
  have e_2_6   : u0 2  + u1 6  + v 3  = 0 := htight 2  6  3  (by decide) (by decide)
  have e_2_5   : u0 2  + u1 5  + v 4  = 0 := htight 2  5  4  (by decide) (by decide)
  have e_4_4   : u0 4  + u1 4  + v 3  = 0 := htight 4  4  3  (by decide) (by decide)
  have e_3_5   : u0 3  + u1 5  + v 3  = 0 := htight 3  5  3  (by decide) (by decide)
  have e_3_4   : u0 3  + u1 4  + v 4  = 0 := htight 3  4  4  (by decide) (by decide)
  have e_9_10  : u0 9  + u1 10 + v 3  = 0 := htight 9  10 3  (by decide) (by decide)
  have e_10_9  : u0 10 + u1 9  + v 3  = 0 := htight 10 9  3  (by decide) (by decide)
  -- Sequential linear elimination in terms of r = v 1
  have hu0_1  : u0 1  = -v 10 := by linarith only [e_1_0, hu1z]
  have hu0_2  : u0 2  = -v 9  := by linarith only [e_2_0, hu1z]
  have hu0_3  : u0 3  = -v 8  := by linarith only [e_3_0, hu1z]
  have hu0_4  : u0 4  = -v 7  := by linarith only [e_4_0, hu1z]
  have hu0_5  : u0 5  = -v 6  := by linarith only [e_5_0, hu1z]
  have hu0_6  : u0 6  = -v 5  := by linarith only [e_6_0, hu1z]
  have hu0_7  : u0 7  = -v 4  := by linarith only [e_7_0, hu1z]
  have hu0_8  : u0 8  = -v 3  := by linarith only [e_8_0, hu1z]
  have hu0_10 : u0 10 = -v 1  := by linarith only [e_10_0, hu1z]
  have hu1_1  : u1 1  = -v 10 := by linarith only [e_0_1, hu0z]
  have hu1_2  : u1 2  = -v 9  := by linarith only [e_0_2, hu0z]
  have hu1_3  : u1 3  = -v 8  := by linarith only [e_0_3, hu0z]
  have hu1_4  : u1 4  = -v 7  := by linarith only [e_0_4, hu0z]
  have hu1_5  : u1 5  = -v 6  := by linarith only [e_0_5, hu0z]
  have hu1_6  : u1 6  = -v 5  := by linarith only [e_0_6, hu0z]
  have hu1_7  : u1 7  = -v 4  := by linarith only [e_0_7, hu0z]
  have hu1_8  : u1 8  = -v 3  := by linarith only [e_0_8, hu0z]
  have hu1_10 : u1 10 = -v 1  := by linarith only [e_0_10, hu0z]
  have hv2  : v 2 = 2 * v 1 := by linarith only [e_10_10, hu0_10, hu1_10]
  have hv10 : v 10 = 2 * v 5 := by linarith only [e_6_6, hu0_6, hu1_6]
  have hv4  : v 4 = 3 * v 5 := by linarith only [e_1_6, hu0_1, hu1_6, hv10]
  have hv9  : v 9 = 2 * v 5 - v 1 := by linarith only [e_2_10, hu0_2, hu1_10, hv10]
  have hv3  : v 3 = 3 * v 5 - v 1 := by linarith only [e_2_6, hu0_2, hu1_6, hv9]
  have hv6  : v 6 = v 5 + v 1 := by linarith only [e_2_5, hu0_2, hu1_5, hv4, hv9]
  have hv7  : 2 * v 7 = 3 * v 5 - v 1 := by linarith only [e_4_4, hu0_4, hu1_4, hv3]
  have hv8  : v 8 = 2 * v 5 - 2 * v 1 := by linarith only [e_3_5, hu0_3, hu1_5, hv3, hv6]
  have hv5  : v 5 = 5 * v 1 := by linarith only [e_3_4, hu0_3, hu1_4, hv4, hv7, hv8]
  have hu0_9 : u0 9 = -13 * v 1 := by linarith only [e_9_10, hu1_10, hv3, hv5]
  have hu1_9 : u1 9 = -13 * v 1 := by linarith only [e_10_9, hu0_10, hv3, hv5]
  have htb (k : ZMod 11) (n : ℤ) (r : ℝ)
      (h1 : tb11 k.val = n) (h2 : (n : ℝ) = r) :
      (tBlock 11 m11Mask 4 k : ℝ) = r := by
    rw [tBlock_m11Mask_eq, h1, h2]
  have ht0 (k : ZMod 11) (n : ℤ) (r : ℝ)
      (h1 : t011 k.val = n) (h2 : (n : ℝ) = r) :
      (t0 11 m11Mask k : ℝ) = r := by
    rw [t0_m11Mask_eq, h1, h2]
  refine ⟨v 1, ?_, ?_⟩
  · intro i a
    match i with
    | ⟨0, _⟩ =>
      change u0 a = v 1 * (tBlock 11 m11Mask 4 a : ℝ)
      rcases zmod11_exhaust a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [htb 0  0     0     (by decide) (by simp)]; linarith only [hu0z]
      · rw [htb 1  (-10) (-10) (by decide) (by simp)]; linarith only [hu0_1, hv10, hv5]
      · rw [htb 2  (-9)  (-9)  (by decide) (by simp)]; linarith only [hu0_2, hv9, hv5]
      · rw [htb 3  (-8)  (-8)  (by decide) (by simp)]; linarith only [hu0_3, hv8, hv5]
      · rw [htb 4  (-7)  (-7)  (by decide) (by simp)]; linarith only [hu0_4, hv7, hv5]
      · rw [htb 5  (-6)  (-6)  (by decide) (by simp)]; linarith only [hu0_5, hv6, hv5]
      · rw [htb 6  (-5)  (-5)  (by decide) (by simp)]; linarith only [hu0_6, hv5]
      · rw [htb 7  (-15) (-15) (by decide) (by simp)]; linarith only [hu0_7, hv4, hv5]
      · rw [htb 8  (-14) (-14) (by decide) (by simp)]; linarith only [hu0_8, hv3, hv5]
      · rw [htb 9  (-13) (-13) (by decide) (by simp)]; linarith only [hu0_9]
      · rw [htb 10 (-1)  (-1)  (by decide) (by simp)]; linarith only [hu0_10]
    | ⟨1, _⟩ =>
      change u1 a = v 1 * (tBlock 11 m11Mask 4 a : ℝ)
      rcases zmod11_exhaust a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rw [htb 0  0     0     (by decide) (by simp)]; linarith only [hu1z]
      · rw [htb 1  (-10) (-10) (by decide) (by simp)]; linarith only [hu1_1, hv10, hv5]
      · rw [htb 2  (-9)  (-9)  (by decide) (by simp)]; linarith only [hu1_2, hv9, hv5]
      · rw [htb 3  (-8)  (-8)  (by decide) (by simp)]; linarith only [hu1_3, hv8, hv5]
      · rw [htb 4  (-7)  (-7)  (by decide) (by simp)]; linarith only [hu1_4, hv7, hv5]
      · rw [htb 5  (-6)  (-6)  (by decide) (by simp)]; linarith only [hu1_5, hv6, hv5]
      · rw [htb 6  (-5)  (-5)  (by decide) (by simp)]; linarith only [hu1_6, hv5]
      · rw [htb 7  (-15) (-15) (by decide) (by simp)]; linarith only [hu1_7, hv4, hv5]
      · rw [htb 8  (-14) (-14) (by decide) (by simp)]; linarith only [hu1_8, hv3, hv5]
      · rw [htb 9  (-13) (-13) (by decide) (by simp)]; linarith only [hu1_9]
      · rw [htb 10 (-1)  (-1)  (by decide) (by simp)]; linarith only [hu1_10]
    | ⟨_ + 2, h⟩ => omega
  · intro a
    change v a = v 1 * (t0 11 m11Mask a : ℝ)
    rcases zmod11_exhaust a with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · rw [ht0 0  0  0  (by decide) (by simp)]; linarith only [hvz]
    · rw [ht0 1  1  1  (by decide) (by simp)]; exact (mul_one _).symm
    · rw [ht0 2  2  2  (by decide) (by simp)]; linarith only [hv2]
    · rw [ht0 3  14 14 (by decide) (by simp)]; linarith only [hv3, hv5]
    · rw [ht0 4  15 15 (by decide) (by simp)]; linarith only [hv4, hv5]
    · rw [ht0 5  5  5  (by decide) (by simp)]; linarith only [hv5]
    · rw [ht0 6  6  6  (by decide) (by simp)]; linarith only [hv6, hv5]
    · rw [ht0 7  7  7  (by decide) (by simp)]; linarith only [hv7, hv5]
    · rw [ht0 8  8  8  (by decide) (by simp)]; linarith only [hv8, hv5]
    · rw [ht0 9  9  9  (by decide) (by simp)]; linarith only [hv9, hv5]
    · rw [ht0 10 10 10 (by decide) (by simp)]; linarith only [hv10, hv5]

/-- At `p = 11`, the mask supported exactly on `{3, 4}` (`σ = 4`) violates validity at `d = 4` on
`(10, 10, 10, 3)` with slack `11`, hence fails `IsValidBlockClass`. -/
theorem p11_d4_violation :
    ¬ IsValidBlockClass 11 m11Mask (4 : ZMod 11) ∧
    ∃ c : Fin 4 → ZMod 11,
      c 0 = (10 : ZMod 11) ∧ c 1 = (10 : ZMod 11) ∧
      c 2 = (10 : ZMod 11) ∧ c 3 = (3 : ZMod 11) ∧
      (∑ i : Fin 4, c i) = 0 ∧
      blockSlack 11 4
        (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)))
        m11Mask (4 : ZMod 11) c = 11 := by
  let c : Fin 4 → ZMod 11 := ![(10 : ZMod 11), 10, 10, 3]
  have hsum : (∑ i : Fin 4, c i) = 0 := by
    rw [Fin.sum_univ_four]
    decide
  have hslack :
      blockSlack 11 4
        (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) (Nat.le_succ 3)))
        m11Mask (4 : ZMod 11) c = 11 := by
    unfold blockSlack
    change (∑ i : Fin 3, tBlock 11 m11Mask 4 (c ⟨i.1, _⟩)) + tBlock 11 m11Mask 0 (c 3) = 11
    rw [Fin.sum_univ_three]
    change tBlock 11 m11Mask 4 10 + tBlock 11 m11Mask 4 10 + tBlock 11 m11Mask 4 10 +
      tBlock 11 m11Mask 0 3 = 11
    rw [tBlock_m11Mask_eq, tBlock_zero_eq 11 m11Mask m11Mask_zero, t0_m11Mask_eq]
    decide
  refine ⟨?_, c, rfl, rfl, rfl, rfl, hsum, hslack⟩
  intro hvalid
  have hle := hvalid.2 4 (by omega) c hsum
  rw [hslack] at hle
  omega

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
  exact ⟨m11Mask, (4 : ZMod 11), fun _ => rfl, rfl, m11Mask_zero, isSigma_m11Mask,
    not_sym_m11Mask, p11_d3_valid, p11_d3_facet, p11_d4_violation.1, p11_d4_violation.2⟩

end RosnesHelmlingSpcFacets
