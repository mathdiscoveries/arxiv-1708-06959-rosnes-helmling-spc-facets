/-
Copyright 2026 The Formal Conjectures Authors.
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.

Notice of modifications: Transcribed the nine mathematical definitions and the
canonical tight-span rank statement of `rosnes_helmling_facet_iff_symmetric` from
this project's own initial target specification file (authored in the Formal
Conjectures template style with `FormalConjecturesUtil` metadata attributes
removed; not copied from an external upstream repository) into namespace
`RosnesHelmlingSpcFacets.OriginalTarget`, and added machine-checked definitional
and logical equivalence bridges to `RosnesHelmlingSpcFacets.Defs` and
`RosnesHelmlingSpcFacets.rosnes_helmling_facet_iff_symmetric`.
-/
module

public import RosnesHelmlingSpcFacets.Assembly

/-!
# Equivalence Bridge to Original Target Statement (`RosnesHelmlingSpcFacets.TargetBridge`)

Transcribes the nine mathematical definitions of the original target file (which used only
`Mathlib` types and imported `FormalConjecturesUtil` solely for `@[category ...]` metadata
attributes) into `RosnesHelmlingSpcFacets.OriginalTarget`, and proves definitional and logical
equivalence with the standalone specification in `RosnesHelmlingSpcFacets.Defs` / `Challenge.lean`.
-/

@[expose] public section

namespace RosnesHelmlingSpcFacets.OriginalTarget

/-- Transcribed from original target: base entries `t^m_{0, j} = [j]_ℤ + m(j) * p`. -/
def t0 (p : ℕ) [NeZero p] (m : ZMod p → Bool) (j : ZMod p) : ℤ :=
  (j.val : ℤ) + if m j then (p : ℤ) else 0

/-- Transcribed from original target: shifted entries `t^m_{k, j} = t^m_{0, j + k} - t^m_{0, k}`. -/
def tBlock (p : ℕ) [NeZero p] (m : ZMod p → Bool) (k j : ZMod p) : ℤ :=
  t0 p m (j + k) - t0 p m k

/-- Transcribed from original target: maximizer predicate for `t^m_{0, j}`. -/
def IsSigma (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  ∀ j : ZMod p, t0 p m j ≤ t0 p m σ

/-- Transcribed from original target: codeword slack `∑_{i=0}^{d-2} t^m_{σ, c_i} + t^m_{0, c_{d-1}}`. -/
def blockSlack (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p)
    (c : Fin d → ZMod p) : ℤ :=
  (∑ i : Fin (d - 1), tBlock p m σ (c ⟨i.1, by omega⟩)) +
    tBlock p m 0 (c ⟨d - 1, by omega⟩)

/-- Transcribed from original target: validity of `T^m` across all code lengths `d ≥ 3`. -/
def IsValidBlockClass (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  m 0 = false ∧
  ∀ (d : ℕ) (hd : 3 ≤ d) (c : Fin d → ZMod p),
    (∑ i : Fin d, c i) = 0 → blockSlack p d (by omega) m σ c ≤ 0

/-- Transcribed from original target: symmetry of `T^m`. -/
def IsSymmetricBlockClass (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  ∀ x : ZMod p, ∃ y : ZMod p, t0 p m x + t0 p m y = t0 p m σ

/-- Transcribed from original target: constant-weight embedding difference `F_v(c) - F_v(0)`. -/
noncomputable def cwDiff (p d : ℕ) [NeZero p] (c : Fin d → ZMod p) : (Fin d × ZMod p) → ℝ :=
  fun ⟨i, a⟩ => (if c i = a then (1 : ℝ) else 0) - (if (0 : ZMod p) = a then (1 : ℝ) else 0)

/-- Transcribed from original target: tight codeword differences `F_v(c) - F_v(0)`. -/
def tightDiffSet (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p) :
    Set ((Fin d × ZMod p) → ℝ) :=
  { v | ∃ c : Fin d → ZMod p,
      (∑ i : Fin d, c i) = 0 ∧
      blockSlack p d hd m σ c = 0 ∧
      v = cwDiff p d c }

/-- Transcribed from this project's initial target file: canonical tight-span rank predicate at length `d`. -/
def IsFacetDefiningAt (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p) : Prop :=
  Module.finrank ℝ (Submodule.span ℝ (tightDiffSet p d hd m σ)) = d * (p - 1) - 1

theorem t0_eq (p : ℕ) [NeZero p] (m : ZMod p → Bool) (j : ZMod p) :
    OriginalTarget.t0 p m j = RosnesHelmlingSpcFacets.t0 p m j :=
  rfl

theorem tBlock_eq (p : ℕ) [NeZero p] (m : ZMod p → Bool) (k j : ZMod p) :
    OriginalTarget.tBlock p m k j = RosnesHelmlingSpcFacets.tBlock p m k j :=
  rfl

theorem isSigma_iff (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) :
    OriginalTarget.IsSigma p m σ ↔ RosnesHelmlingSpcFacets.IsSigma p m σ :=
  Iff.rfl

theorem blockSlack_eq (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p)
    (c : Fin d → ZMod p) :
    OriginalTarget.blockSlack p d hd m σ c = RosnesHelmlingSpcFacets.blockSlack p d hd m σ c :=
  rfl

theorem isValidBlockClass_iff (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) :
    OriginalTarget.IsValidBlockClass p m σ ↔ RosnesHelmlingSpcFacets.IsValidBlockClass p m σ :=
  Iff.rfl

theorem isSymmetricBlockClass_iff (p : ℕ) [NeZero p] (m : ZMod p → Bool) (σ : ZMod p) :
    OriginalTarget.IsSymmetricBlockClass p m σ ↔
      RosnesHelmlingSpcFacets.IsSymmetricBlockClass p m σ :=
  Iff.rfl

theorem cwDiff_eq (p d : ℕ) [NeZero p] (c : Fin d → ZMod p) :
    OriginalTarget.cwDiff p d c = RosnesHelmlingSpcFacets.cwDiff p d c :=
  rfl

theorem tightDiffSet_eq (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p) :
    OriginalTarget.tightDiffSet p d hd m σ = RosnesHelmlingSpcFacets.tightDiffSet p d hd m σ :=
  rfl

theorem isFacetDefiningAt_iff (p d : ℕ) [NeZero p] (hd : 1 ≤ d) (m : ZMod p → Bool) (σ : ZMod p) :
    OriginalTarget.IsFacetDefiningAt p d hd m σ ↔
      RosnesHelmlingSpcFacets.IsFacetDefiningAt p d hd m σ :=
  Iff.rfl

/-- Equivalence bridge between the standalone statement in `Challenge.lean` / `Defs.lean`
and the transcribed original target statement (definitional identity `Iff.rfl`). -/
theorem standalone_iff_original_target :
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (_ : 3 ≤ p)
      (d : ℕ) (hd : 3 ≤ d)
      (m : ZMod p → Bool) (σ : ZMod p),
      RosnesHelmlingSpcFacets.IsSigma p m σ →
      RosnesHelmlingSpcFacets.IsValidBlockClass p m σ →
      (RosnesHelmlingSpcFacets.IsFacetDefiningAt p d
          (Nat.le_trans (Nat.le_succ 1) (Nat.le_trans (Nat.le_succ 2) hd)) m σ ↔
        RosnesHelmlingSpcFacets.IsSymmetricBlockClass p m σ)) ↔
    (∀ (p : ℕ) [Fact (Nat.Prime p)] (_ : 3 ≤ p)
      (d : ℕ) (hd : 3 ≤ d)
      (m : ZMod p → Bool) (σ : ZMod p),
      OriginalTarget.IsSigma p m σ →
      OriginalTarget.IsValidBlockClass p m σ →
      (OriginalTarget.IsFacetDefiningAt p d (by omega) m σ ↔
        OriginalTarget.IsSymmetricBlockClass p m σ)) :=
  Iff.rfl

/-- Direct transfer of `RosnesHelmlingSpcFacets.rosnes_helmling_facet_iff_symmetric` to the
transcribed original target statement. -/
theorem original_target_proved
    (p : ℕ) [Fact (Nat.Prime p)] (hp : 3 ≤ p)
    (d : ℕ) (hd : 3 ≤ d)
    (m : ZMod p → Bool) (σ : ZMod p)
    (hσ : OriginalTarget.IsSigma p m σ)
    (hvalid : OriginalTarget.IsValidBlockClass p m σ) :
    OriginalTarget.IsFacetDefiningAt p d (by omega) m σ ↔
      OriginalTarget.IsSymmetricBlockClass p m σ :=
  RosnesHelmlingSpcFacets.rosnes_helmling_facet_iff_symmetric p hp d hd m σ hσ hvalid

end RosnesHelmlingSpcFacets.OriginalTarget
