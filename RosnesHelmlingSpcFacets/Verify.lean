/-
Copyright (c) 2026 Tyler B. Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler B. Hughes
-/
module

public import RosnesHelmlingSpcFacets

/-!
# Axiom Verification (`RosnesHelmlingSpcFacets.Verify`)

Audits the 37 explicitly listed public theorems and lemmas in the import closure of
`RosnesHelmlingSpcFacets` (including all six compared theorems in `Challenge.lean` /
`comparator.json`, together with the equivalence bridge
in `RosnesHelmlingSpcFacets.TargetBridge`) via `#print axioms` (compiler-generated
auxiliary theorems such as `*.eq_1`, if any, are not separately queried).
-/

#print axioms RosnesHelmlingSpcFacets.t0_zero
#print axioms RosnesHelmlingSpcFacets.t0_nonneg
#print axioms RosnesHelmlingSpcFacets.t0_pos_of_ne_zero
#print axioms RosnesHelmlingSpcFacets.tBlock_zero_eq
#print axioms RosnesHelmlingSpcFacets.tBlock_self_zero
#print axioms RosnesHelmlingSpcFacets.t0_add_t0_sub_le_of_valid
#print axioms RosnesHelmlingSpcFacets.exists_strict_sym_gap_of_not_sym
#print axioms RosnesHelmlingSpcFacets.fin_sum_prefix_last
#print axioms RosnesHelmlingSpcFacets.exists_missing_last_coord_of_not_sym
#print axioms RosnesHelmlingSpcFacets.additive_unique_of_m_false
#print axioms RosnesHelmlingSpcFacets.valid_of_reflection_subadditive
#print axioms RosnesHelmlingSpcFacets.subadditive_iff_peak_triples
#print axioms RosnesHelmlingSpcFacets.facet_imp_symmetric
#print axioms RosnesHelmlingSpcFacets.symmetric_facet_of_additive_unique
#print axioms RosnesHelmlingSpcFacets.cyclic_weights
#print axioms RosnesHelmlingSpcFacets.cycle_rigidity
#print axioms RosnesHelmlingSpcFacets.isFacetDefiningAt_of_normal_unique
#print axioms RosnesHelmlingSpcFacets.rosnes_helmling_facet_iff_symmetric
#print axioms RosnesHelmlingSpcFacets.p11_d3_valid
#print axioms RosnesHelmlingSpcFacets.p11_d3_facet
#print axioms RosnesHelmlingSpcFacets.p11_d4_violation
#print axioms RosnesHelmlingSpcFacets.p11_length3_facet_not_symmetric
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.t0_eq
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.tBlock_eq
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.isSigma_iff
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.blockSlack_eq
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.isValidBlockClass_iff
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.isSymmetricBlockClass_iff
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.cwDiff_eq
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.tightDiffSet_eq
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.isFacetDefiningAt_iff
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.standalone_iff_original_target
#print axioms RosnesHelmlingSpcFacets.OriginalTarget.original_target_proved
#print axioms RosnesHelmlingSpcFacets.isValidBlockClass_iff_not_mem_closure
#print axioms RosnesHelmlingSpcFacets.reduced_lower_subset_counts
#print axioms RosnesHelmlingSpcFacets.valid_and_symmetric_counts_le_19
#print axioms RosnesHelmlingSpcFacets.caseB_iff_alternating_mask
