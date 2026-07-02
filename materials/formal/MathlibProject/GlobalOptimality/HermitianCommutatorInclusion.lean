/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.FiveFactorRetraction

/-!
# Hermitian commutator inclusion

This file formalizes the easy inclusion from Target 5 in
`FormalizationTargets.md`: the commutator of two Hermitian
self-adjoint operators is skew-adjoint and traceless.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace
open ContinuousLinearMap

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Operator commutator `[A, B] = AB - BA`. -/
def operatorCommutator (A B : E →L[ℂ] E) : E →L[ℂ] E :=
  A.comp B - B.comp A

variable [CompleteSpace E]

/-- If `A` and `B` are Hermitian/symmetric, then `[A,B]` is skew-adjoint. -/
theorem adjoint_operatorCommutator_of_symmetric
    {A B : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hB : (B : E →ₗ[ℂ] E).IsSymmetric) :
    ContinuousLinearMap.adjoint (operatorCommutator A B) = -operatorCommutator A B := by
  unfold operatorCommutator
  simp [ContinuousLinearMap.adjoint_comp, LinearMap.IsSymmetric.clm_adjoint_eq hA,
    LinearMap.IsSymmetric.clm_adjoint_eq hB, sub_eq_add_neg]

variable [FiniteDimensional ℂ E]

omit [CompleteSpace E] in
/-- The trace of every commutator is zero. -/
theorem trace_operatorCommutator_zero (A B : E →L[ℂ] E) :
    LinearMap.trace ℂ E (((operatorCommutator A B) : E →L[ℂ] E) : E →ₗ[ℂ] E) = 0 := by
  unfold operatorCommutator
  simp only [ContinuousLinearMap.coe_sub, map_sub]
  rw [show
      LinearMap.trace ℂ E (((A.comp B) : E →L[ℂ] E) : E →ₗ[ℂ] E) =
        LinearMap.trace ℂ E (((B.comp A) : E →L[ℂ] E) : E →ₗ[ℂ] E) by
    simpa [ContinuousLinearMap.coe_comp] using
      (LinearMap.trace_comp_comm' (B : E →ₗ[ℂ] E) (A : E →ₗ[ℂ] E))]
  simp

/-- Easy inclusion toward the paper's `su(n)` commutator characterization. -/
theorem symmetric_commutator_skew_adjoint_and_traceless
    {A B : E →L[ℂ] E}
    (hA : (A : E →ₗ[ℂ] E).IsSymmetric)
    (hB : (B : E →ₗ[ℂ] E).IsSymmetric) :
    ContinuousLinearMap.adjoint (operatorCommutator A B) = -operatorCommutator A B ∧
      LinearMap.trace ℂ E (((operatorCommutator A B) : E →L[ℂ] E) : E →ₗ[ℂ] E) = 0 :=
  ⟨adjoint_operatorCommutator_of_symmetric hA hB, trace_operatorCommutator_zero A B⟩

end MathlibProject.GlobalOptimality
