/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.CommutatorTraceIdentity

/-!
# Frobenius norm bridge

This file upgrades the trace-form commutator identity to the explicit
finite-dimensional Frobenius/Hilbert--Schmidt squared norm

`∑ i, ‖C eᵢ‖²`

for an orthonormal basis `e`.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace

namespace MathlibProject.GlobalOptimality

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E] [Fintype ι]

/-- The explicit finite-dimensional Frobenius/Hilbert--Schmidt squared norm of
an operator in an orthonormal basis. -/
def frobeniusNormSqInBasis (b : OrthonormalBasis ι ℂ E) (C : E →L[ℂ] E) : ℝ :=
  ∑ i, ‖C (b i)‖ ^ 2

/-- The trace form `Tr(C†C)` has real part equal to the explicit Frobenius
squared norm in any orthonormal basis. -/
theorem hilbertSchmidtTrace_re_eq_frobeniusNormSqInBasis
    (b : OrthonormalBasis ι ℂ E) (C : E →L[ℂ] E) :
    (hilbertSchmidtTrace C).re = frobeniusNormSqInBasis b C := by
  unfold hilbertSchmidtTrace frobeniusNormSqInBasis
  rw [LinearMap.trace_eq_sum_inner
    (((ContinuousLinearMap.adjoint C).comp C : E →L[ℂ] E) : E →ₗ[ℂ] E) b]
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl ?_
  intro i _
  change (⟪b i, (ContinuousLinearMap.adjoint C) (C (b i))⟫_ℂ).re =
    ‖C (b i)‖ ^ 2
  rw [ContinuousLinearMap.adjoint_inner_right]
  rw [inner_self_eq_norm_sq_to_K]
  simp [pow_two, Complex.mul_re]

/-- The pure-state commutator norm identity in explicit Frobenius squared
form, in an arbitrary orthonormal basis. -/
theorem pureStateCommutator_frobeniusNormSqInBasis_eq_two_mul_q_gap
    (b : OrthonormalBasis ι ℂ E)
    {H : E →L[ℂ] E} {v : E} {q : ℝ}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hq : objective H v = (q : ℂ)) :
    frobeniusNormSqInBasis b (pureStateCommutator H v) =
      2 * q * (1 - q) := by
  rw [← hilbertSchmidtTrace_re_eq_frobeniusNormSqInBasis b]
  have htrace := pureStateCommutator_hilbertSchmidtTrace
    (E := E) (H := H) (v := v) hv hidem hsymm
  have hre := congrArg Complex.re htrace
  simpa [hq] using hre

/-- The same identity stated without introducing a separate real scalar `q`. -/
theorem pureStateCommutator_frobeniusNormSqInBasis_eq_objective
    (b : OrthonormalBasis ι ℂ E)
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    frobeniusNormSqInBasis b (pureStateCommutator H v) =
      (2 * objective H v * (1 - objective H v)).re := by
  rw [← hilbertSchmidtTrace_re_eq_frobeniusNormSqInBasis b]
  rw [pureStateCommutator_hilbertSchmidtTrace hv hidem hsymm]

end MathlibProject.GlobalOptimality
