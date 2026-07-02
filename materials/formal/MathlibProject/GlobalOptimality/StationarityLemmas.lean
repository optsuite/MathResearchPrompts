/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.PureStateSetup

/-!
# Lemmas for the algebraic global-optimality argument

The lemmas here correspond to the Lean-friendly substatements in
`formal_verification_statements.md`.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- Lemma 1: a unitary, modeled as a linear isometry equivalence, preserves unit vectors. -/
lemma unitary_preserves_unit (U : E ≃ₗᵢ[ℂ] E) {v0 : E} (hv0 : ‖v0‖ = 1) :
    ‖U v0‖ = 1 := by
  simpa [U.norm_map v0] using hv0

/-- Lemma 2: conjugating a rank-one projector by a unitary sends it to the
rank-one projector onto the transported vector. -/
lemma conjugated_rankOne_projector (U : E ≃ₗᵢ[ℂ] E) (v0 : E) :
    conjugatedPureStateProjector U v0 =
      pureStateProjector (U v0) := by
  ext x
  simp [conjugatedPureStateProjector, pureStateProjector, InnerProductSpace.rankOne_apply,
    LinearIsometryEquiv.inner_map_eq_flip]

omit [InnerProductSpace ℂ E] in
/-- A unit vector is nonzero. -/
lemma unit_ne_zero {v : E} (hv : ‖v‖ = 1) : v ≠ 0 := by
  intro h0
  have : ‖v‖ = 0 := by simp [h0]
  linarith

/-- A rank-one projector fixes its unit generating vector. -/
lemma pureStateProjector_apply_self {v : E} (hv : ‖v‖ = 1) :
    pureStateProjector v v = v := by
  simp [pureStateProjector, InnerProductSpace.rankOne_apply,
    inner_self_eq_norm_sq_to_K, hv]

/-- Lemma 3: commutation with a rank-one projector makes `v` an eigenvector. -/
lemma comm_rankOne_self_eigenvector {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hcomm : CommutesWithPureState H v) :
    H v = objective H v • v := by
  calc
    H v = H ((pureStateProjector v) v) := by rw [pureStateProjector_apply_self hv]
    _ = (H.comp (pureStateProjector v)) v := rfl
    _ = ((pureStateProjector v).comp H) v := by rw [hcomm]
    _ = objective H v • v := by
      simp [objective, pureStateProjector, InnerProductSpace.rankOne_apply]

/-- Lemma 4: an eigenvalue of an idempotent operator is zero or one. -/
lemma idempotent_eigenvalue_zero_or_one {H : E →L[ℂ] E} {v : E} {lam : ℂ}
    (hidem : H.comp H = H) (hv_ne : v ≠ 0) (heig : H v = lam • v) :
    lam = 0 ∨ lam = 1 := by
  have hHH : H (H v) = H v := by
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  rw [heig] at hHH
  rw [map_smul, heig] at hHH
  have hscalar_smul : (lam * lam - lam) • v = 0 := by
    simpa [sub_smul, smul_smul] using sub_eq_zero.mpr hHH
  have hscalar : lam * lam - lam = 0 := by
    rcases (smul_eq_zero.mp hscalar_smul) with h | h
    · exact h
    · exact False.elim (hv_ne h)
  have hmul : lam * (lam - 1) = 0 := by
    simpa [mul_sub, mul_one] using hscalar
  rcases mul_eq_zero.mp hmul with h0 | h1
  · exact Or.inl h0
  · exact Or.inr (sub_eq_zero.mp h1)

/-- Lemma 5: the trace objective agrees with the expectation value. -/
lemma traceObjective_eq_objective [FiniteDimensional ℂ E] (H : E →L[ℂ] E) (v : E) :
    traceObjective H v = objective H v := by
  rw [traceObjective, objective]
  rw [show H.comp (pureStateProjector v) = InnerProductSpace.rankOne ℂ (H v) v by
    simp [pureStateProjector, InnerProductSpace.comp_rankOne]]
  exact InnerProductSpace.trace_rankOne (H v) v

/-- The paper-style unitary trace objective agrees with the trace objective
of the transported state vector `U v₀`. -/
lemma unitaryTraceObjective_eq_traceObjective [FiniteDimensional ℂ E]
    (H : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (v0 : E) :
    unitaryTraceObjective H U v0 = traceObjective H (U v0) := by
  unfold unitaryTraceObjective traceObjective
  rw [conjugated_rankOne_projector U v0]

/-- Lemma 6: the expectation value of a unit eigenvector is its eigenvalue. -/
lemma objective_of_eigenvector {H : E →L[ℂ] E} {v : E} {lam : ℂ}
    (hv : ‖v‖ = 1) (heig : H v = lam • v) :
    objective H v = lam := by
  rw [objective, heig, inner_smul_right, inner_self_eq_norm_sq_to_K, hv]
  norm_num

end MathlibProject.GlobalOptimality
