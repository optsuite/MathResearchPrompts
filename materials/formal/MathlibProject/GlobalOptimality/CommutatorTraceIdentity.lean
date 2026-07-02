/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.StationarityExtremal

/-!
# Commutator trace identity

This file formalizes Target 1 from `FormalizationTargets.md` and
`CommutatorTraceTarget.md`: for an orthogonal projector `H` and a unit vector
`v`, the trace form of the pure-state commutator satisfies

`Tr(C† C) = 2 q (1 - q)`, where `C = [H, vv*]` and `q = <v, H v>`.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace
open ContinuousLinearMap

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- C1, idempotent part: a unit pure-state projector squares to itself. -/
lemma pureStateProjector_idempotent {v : E} (hv : ‖v‖ = 1) :
    (pureStateProjector v).comp (pureStateProjector v) = pureStateProjector v := by
  unfold pureStateProjector
  rw [InnerProductSpace.rankOne_comp_rankOne]
  simp [inner_self_eq_norm_sq_to_K, hv]

/-- C1, self-adjoint part: a pure-state projector is self-adjoint. -/
lemma pureStateProjector_adjoint [CompleteSpace E] (v : E) :
    ContinuousLinearMap.adjoint (pureStateProjector v) = pureStateProjector v := by
  simp [pureStateProjector]

/-- C2: the rank-one sandwich identity `ψ H ψ = <v, H v> ψ`. -/
lemma pureState_sandwich (H : E →L[ℂ] E) (v : E) :
    ((pureStateProjector v).comp H).comp (pureStateProjector v) =
      objective H v • pureStateProjector v := by
  ext x
  simp [pureStateProjector, objective, InnerProductSpace.rankOne_apply, smul_smul]
  ring_nf

variable [CompleteSpace E]

/-- The commutator `[H, vv*]` as a difference of two rank-one operators. -/
lemma pureStateCommutator_rankOne (H : E →L[ℂ] E) (v : E)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    pureStateCommutator H v =
      InnerProductSpace.rankOne ℂ (H v) v - InnerProductSpace.rankOne ℂ v (H v) := by
  unfold pureStateCommutator
  rw [show H.comp (pureStateProjector v) = InnerProductSpace.rankOne ℂ (H v) v by
    simp [pureStateProjector, InnerProductSpace.comp_rankOne]]
  rw [show (pureStateProjector v).comp H = InnerProductSpace.rankOne ℂ v (H v) by
    rw [show (pureStateProjector v).comp H =
        InnerProductSpace.rankOne ℂ v ((ContinuousLinearMap.adjoint H) v) by
      simpa [pureStateProjector] using
        (InnerProductSpace.rankOne_comp (𝕜 := ℂ) (x := v) (y := v) (f := H))]
    rw [LinearMap.IsSymmetric.clm_adjoint_eq hsymm]]

/-- The adjoint of the pure-state commutator in rank-one form. -/
lemma adjoint_pureStateCommutator_rankOne (H : E →L[ℂ] E) (v : E)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    ContinuousLinearMap.adjoint (pureStateCommutator H v) =
      InnerProductSpace.rankOne ℂ v (H v) - InnerProductSpace.rankOne ℂ (H v) v := by
  rw [pureStateCommutator_rankOne H v hsymm]
  simp [InnerProductSpace.adjoint_rankOne]

/-- The pure-state commutator of a symmetric operator is skew-adjoint. -/
lemma adjoint_pureStateCommutator_eq_neg (H : E →L[ℂ] E) (v : E)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    ContinuousLinearMap.adjoint (pureStateCommutator H v) =
      -pureStateCommutator H v := by
  rw [adjoint_pureStateCommutator_rankOne H v hsymm,
    pureStateCommutator_rankOne H v hsymm]
  abel

variable [FiniteDimensional ℂ E]

omit [CompleteSpace E] in
lemma trace_rankOne_cross (a v : E) :
    LinearMap.trace ℂ E
        ((((InnerProductSpace.rankOne ℂ v a).comp (InnerProductSpace.rankOne ℂ a v)) :
          E →L[ℂ] E) : E →ₗ[ℂ] E) =
      inner ℂ a a * inner ℂ v v := by
  rw [InnerProductSpace.rankOne_comp_rankOne]
  simp [InnerProductSpace.trace_rankOne]

omit [CompleteSpace E] in
lemma trace_rankOne_square_left (a v : E) :
    LinearMap.trace ℂ E
        ((((InnerProductSpace.rankOne ℂ v a).comp (InnerProductSpace.rankOne ℂ v a)) :
          E →L[ℂ] E) : E →ₗ[ℂ] E) =
      inner ℂ a v * inner ℂ a v := by
  rw [InnerProductSpace.rankOne_comp_rankOne]
  simp [InnerProductSpace.trace_rankOne]

omit [CompleteSpace E] in
lemma trace_rankOne_square_right (a v : E) :
    LinearMap.trace ℂ E
        ((((InnerProductSpace.rankOne ℂ a v).comp (InnerProductSpace.rankOne ℂ a v)) :
          E →L[ℂ] E) : E →ₗ[ℂ] E) =
      inner ℂ v a * inner ℂ v a := by
  rw [InnerProductSpace.rankOne_comp_rankOne]
  simp [InnerProductSpace.trace_rankOne]

omit [CompleteSpace E] in
lemma trace_rankOne_cross' (a v : E) :
    LinearMap.trace ℂ E
        ((((InnerProductSpace.rankOne ℂ a v).comp (InnerProductSpace.rankOne ℂ v a)) :
          E →L[ℂ] E) : E →ₗ[ℂ] E) =
      inner ℂ v v * inner ℂ a a := by
  rw [InnerProductSpace.rankOne_comp_rankOne]
  simp [InnerProductSpace.trace_rankOne]

/-- Trace-expansion form from the proof outline:
`Tr([H, vv*]^2) = -2 q(1-q)`. -/
theorem pureStateCommutator_trace_square
    {H : E →L[ℂ] E} {v : E} (hv : ‖v‖ = 1)
    (hidem : H.comp H = H) (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    LinearMap.trace ℂ E
        ((((pureStateCommutator H v).comp (pureStateCommutator H v)) :
          E →L[ℂ] E) : E →ₗ[ℂ] E) =
      -2 * objective H v * (1 - objective H v) := by
  let a := H v
  let q := inner ℂ v a
  have hC :
      pureStateCommutator H v =
        InnerProductSpace.rankOne ℂ a v - InnerProductSpace.rankOne ℂ v a := by
    simpa [a] using pureStateCommutator_rankOne H v hsymm
  have hvv : inner ℂ v v = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hv]
  have hav : inner ℂ a v = q := by
    simpa [a, q] using hsymm v v
  have hHa : H a = a := by
    dsimp [a]
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  have haa : inner ℂ a a = q := by
    calc
      inner ℂ a a = inner ℂ (H v) a := by rfl
      _ = inner ℂ v (H a) := hsymm v a
      _ = q := by simp [q, a, hHa]
  rw [hC]
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub]
  simp only [ContinuousLinearMap.coe_sub, map_sub]
  rw [trace_rankOne_square_right, trace_rankOne_cross', trace_rankOne_cross,
    trace_rankOne_square_left]
  change
    inner ℂ v a * inner ℂ v a - inner ℂ v v * inner ℂ a a -
        (inner ℂ a a * inner ℂ v v - inner ℂ a v * inner ℂ a v) =
      -2 * q * (1 - q)
  rw [hvv, hav, haa]
  ring

/-- Theorem C: `Tr(C† C) = 2 q (1 - q)` for `C = [H, vv*]`. -/
theorem pureStateCommutator_hilbertSchmidtTrace
    {H : E →L[ℂ] E} {v : E} (hv : ‖v‖ = 1)
    (hidem : H.comp H = H) (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    hilbertSchmidtTrace (pureStateCommutator H v) =
      2 * objective H v * (1 - objective H v) := by
  let a := H v
  let q := inner ℂ v a
  have hC :
      pureStateCommutator H v =
        InnerProductSpace.rankOne ℂ a v - InnerProductSpace.rankOne ℂ v a := by
    simpa [a] using pureStateCommutator_rankOne H v hsymm
  have hCadj :
      ContinuousLinearMap.adjoint (pureStateCommutator H v) =
        InnerProductSpace.rankOne ℂ v a - InnerProductSpace.rankOne ℂ a v := by
    simpa [a] using adjoint_pureStateCommutator_rankOne H v hsymm
  have hvv : inner ℂ v v = 1 := by
    simp [inner_self_eq_norm_sq_to_K, hv]
  have hav : inner ℂ a v = q := by
    simpa [a, q] using hsymm v v
  have hHa : H a = a := by
    dsimp [a]
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  have haa : inner ℂ a a = q := by
    calc
      inner ℂ a a = inner ℂ (H v) a := by rfl
      _ = inner ℂ v (H a) := hsymm v a
      _ = q := by simp [q, a, hHa]
  unfold hilbertSchmidtTrace
  rw [hCadj, hC]
  rw [ContinuousLinearMap.sub_comp, ContinuousLinearMap.comp_sub, ContinuousLinearMap.comp_sub]
  simp only [ContinuousLinearMap.coe_sub, map_sub]
  rw [trace_rankOne_cross, trace_rankOne_square_left, trace_rankOne_square_right,
    trace_rankOne_cross']
  change
    inner ℂ a a * inner ℂ v v - inner ℂ a v * inner ℂ a v -
        (inner ℂ v a * inner ℂ v a - inner ℂ v v * inner ℂ a a) =
      2 * q * (1 - q)
  rw [hvv, hav, haa]
  ring

/-- The Hilbert-Schmidt trace identity derived through the proof-outline route:
skew-adjointness plus the trace-square expansion. -/
theorem pureStateCommutator_hilbertSchmidtTrace_of_trace_square
    {H : E →L[ℂ] E} {v : E} (hv : ‖v‖ = 1)
    (hidem : H.comp H = H) (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    hilbertSchmidtTrace (pureStateCommutator H v) =
      2 * objective H v * (1 - objective H v) := by
  unfold hilbertSchmidtTrace
  rw [adjoint_pureStateCommutator_eq_neg H v hsymm]
  have hcomp :
      ((-pureStateCommutator H v).comp (pureStateCommutator H v) : E →L[ℂ] E) =
        -((pureStateCommutator H v).comp (pureStateCommutator H v)) := by
    ext x
    simp
  rw [hcomp]
  rw [show
      LinearMap.trace ℂ E
          (((-((pureStateCommutator H v).comp (pureStateCommutator H v))) :
            E →L[ℂ] E) : E →ₗ[ℂ] E) =
        -LinearMap.trace ℂ E
          ((((pureStateCommutator H v).comp (pureStateCommutator H v)) :
            E →L[ℂ] E) : E →ₗ[ℂ] E) by
    simp]
  rw [pureStateCommutator_trace_square hv hidem hsymm]
  ring

/-- Vanishing of the commutator trace expression is equivalent to the
expectation value being extremal.  This packages the identity
`Tr(C†C)=2q(1-q)` as a directly usable optimality criterion. -/
theorem pureStateCommutator_hilbertSchmidtTrace_eq_zero_iff
    {H : E →L[ℂ] E} {v : E} (hv : ‖v‖ = 1)
    (hidem : H.comp H = H) (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    hilbertSchmidtTrace (pureStateCommutator H v) = 0 ↔
      objective H v = 0 ∨ objective H v = 1 := by
  rw [pureStateCommutator_hilbertSchmidtTrace hv hidem hsymm]
  constructor
  · intro h
    rcases mul_eq_zero.mp h with hleft | hgap
    · rcases mul_eq_zero.mp hleft with htwo | hq
      · norm_num at htwo
      · exact Or.inl hq
    · right
      exact (sub_eq_zero.mp hgap).symm
  · rintro (hq | hq) <;> simp [hq]

end MathlibProject.GlobalOptimality
