/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import Mathlib

/-!
# Rank-one projectors for the global-optimality algebraic step

This file sets up the Lean objects used to formalize the finite-dimensional
stationarity-to-extremal-value argument from `formal_verification_statements.md`.
-/

noncomputable section

open scoped InnerProductSpace
open InnerProductSpace

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The rank-one pure-state projector `vv*`. -/
def pureStateProjector (v : E) : E →L[ℂ] E :=
  InnerProductSpace.rankOne ℂ v v

/-- The expectation-value version of the objective `Tr(H vv*)`. -/
def objective (H : E →L[ℂ] E) (v : E) : ℂ :=
  inner ℂ v (H v)

/-- The trace version of the objective, available in finite dimension. -/
def traceObjective [FiniteDimensional ℂ E] (H : E →L[ℂ] E) (v : E) : ℂ :=
  LinearMap.trace ℂ E ((H.comp (pureStateProjector v) : E →L[ℂ] E) : E →ₗ[ℂ] E)

/-- The commutator equation `[H, vv*] = 0`, written as equality of compositions. -/
def CommutesWithPureState (H : E →L[ℂ] E) (v : E) : Prop :=
  H.comp (pureStateProjector v) = (pureStateProjector v).comp H

/-- The pure-state commutator `[H, vv*]`. -/
def pureStateCommutator (H : E →L[ℂ] E) (v : E) : E →L[ℂ] E :=
  H.comp (pureStateProjector v) - (pureStateProjector v).comp H

/-- The transported pure-state projector `U ψ₀ U⁻¹`, with `U` modeled as a
linear isometry equivalence. -/
def conjugatedPureStateProjector (U : E ≃ₗᵢ[ℂ] E) (v0 : E) : E →L[ℂ] E :=
  ((U : E →L[ℂ] E).comp (pureStateProjector v0)).comp
    (U.symm : E →L[ℂ] E)

/-- The paper-style unitary objective `f(U)=Tr(H U ψ₀ U⁻¹)`. -/
def unitaryTraceObjective [FiniteDimensional ℂ E]
    (H : E →L[ℂ] E) (U : E ≃ₗᵢ[ℂ] E) (v0 : E) : ℂ :=
  LinearMap.trace ℂ E
    ((H.comp (conjugatedPureStateProjector U v0) : E →L[ℂ] E) : E →ₗ[ℂ] E)

/-- The trace form `Tr(C† C)`, i.e. the squared Hilbert--Schmidt norm expression. -/
def hilbertSchmidtTrace [CompleteSpace E] [FiniteDimensional ℂ E] (C : E →L[ℂ] E) : ℂ :=
  LinearMap.trace ℂ E (((ContinuousLinearMap.adjoint C).comp C : E →L[ℂ] E) : E →ₗ[ℂ] E)

end MathlibProject.GlobalOptimality
