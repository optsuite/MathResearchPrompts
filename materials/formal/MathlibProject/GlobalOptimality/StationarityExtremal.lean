/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.StationarityLemmas

/-!
# Formalized stationarity-to-extremal-value theorem

This file formalizes the finite-dimensional algebraic step isolated in
`formal_verification_statements.md`: if an idempotent projector `H` commutes
with the pure-state projector `vv*`, then the objective is either `0` or `1`.
-/

noncomputable section

open scoped InnerProductSpace

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The explicit commutator equation `[H, vv*] = 0` is equivalent to the
commutation predicate used by the algebraic stationarity theorem. -/
theorem commutesWithPureState_iff_pureStateCommutator_eq_zero
    {H : E →L[ℂ] E} {v : E} :
    CommutesWithPureState H v ↔ pureStateCommutator H v = 0 := by
  unfold CommutesWithPureState pureStateCommutator
  constructor
  · intro h
    simp [h]
  · intro h
    exact sub_eq_zero.mp h

/-- Theorem A, expectation-value form:
stationarity `[H, vv*] = 0` forces the objective value to be `0` or `1`. -/
theorem stationarity_expectation_extremal {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hcomm : CommutesWithPureState H v) :
    objective H v = 0 ∨ objective H v = 1 := by
  exact idempotent_eigenvalue_zero_or_one hidem (unit_ne_zero hv)
    (comm_rankOne_self_eigenvector hv hcomm)

/-- The same stationarity-to-extremal theorem stated directly with the
commutator operator `[H, vv*] = 0`. -/
theorem stationarity_commutator_zero_expectation_extremal {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hcomm : pureStateCommutator H v = 0) :
    objective H v = 0 ∨ objective H v = 1 :=
  stationarity_expectation_extremal hv hidem
    ((commutesWithPureState_iff_pureStateCommutator_eq_zero).mpr hcomm)

/-- Theorem A, trace form:
in finite dimension, the trace objective `Tr(H vv*)` is either `0` or `1`. -/
theorem stationarity_trace_extremal [FiniteDimensional ℂ E] {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hcomm : CommutesWithPureState H v) :
    traceObjective H v = 0 ∨ traceObjective H v = 1 := by
  rw [traceObjective_eq_objective]
  exact stationarity_expectation_extremal hv hidem hcomm

/-- Trace-objective form stated directly from `[H, vv*] = 0`. -/
theorem stationarity_commutator_zero_trace_extremal [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hcomm : pureStateCommutator H v = 0) :
    traceObjective H v = 0 ∨ traceObjective H v = 1 := by
  rw [traceObjective_eq_objective]
  exact stationarity_commutator_zero_expectation_extremal hv hidem hcomm

/-- Paper-style unitary form of Theorem A.  Let
`ψ_U = U ψ₀ U⁻¹` and `f(U)=Tr(H ψ_U)`.  If `[H, ψ_U]=0`, then
`f(U)` is extremal. -/
theorem unitary_stationarity_trace_extremal [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} (U : E ≃ₗᵢ[ℂ] E) {v0 : E}
    (hv0 : ‖v0‖ = 1) (hidem : H.comp H = H)
    (hcomm :
      H.comp (conjugatedPureStateProjector U v0) =
        (conjugatedPureStateProjector U v0).comp H) :
    unitaryTraceObjective H U v0 = 0 ∨ unitaryTraceObjective H U v0 = 1 := by
  rw [unitaryTraceObjective_eq_traceObjective]
  refine stationarity_trace_extremal (unitary_preserves_unit U hv0) hidem ?_
  unfold CommutesWithPureState
  rw [← conjugated_rankOne_projector U v0]
  exact hcomm

/-- Equivalent paper-style unitary form using the explicit commutator
operator after identifying `ψ_U` with `(Uv₀)(Uv₀)*`. -/
theorem unitary_stationarity_commutator_zero_trace_extremal [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} (U : E ≃ₗᵢ[ℂ] E) {v0 : E}
    (hv0 : ‖v0‖ = 1) (hidem : H.comp H = H)
    (hcomm : pureStateCommutator H (U v0) = 0) :
    unitaryTraceObjective H U v0 = 0 ∨ unitaryTraceObjective H U v0 = 1 := by
  rw [unitaryTraceObjective_eq_traceObjective]
  exact stationarity_commutator_zero_trace_extremal
    (unitary_preserves_unit U hv0) hidem hcomm

/-- For a symmetric idempotent projector, the complex expectation value
`<v, H v>` is the real squared norm `‖H v‖²`. -/
lemma objective_eq_norm_sq_of_symmetric_idempotent
    {H : E →L[ℂ] E} {v : E}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    objective H v = (‖H v‖ ^ 2 : ℂ) := by
  have hHHv : H (H v) = H v := by
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  have hsymm' : inner ℂ (H v) (H v) = inner ℂ v (H (H v)) :=
    hsymm v (H v)
  calc
    objective H v = inner ℂ v (H v) := rfl
    _ = inner ℂ v (H (H v)) := by rw [hHHv]
    _ = inner ℂ (H v) (H v) := hsymm'.symm
    _ = (‖H v‖ ^ 2 : ℂ) := by simp [inner_self_eq_norm_sq_to_K]

/-- The objective of a symmetric idempotent projector is always nonnegative
on pure states. -/
lemma objective_re_nonneg_of_symmetric_idempotent
    {H : E →L[ℂ] E} {v : E}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    0 ≤ (objective H v).re := by
  have hobj := objective_eq_norm_sq_of_symmetric_idempotent (v := v) hidem hsymm
  have hobj_re : (objective H v).re = ‖H v‖ ^ 2 := by
    have hobj_re' : (objective H v).re = ((‖H v‖ : ℂ) ^ 2).re :=
      congrArg Complex.re hobj
    have hpow_re : ((‖H v‖ : ℂ) ^ 2).re = ‖H v‖ ^ 2 := by
      simp [pow_two, Complex.mul_re]
    exact hobj_re'.trans hpow_re
  rw [hobj_re]
  exact sq_nonneg _

/-- The objective of a symmetric idempotent projector on a unit pure state is
at most one. -/
lemma objective_re_le_one_of_symmetric_idempotent
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    (objective H v).re ≤ 1 := by
  let a := H v
  let w := v - a
  have hHa : H a = a := by
    dsimp [a]
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  have haw : inner ℂ a w = 0 := by
    have hs : inner ℂ (H v) v = inner ℂ v (H v) := by
      simpa using hsymm v v
    have hHHv : H (H v) = H v := by
      simpa [a] using hHa
    have hsymm' : inner ℂ (H v) (H v) = inner ℂ v (H (H v)) :=
      hsymm v (H v)
    dsimp [w, a]
    calc
      inner ℂ (H v) (v - H v) =
          inner ℂ (H v) v - inner ℂ (H v) (H v) := by
        rw [inner_sub_right]
      _ = inner ℂ v (H v) - inner ℂ (H v) (H v) := by rw [hs]
      _ = inner ℂ v (H v) - inner ℂ v (H (H v)) := by rw [hsymm']
      _ = 0 := by rw [hHHv]; simp
  have hv_decomp : v = a + w := by simp [w, a]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a w haw
  have hnorm : ‖a‖ * ‖a‖ ≤ 1 := by
    have hpy' : ‖v‖ * ‖v‖ = ‖a‖ * ‖a‖ + ‖w‖ * ‖w‖ := by
      simpa [hv_decomp] using hpy
    have hw_nonneg : 0 ≤ ‖w‖ * ‖w‖ := mul_self_nonneg _
    nlinarith [hpy']
  have hobj := objective_eq_norm_sq_of_symmetric_idempotent (v := v) hidem hsymm
  have hobj_re : (objective H v).re = ‖a‖ ^ 2 := by
    have hobj_re' : (objective H v).re = ((‖H v‖ : ℂ) ^ 2).re :=
      congrArg Complex.re hobj
    have hpow_re : ((‖H v‖ : ℂ) ^ 2).re = ‖H v‖ ^ 2 := by
      simp [pow_two, Complex.mul_re]
    simpa [a] using hobj_re'.trans hpow_re
  rw [hobj_re]
  nlinarith

/-- Pure-state objective range for a symmetric idempotent projector:
`0 ≤ Re <v,Hv> ≤ 1`.  This is the formal global-min/global-max range used in
the paper's global-optimality statement. -/
theorem objective_re_mem_Icc_zero_one_of_symmetric_idempotent
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    (0 : ℝ) ≤ (objective H v).re ∧ (objective H v).re ≤ 1 :=
  ⟨objective_re_nonneg_of_symmetric_idempotent hidem hsymm,
    objective_re_le_one_of_symmetric_idempotent hv hidem hsymm⟩

/-- Among unit pure states, objective value `0` realizes the global lower
bound. -/
theorem objective_eq_zero_is_global_min
    {H : E →L[ℂ] E} {v : E}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hzero : objective H v = 0) :
    ∀ ⦃w : E⦄, ‖w‖ = 1 → (objective H v).re ≤ (objective H w).re := by
  intro w hw
  rw [hzero]
  exact objective_re_nonneg_of_symmetric_idempotent hidem hsymm

/-- Among unit pure states, objective value `1` realizes the global upper
bound. -/
theorem objective_eq_one_is_global_max
    {H : E →L[ℂ] E} {v : E}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hone : objective H v = 1) :
    ∀ ⦃w : E⦄, ‖w‖ = 1 → (objective H w).re ≤ (objective H v).re := by
  intro w hw
  rw [hone]
  exact objective_re_le_one_of_symmetric_idempotent hw hidem hsymm

/-- Stationarity realizes a global pure-state extremum: a stationary pure state
is either a global minimizer with value `0` or a global maximizer with value
`1` for the pure-state objective. -/
theorem stationarity_global_min_or_max
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hcomm : CommutesWithPureState H v) :
    (objective H v = 0 ∧
      ∀ ⦃w : E⦄, ‖w‖ = 1 → (objective H v).re ≤ (objective H w).re) ∨
    (objective H v = 1 ∧
      ∀ ⦃w : E⦄, ‖w‖ = 1 → (objective H w).re ≤ (objective H v).re) := by
  rcases stationarity_expectation_extremal hv hidem hcomm with hzero | hone
  · exact Or.inl ⟨hzero, objective_eq_zero_is_global_min hidem hsymm hzero⟩
  · exact Or.inr ⟨hone, objective_eq_one_is_global_max hidem hsymm hone⟩

/-- Paper-style unitary version: stationarity of the transported pure state
realizes either the global pure-state minimum or maximum of the objective. -/
theorem unitary_stationarity_global_min_or_max
    [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} (U : E ≃ₗᵢ[ℂ] E) {v0 : E}
    (hv0 : ‖v0‖ = 1) (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hcomm :
      H.comp (conjugatedPureStateProjector U v0) =
        (conjugatedPureStateProjector U v0).comp H) :
    (unitaryTraceObjective H U v0 = 0 ∧
      ∀ ⦃w : E⦄, ‖w‖ = 1 →
        (unitaryTraceObjective H U v0).re ≤ (objective H w).re) ∨
    (unitaryTraceObjective H U v0 = 1 ∧
      ∀ ⦃w : E⦄, ‖w‖ = 1 →
        (objective H w).re ≤ (unitaryTraceObjective H U v0).re) := by
  rw [unitaryTraceObjective_eq_traceObjective, traceObjective_eq_objective]
  refine stationarity_global_min_or_max (unitary_preserves_unit U hv0) hidem hsymm ?_
  unfold CommutesWithPureState
  rw [← conjugated_rankOne_projector U v0]
  exact hcomm

/-- If `Hv = 0` and `H` is self-adjoint/symmetric, then `H` commutes with `vv*`. -/
lemma eig_zero_commutes_rankOne {H : E →L[ℂ] E} {v : E}
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) (hHv : H v = 0) :
    CommutesWithPureState H v := by
  ext x
  have hinner : inner ℂ v (H x) = 0 := by
    calc
      inner ℂ v (H x) = inner ℂ (H v) x := (hsymm v x).symm
      _ = 0 := by simp [hHv]
  simp [pureStateProjector, InnerProductSpace.rankOne_apply, hHv, hinner]

/-- If `Hv = v` and `H` is self-adjoint/symmetric, then `H` commutes with `vv*`. -/
lemma eig_one_commutes_rankOne {H : E →L[ℂ] E} {v : E}
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) (hHv : H v = v) :
    CommutesWithPureState H v := by
  ext x
  have hinner : inner ℂ v (H x) = inner ℂ v x := by
    calc
      inner ℂ v (H x) = inner ℂ (H v) x := (hsymm v x).symm
      _ = inner ℂ v x := by rw [hHv]
  simp [pureStateProjector, InnerProductSpace.rankOne_apply, hHv, hinner]

/-- Theorem B:
for a symmetric idempotent `H`, commutation with `vv*` is equivalent to
`v` lying in the zero eigenspace or the one eigenspace of `H`. -/
theorem commutes_rankOne_iff_eigen_zero_or_one {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    CommutesWithPureState H v ↔ H v = 0 ∨ H v = v := by
  constructor
  · intro hcomm
    have heig := comm_rankOne_self_eigenvector hv hcomm
    have hlam := idempotent_eigenvalue_zero_or_one hidem (unit_ne_zero hv) heig
    rcases hlam with h0 | h1
    · left
      simpa [h0] using heig
    · right
      simpa [h1] using heig
  · intro h
    rcases h with h0 | h1
    · exact eig_zero_commutes_rankOne hsymm h0
    · exact eig_one_commutes_rankOne hsymm h1

/-- For a symmetric idempotent projector, objective value `0` is equivalent to
the generating vector lying in the zero eigenspace. -/
theorem objective_eq_zero_iff_Hv_eq_zero
    {H : E →L[ℂ] E} {v : E}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    objective H v = 0 ↔ H v = 0 := by
  constructor
  · intro hzero
    have hobj := objective_eq_norm_sq_of_symmetric_idempotent (v := v) hidem hsymm
    have hcomplex : (‖H v‖ ^ 2 : ℂ) = 0 :=
      hobj.symm.trans hzero
    have hsquare : ‖H v‖ ^ 2 = 0 := by
      simpa [pow_two, Complex.mul_re] using congrArg Complex.re hcomplex
    exact norm_eq_zero.mp (sq_eq_zero_iff.mp hsquare)
  · intro hHv
    simp [objective, hHv]

/-- For a symmetric idempotent projector and a unit vector, objective value `1`
is equivalent to the generating vector lying in the one eigenspace. -/
theorem objective_eq_one_iff_Hv_eq_self
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    objective H v = 1 ↔ H v = v := by
  constructor
  · intro hone
    let a := H v
    let w := v - a
    have hHa : H a = a := by
      dsimp [a]
      calc
        H (H v) = (H.comp H) v := rfl
        _ = H v := by rw [hidem]
    have haw : inner ℂ a w = 0 := by
      have hs : inner ℂ (H v) v = inner ℂ v (H v) := by
        simpa using hsymm v v
      have hHHv : H (H v) = H v := by
        simpa [a] using hHa
      have hsymm' : inner ℂ (H v) (H v) = inner ℂ v (H (H v)) :=
        hsymm v (H v)
      dsimp [w, a]
      calc
        inner ℂ (H v) (v - H v) =
            inner ℂ (H v) v - inner ℂ (H v) (H v) := by
          rw [inner_sub_right]
        _ = inner ℂ v (H v) - inner ℂ (H v) (H v) := by rw [hs]
        _ = inner ℂ v (H v) - inner ℂ v (H (H v)) := by rw [hsymm']
        _ = 0 := by rw [hHHv]; simp
    have hv_decomp : v = a + w := by simp [w, a]
    have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a w haw
    have ha_sq : ‖a‖ ^ 2 = 1 := by
      have hobj := objective_eq_norm_sq_of_symmetric_idempotent (v := v) hidem hsymm
      have hcomplex : (‖H v‖ ^ 2 : ℂ) = 1 :=
        hobj.symm.trans hone
      have hre : ‖H v‖ ^ 2 = 1 := by
        simpa [pow_two, Complex.mul_re] using congrArg Complex.re hcomplex
      simpa [a] using hre
    have hpy' : ‖v‖ * ‖v‖ = ‖a‖ * ‖a‖ + ‖w‖ * ‖w‖ := by
      simpa [hv_decomp] using hpy
    have hw_sq : ‖w‖ ^ 2 = 0 := by
      nlinarith [hpy', ha_sq, hv]
    have hw : w = 0 := norm_eq_zero.mp (sq_eq_zero_iff.mp hw_sq)
    have hv_eq_a : v = a := by
      dsimp [w] at hw
      exact sub_eq_zero.mp hw
    simpa [a] using hv_eq_a.symm
  · intro hHv
    rw [objective_eq_norm_sq_of_symmetric_idempotent hidem hsymm, hHv, hv]
    norm_num

/-- Theorem B, objective-value form:
for a symmetric idempotent projector and a unit pure state, commutation with
`vv*` is equivalent to the pure-state objective being extremal. -/
theorem commutes_rankOne_iff_objective_extremal
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    CommutesWithPureState H v ↔ objective H v = 0 ∨ objective H v = 1 := by
  constructor
  · exact stationarity_expectation_extremal hv hidem
  · intro h
    refine (commutes_rankOne_iff_eigen_zero_or_one hv hidem hsymm).mpr ?_
    rcases h with hzero | hone
    · exact Or.inl ((objective_eq_zero_iff_Hv_eq_zero hidem hsymm).mp hzero)
    · exact Or.inr ((objective_eq_one_iff_Hv_eq_self hv hidem hsymm).mp hone)

/-- Theorem B, trace-objective form:
for a symmetric idempotent projector and a unit pure state, commutation with
`vv*` is equivalent to the trace objective being `0` or `1`. -/
theorem commutes_rankOne_iff_traceObjective_extremal
    [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} {v : E}
    (hv : ‖v‖ = 1) (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    CommutesWithPureState H v ↔ traceObjective H v = 0 ∨ traceObjective H v = 1 := by
  rw [traceObjective_eq_objective]
  exact commutes_rankOne_iff_objective_extremal hv hidem hsymm

/-- Paper-style unitary form of the extremal-value equivalence:
stationarity of the transported pure state is equivalent to
`f(U)=0 ∨ f(U)=1` for `f(U)=Tr(H Uψ₀U⁻¹)`. -/
theorem unitary_stationarity_iff_trace_extremal
    [FiniteDimensional ℂ E]
    {H : E →L[ℂ] E} (U : E ≃ₗᵢ[ℂ] E) {v0 : E}
    (hv0 : ‖v0‖ = 1) (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric) :
    (H.comp (conjugatedPureStateProjector U v0) =
        (conjugatedPureStateProjector U v0).comp H) ↔
      unitaryTraceObjective H U v0 = 0 ∨ unitaryTraceObjective H U v0 = 1 := by
  rw [unitaryTraceObjective_eq_traceObjective, traceObjective_eq_objective]
  have hiff :=
    commutes_rankOne_iff_objective_extremal
      (H := H) (v := U v0) (unitary_preserves_unit U hv0) hidem hsymm
  unfold CommutesWithPureState at hiff
  rw [← conjugated_rankOne_projector U v0] at hiff
  exact hiff

end MathlibProject.GlobalOptimality
