/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.FrobeniusNorm
import MathlibProject.GlobalOptimality.PLConvergence

/-!
# Bridge from the commutator trace identity to PL

This file connects the complex Hilbert-Schmidt trace identity

`Tr(C† C) = 2 q (1 - q)`

to the real scalar PL hypotheses used in `PLConvergence`.
-/

noncomputable section

open scoped InnerProductSpace Topology
open Filter

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
  [CompleteSpace E] [FiniteDimensional ℂ E]

/-- Real form of the pure-state commutator trace identity.  If the complex
expectation value is the real scalar `q`, then the real part of
`Tr(C† C)` is exactly `2 q (1-q)`. -/
theorem pureStateCommutator_hilbertSchmidtTrace_re_eq_two_mul_q_gap
    {H : E →L[ℂ] E} {v : E} {q : ℝ}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hq : objective H v = (q : ℂ)) :
    (hilbertSchmidtTrace (pureStateCommutator H v)).re =
      2 * q * (1 - q) := by
  have htrace := pureStateCommutator_hilbertSchmidtTrace
    (E := E) (H := H) (v := v) hv hidem hsymm
  have hre := congrArg Complex.re htrace
  simpa [hq] using hre

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
/-- For a symmetric idempotent projector, the real objective value is the
squared norm of `H v`. -/
theorem objective_eq_norm_sq_of_projector
    {H : E →L[ℂ] E} {v : E} {q : ℝ}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hq : objective H v = (q : ℂ)) :
    q = ‖H v‖ ^ 2 := by
  let a := H v
  have hHa : H a = a := by
    dsimp [a]
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  have haa : inner ℂ a a = (q : ℂ) := by
    calc
      inner ℂ a a = inner ℂ (H v) a := by rfl
      _ = inner ℂ v (H a) := hsymm v a
      _ = objective H v := by simp [objective, a, hHa]
      _ = (q : ℂ) := hq
  have hre : (inner ℂ a a).re = q := by
    simpa using congrArg Complex.re haa
  have hinner : (inner ℂ a a).re = ‖a‖ ^ 2 := by
    simp [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re]
  have hqnorm : q = ‖a‖ ^ 2 := by linarith
  simpa [a] using hqnorm

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
/-- In particular, the real objective value of a symmetric idempotent projector
on a pure state is nonnegative. -/
theorem objective_nonneg_of_projector
    {H : E →L[ℂ] E} {v : E} {q : ℝ}
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hq : objective H v = (q : ℂ)) :
    0 ≤ q := by
  rw [objective_eq_norm_sq_of_projector hidem hsymm hq]
  exact sq_nonneg _

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
/-- The real objective value of a symmetric idempotent projector on a unit pure
state is at most one. -/
theorem objective_le_one_of_projector
    {H : E →L[ℂ] E} {v : E} {q : ℝ}
    (hv : ‖v‖ = 1)
    (hidem : H.comp H = H)
    (hsymm : (H : E →ₗ[ℂ] E).IsSymmetric)
    (hq : objective H v = (q : ℂ)) :
    q ≤ 1 := by
  let a := H v
  let w := v - a
  have hHa : H a = a := by
    dsimp [a]
    calc
      H (H v) = (H.comp H) v := rfl
      _ = H v := by rw [hidem]
  have haa : inner ℂ a a = (q : ℂ) := by
    calc
      inner ℂ a a = inner ℂ (H v) a := by rfl
      _ = inner ℂ v (H a) := hsymm v a
      _ = objective H v := by simp [objective, a, hHa]
      _ = (q : ℂ) := hq
  have haw : inner ℂ a w = 0 := by
    have hs : inner ℂ (H v) v = inner ℂ v (H v) := by
      simpa using hsymm v v
    dsimp [w, a]
    calc
      inner ℂ (H v) (v - H v) =
          inner ℂ (H v) v - inner ℂ (H v) (H v) := by
        rw [inner_sub_right]
      _ = inner ℂ v (H v) - inner ℂ (H v) (H v) := by rw [hs]
      _ = objective H v - inner ℂ a a := by rfl
      _ = 0 := by rw [haa, hq]; simp
  have hv_decomp : v = a + w := by simp [w, a]
  have hpy := norm_add_sq_eq_norm_sq_add_norm_sq_of_inner_eq_zero a w haw
  have hanorm_sq : ‖a‖ ^ 2 = q := by
    have hre : (inner ℂ a a).re = q := by
      simpa using congrArg Complex.re haa
    have hinner : (inner ℂ a a).re = ‖a‖ ^ 2 := by
      simp [inner_self_eq_norm_sq_to_K, pow_two, Complex.mul_re]
    linarith
  have hmain : ‖a‖ * ‖a‖ ≤ 1 := by
    have hpy' : ‖v‖ * ‖v‖ = ‖a‖ * ‖a‖ + ‖w‖ * ‖w‖ := by
      simpa [hv_decomp] using hpy
    have hw_nonneg : 0 ≤ ‖w‖ * ‖w‖ :=
      mul_nonneg (norm_nonneg _) (norm_nonneg _)
    have hvnorm_mul : ‖v‖ * ‖v‖ = 1 := by simp [hv]
    nlinarith
  have hpow : ‖a‖ ^ 2 ≤ 1 := by
    nlinarith [hmain]
  nlinarith [hanorm_sq]

omit [CompleteSpace E] [FiniteDimensional ℂ E] in
/-- Sequence version of `objective_le_one_of_projector`. -/
theorem q_le_one_of_projector_objective
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ)) :
    ∀ n, q n ≤ 1 := by
  intro n
  exact objective_le_one_of_projector (hv n) (hidem n) (hsymm n) (hq_obj n)

/-- Sequence-level bridge from the commutator trace identity to the scalar PL
inequality.  This removes the need to assume the formula
`gradSq k = 2 q_k (1-q_k)` separately when `gradSq` is given by the real part
of the Hilbert-Schmidt commutator trace. -/
theorem PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q gradSq : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hgradSq :
      ∀ n, gradSq n =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1) :
    ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n := by
  refine PL_of_two_mul_q_gap_formula hq_min hq_le_one ?_
  intro n
  rw [hgradSq n]
  exact pureStateCommutator_hilbertSchmidtTrace_re_eq_two_mul_q_gap
    (E := E) (H := H n) (v := v n)
    (hv n) (hidem n) (hsymm n) (hq n)

/-- The most common specialization of the bridge, where the squared-gradient
quantity is definitionally the real Hilbert-Schmidt commutator trace. -/
theorem PL_of_pureStateCommutator_hilbertSchmidtTrace_re
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1) :
    ∀ n,
      (1 / 3 : ℝ) * (1 - q n) ≤
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re := by
  exact PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
    (E := E) (H := H) (v := v) (q := q)
    hv hidem hsymm hq (fun _ => rfl) hq_min hq_le_one

/-- Sequence-level trace bridge with the natural projector upper bound proved
internally.  Compared with
`PL_of_pureStateCommutator_hilbertSchmidtTrace_formula`, this theorem no
longer takes `q_k ≤ 1` as a hypothesis. -/
theorem PL_of_pureStateCommutator_hilbertSchmidtTrace_formula_of_projector
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q gradSq : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hgradSq :
      ∀ n, gradSq n =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n) :
    ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n := by
  exact PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
    (E := E) (H := H) (v := v) (q := q) (gradSq := gradSq)
    hv hidem hsymm hq hgradSq hq_min
    (q_le_one_of_projector_objective hv hidem hsymm hq)

/-- Definitional trace-specialization of
`PL_of_pureStateCommutator_hilbertSchmidtTrace_formula_of_projector`. -/
theorem PL_of_pureStateCommutator_hilbertSchmidtTrace_re_of_projector
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n) :
    ∀ n,
      (1 / 3 : ℝ) * (1 - q n) ≤
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re := by
  exact PL_of_pureStateCommutator_hilbertSchmidtTrace_formula_of_projector
    (E := E) (H := H) (v := v) (q := q)
    hv hidem hsymm hq (fun _ => rfl) hq_min

/-- If the gradient squared is identified with the real commutator trace and
the objective is a projector expectation, then the upper bound `q_k ≤ 1`
follows from `q_k ≥ 0` and nonnegativity of
`‖grad‖² = 2q_k(1-q_k)`. -/
theorem q_le_one_of_pureStateCommutator_trace_gradSq
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re) :
    ∀ n, q n ≤ 1 := by
  intro n
  have htrace := pureStateCommutator_hilbertSchmidtTrace_re_eq_two_mul_q_gap
    (E := E) (H := H n) (v := v n) (q := q n)
    (hv n) (hidem n) (hsymm n) (hq_obj n)
  have hprod : 0 ≤ 2 * q n * (1 - q n) := by
    calc
      0 ≤ ‖grad (U n)‖ ^ 2 := sq_nonneg _
      _ = 2 * q n * (1 - q n) := by
        rw [hgradSq_trace n, htrace]
  have hq_nonneg : 0 ≤ q n :=
    objective_nonneg_of_projector (hidem n) (hsymm n) (hq_obj n)
  nlinarith [hq_nonneg]

/-- Frobenius-norm version of the PL bridge.  If `gradSq k` is the explicit
finite-dimensional Frobenius squared norm `∑ i, ‖[H_k, v_kv_k*] e_i‖²`, then
the PL inequality follows from the commutator norm identity on `1/6 ≤ q_k ≤ 1`. -/
theorem PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
    {ι : Type*} [Fintype ι]
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q gradSq : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hgradSq :
      ∀ n, gradSq n =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1) :
    ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n := by
  refine PL_of_two_mul_q_gap_formula hq_min hq_le_one ?_
  intro n
  rw [hgradSq n]
  exact pureStateCommutator_frobeniusNormSqInBasis_eq_two_mul_q_gap
    (E := E) (b := b n) (H := H n) (v := v n)
    (hv n) (hidem n) (hsymm n) (hq n)

/-- Frobenius PL bridge with the natural projector upper bound proved
internally.  Compared with
`PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula`, this theorem no
longer takes `q_k ≤ 1` as a hypothesis. -/
theorem PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula_of_projector
    {ι : Type*} [Fintype ι]
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q gradSq : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hgradSq :
      ∀ n, gradSq n =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n) :
    ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n := by
  exact PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
    (E := E) (b := b) (H := H) (v := v) (q := q) (gradSq := gradSq)
    hv hidem hsymm hq hgradSq hq_min
    (q_le_one_of_projector_objective hv hidem hsymm hq)

/-- Frobenius version of `q_le_one_of_pureStateCommutator_trace_gradSq`. -/
theorem q_le_one_of_pureStateCommutator_frobenius_gradSq
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ}
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n))) :
    ∀ n, q n ≤ 1 := by
  intro n
  have hfrob := pureStateCommutator_frobeniusNormSqInBasis_eq_two_mul_q_gap
    (E := E) (b := b n) (H := H n) (v := v n) (q := q n)
    (hv n) (hidem n) (hsymm n) (hq_obj n)
  have hprod : 0 ≤ 2 * q n * (1 - q n) := by
    calc
      0 ≤ ‖grad (U n)‖ ^ 2 := sq_nonneg _
      _ = 2 * q n * (1 - q n) := by
        rw [hgradSq_frobenius n, hfrob]
  have hq_nonneg : 0 ≤ q n :=
    objective_nonneg_of_projector (hidem n) (hsymm n) (hq_obj n)
  nlinarith [hq_nonneg]

/-- Complexity and convergence for an explicit trajectory when the PL
inequality is supplied by the explicit Frobenius squared norm of the pure-state
commutator. -/
theorem trajectory_objective_complexity_and_convergence_of_pureStateCommutator_frobenius
    {State ι : Type*} [Fintype ι]
    {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E}
    {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hgradSq_frobenius :
      ∀ n, gradSq n =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n :=
    PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
      (E := E) (b := b) (H := H) (v := v) (q := q) (gradSq := gradSq)
      hv hidem hsymm hq_obj hgradSq_frobenius hq_min hq_le_one
  have hPLf : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact trajectory_objective_complexity_and_convergence
    (U := U) (f := f) (gradSq := gradSq) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hPLf hsmoothModel

/-- Complexity and convergence for an explicit trajectory when the PL
inequality is supplied by the pure-state commutator trace identity.  Compared
with `trajectory_objective_complexity_and_convergence`, this theorem no longer
takes PL as an assumption. -/
theorem trajectory_objective_complexity_and_convergence_of_pureStateCommutator_trace
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {H : ℕ → E →L[ℂ] E} {v : ℕ → E}
    {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hgradSq_trace :
      ∀ n, gradSq n =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n :=
    PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
      (E := E) (H := H) (v := v) (q := q) (gradSq := gradSq)
      hv hidem hsymm hq_obj hgradSq_trace hq_min hq_le_one
  have hPLf : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact trajectory_objective_complexity_and_convergence
    (U := U) (f := f) (gradSq := gradSq) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hPLf hsmoothModel

/-- Concrete Hilbert-space gradient-ascent convergence where the PL input is
derived from the pure-state commutator trace identity.  The remaining
paper-specific bridge is the identification of the gradient norm squared with
the real Hilbert-Schmidt trace of the commutator. -/
theorem gradient_ascent_complexity_and_convergence_of_pureStateCommutator_trace
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_hilbertSchmidtTrace_formula_of_projector
      (E := E) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_trace hq_min
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Geometric-rate version of
`gradient_ascent_complexity_and_convergence_of_pureStateCommutator_trace`.
The commutator trace identity supplies PL, and the conclusion includes an
every-iterate geometric bound. -/
theorem gradient_ascent_geometric_complexity_and_convergence_of_pureStateCommutator_trace
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
        Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
      (E := E) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_trace hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_geometric_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Trace-commutator gradient-ascent convergence theorem: the commutator trace
identity supplies PL, and the conclusion includes geometric and exponential
rates, the stopping-time estimate, and asymptotic convergence. -/
theorem gradient_ascent_rate_complexity_and_convergence_of_pureStateCommutator_trace
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
      (E := E) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_trace hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_rate_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Tail-strengthened trace-commutator gradient-ascent convergence theorem.
After the paper stopping time, every later iterate has objective gap at most
`eps`, in addition to the geometric and exponential global rates. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_pureStateCommutator_trace
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
      (E := E) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_trace hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_tail_rate_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Tail-strengthened trace-commutator convergence theorem in the closed
region `q_k ≤ 1`.  This version also covers the already-optimal initial case
`q₀ = 1`, so it does not require `q₀ < 1`. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_pureStateCommutator_trace_of_le_one
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_hilbertSchmidtTrace_formula
      (E := E) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_trace hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_tail_rate_complexity_and_convergence_of_le_one
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one heps_pos hstep hPLf hsmoothLower

/-- Tail-strengthened trace-commutator convergence theorem using only the lower
region assumption `q_k ≥ 1/6`.  The upper bound `q_k ≤ 1` is derived from the
projector objective range `0 ≤ q_k ≤ 1`. -/
theorem gradient_ascent_tail_rate_of_pureStateCommutator_trace
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hq_le_one : ∀ n, q n ≤ 1 :=
    q_le_one_of_projector_objective
      (E := E) (H := H) (v := v) (q := q) hv hidem hsymm hq_obj
  exact gradient_ascent_tail_rate_complexity_and_convergence_of_pureStateCommutator_trace_of_le_one
    (E := E) (U := U) (f := f) (grad := grad) (H := H) (v := v) (q := q)
    hL_min hv hidem hsymm hq_obj hf_eq_q hq_min hq_le_one heps_pos
    hstep hgradSq_trace hsmoothLower

/-- Tail-strengthened trace-commutator convergence theorem where the PL-region
lower bound is required only at the initial point.  Monotonicity of the
gradient-ascent trajectory propagates `q₀ ≥ 1/6` to all later iterates. -/
theorem gradient_ascent_tail_rate_of_pureStateCommutator_trace_of_initial
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq0_min : (1 / 6 : ℝ) ≤ q 0)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf0_min : (1 / 6 : ℝ) ≤ f (U 0) := by
    simpa [hf_eq_q 0] using hq0_min
  have hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n := by
    have hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n) :=
      gradient_ascent_objective_lower_bound_of_initial
        hL_min hf0_min hstep hsmoothLower
    intro n
    simpa [hf_eq_q n] using hf_min n
  exact gradient_ascent_tail_rate_of_pureStateCommutator_trace
    (E := E) (U := U) (f := f) (grad := grad) (H := H) (v := v) (q := q)
    hL_min hv hidem hsymm hq_obj hf_eq_q hq_min heps_pos
    hstep hgradSq_trace hsmoothLower

/-- Trace-commutator convergence from only the initial lower-region condition,
with the optimality-gap convergence stated explicitly as
`1 - f(U_k) → 0`. -/
theorem gradient_ascent_tail_rate_gap_and_convergence_of_pureStateCommutator_trace_of_initial
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq0_min : (1 / 6 : ℝ) ≤ q 0)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => 1 - f (U n)) atTop (𝓝 0) ∧
            Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  obtain ⟨hgeom, hexp, htail, hconv⟩ :=
    gradient_ascent_tail_rate_of_pureStateCommutator_trace_of_initial
      (E := E) (U := U) (f := f) (grad := grad) (H := H) (v := v) (q := q)
      hL_min hv hidem hsymm hq_obj hf_eq_q hq0_min heps_pos
      hstep hgradSq_trace hsmoothLower
  exact ⟨hgeom, hexp, htail, one_sub_tendsto_zero_of_tendsto_one hconv, hconv⟩

/-- Final trace-commutator convergence theorem without an auxiliary `q`
sequence.  The scalar objective along the trajectory is `f(U_k)` itself, and
the feasible upper bound `f(U_k) ≤ 1` is derived from the projector objective
range. -/
theorem gradient_ascent_tail_rate_gap_and_convergence_of_pureStateCommutator_trace_objective
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hf_obj : ∀ n, objective (H n) (v n) = (f (U n) : ℂ))
    (hf0_min : (1 / 6 : ℝ) ≤ f (U 0))
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_trace :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        (hilbertSchmidtTrace (pureStateCommutator (H n) (v n))).re)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => 1 - f (U n)) atTop (𝓝 0) ∧
            Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact
    gradient_ascent_tail_rate_gap_and_convergence_of_pureStateCommutator_trace_of_initial
      (E := E) (U := U) (f := f) (grad := grad) (H := H) (v := v)
      (q := fun n => f (U n)) (L := L) (eps := eps)
      hL_min hv hidem hsymm hf_obj (by intro n; rfl) hf0_min heps_pos
      hstep hgradSq_trace hsmoothLower

/-- Concrete Hilbert-space gradient-ascent convergence where the PL input is
derived from the explicit Frobenius squared norm of the pure-state commutator.
The remaining paper-specific bridge is the identification of the gradient norm
squared with that Frobenius squared norm. -/
theorem gradient_ascent_complexity_and_convergence_of_pureStateCommutator_frobenius
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula_of_projector
      (E := E) (b := b) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_frobenius hq_min
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Geometric-rate version of
`gradient_ascent_complexity_and_convergence_of_pureStateCommutator_frobenius`.
The explicit Frobenius commutator identity supplies PL, and the conclusion
includes an every-iterate geometric bound. -/
theorem gradient_ascent_geometric_complexity_and_convergence_of_pureStateCommutator_frobenius
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
        Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
      (E := E) (b := b) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_frobenius hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_geometric_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Frobenius-commutator gradient-ascent convergence theorem: the explicit
Frobenius commutator identity supplies PL, and the conclusion includes
geometric and exponential rates, the stopping-time estimate, and asymptotic
convergence. -/
theorem gradient_ascent_rate_complexity_and_convergence_of_pureStateCommutator_frobenius
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
      (E := E) (b := b) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_frobenius hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_rate_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Tail-strengthened Frobenius-commutator gradient-ascent convergence theorem.
After the paper stopping time, every later iterate has objective gap at most
`eps`, in addition to the geometric and exponential global rates. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_pureStateCommutator_frobenius
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hf0_lt_one : f (U 0) < 1 := by
    rw [hf_eq_q 0]
    exact hq0_lt_one
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
      (E := E) (b := b) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_frobenius hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_tail_rate_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep hPLf hsmoothLower

/-- Tail-strengthened Frobenius-commutator convergence theorem in the closed
region `q_k ≤ 1`.  This version also covers the already-optimal initial case
`q₀ = 1`, so it does not require `q₀ < 1`. -/
theorem gradient_ascent_tail_rate_of_pureStateCommutator_frobenius_of_le_one
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf_le_one : ∀ n, f (U n) ≤ 1 := by
    intro n
    rw [hf_eq_q n]
    exact hq_le_one n
  have hPLq :
      ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ ‖grad (U n)‖ ^ 2 :=
    PL_of_pureStateCommutator_frobeniusNormSqInBasis_formula
      (E := E) (b := b) (H := H) (v := v) (q := q)
      (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hv hidem hsymm hq_obj hgradSq_frobenius hq_min hq_le_one
  have hPLf :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2 := by
    intro n
    simpa [hf_eq_q n] using hPLq n
  exact gradient_ascent_tail_rate_complexity_and_convergence_of_le_one
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one heps_pos hstep hPLf hsmoothLower

/-- Tail-strengthened Frobenius-commutator convergence theorem using only the
lower region assumption `q_k ≥ 1/6`.  The upper bound `q_k ≤ 1` is derived from
the projector objective range `0 ≤ q_k ≤ 1`. -/
theorem gradient_ascent_tail_rate_of_pureStateCommutator_frobenius
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hq_le_one : ∀ n, q n ≤ 1 :=
    q_le_one_of_projector_objective
      (E := E) (H := H) (v := v) (q := q) hv hidem hsymm hq_obj
  exact gradient_ascent_tail_rate_of_pureStateCommutator_frobenius_of_le_one
    (E := E) (U := U) (f := f) (grad := grad) (b := b) (H := H) (v := v)
    (q := q) hL_min hv hidem hsymm hq_obj hf_eq_q hq_min hq_le_one
    heps_pos hstep hgradSq_frobenius hsmoothLower

/-- Tail-strengthened Frobenius-commutator convergence theorem where the
PL-region lower bound is required only at the initial point.  Monotonicity of
the gradient-ascent trajectory propagates `q₀ ≥ 1/6` to all later iterates. -/
theorem gradient_ascent_tail_rate_of_pureStateCommutator_frobenius_of_initial
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq0_min : (1 / 6 : ℝ) ≤ q 0)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  have hf0_min : (1 / 6 : ℝ) ≤ f (U 0) := by
    simpa [hf_eq_q 0] using hq0_min
  have hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n := by
    have hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n) :=
      gradient_ascent_objective_lower_bound_of_initial
        hL_min hf0_min hstep hsmoothLower
    intro n
    simpa [hf_eq_q n] using hf_min n
  exact gradient_ascent_tail_rate_of_pureStateCommutator_frobenius
    (E := E) (U := U) (f := f) (grad := grad) (b := b) (H := H) (v := v)
    (q := q) hL_min hv hidem hsymm hq_obj hf_eq_q hq_min heps_pos
    hstep hgradSq_frobenius hsmoothLower

/-- Frobenius-commutator convergence from only the initial lower-region
condition, with the optimality-gap convergence stated explicitly as
`1 - f(U_k) → 0`. -/
theorem gradient_ascent_tail_rate_gap_and_convergence_of_pureStateCommutator_frobenius_of_initial
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {q : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hq_obj : ∀ n, objective (H n) (v n) = (q n : ℂ))
    (hf_eq_q : ∀ n, f (U n) = q n)
    (hq0_min : (1 / 6 : ℝ) ≤ q 0)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => 1 - f (U n)) atTop (𝓝 0) ∧
            Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  obtain ⟨hgeom, hexp, htail, hconv⟩ :=
    gradient_ascent_tail_rate_of_pureStateCommutator_frobenius_of_initial
      (E := E) (U := U) (f := f) (grad := grad) (b := b) (H := H) (v := v)
      (q := q) hL_min hv hidem hsymm hq_obj hf_eq_q hq0_min heps_pos
      hstep hgradSq_frobenius hsmoothLower
  exact ⟨hgeom, hexp, htail, one_sub_tendsto_zero_of_tendsto_one hconv, hconv⟩

/-- Final Frobenius-commutator convergence theorem without an auxiliary `q`
sequence.  The scalar objective along the trajectory is `f(U_k)` itself, and
the feasible upper bound `f(U_k) ≤ 1` is derived from the projector objective
range. -/
theorem gradient_ascent_tail_rate_gap_and_convergence_of_pureStateCommutator_frobenius_objective
    {State ι : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    [Fintype ι]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {b : ℕ → OrthonormalBasis ι ℂ E}
    {H : ℕ → E →L[ℂ] E} {v : ℕ → E} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hv : ∀ n, ‖v n‖ = 1)
    (hidem : ∀ n, (H n).comp (H n) = H n)
    (hsymm : ∀ n, (H n : E →ₗ[ℂ] E).IsSymmetric)
    (hf_obj : ∀ n, objective (H n) (v n) = (f (U n) : ℂ))
    (hf0_min : (1 / 6 : ℝ) ≤ f (U 0))
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq_frobenius :
      ∀ n, ‖grad (U n)‖ ^ 2 =
        frobeniusNormSqInBasis (b n) (pureStateCommutator (H n) (v n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => 1 - f (U n)) atTop (𝓝 0) ∧
            Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact
    gradient_ascent_tail_rate_gap_and_convergence_of_pureStateCommutator_frobenius_of_initial
      (E := E) (U := U) (f := f) (grad := grad) (b := b) (H := H) (v := v)
      (q := fun n => f (U n)) (L := L) (eps := eps)
      hL_min hv hidem hsymm hf_obj (by intro n; rfl) hf0_min heps_pos
      hstep hgradSq_frobenius hsmoothLower

end MathlibProject.GlobalOptimality
