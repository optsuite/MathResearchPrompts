/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import Mathlib

/-!
# PL-style scalar convergence

This file formalizes the first scalar-analysis target from
`FormalizationTargets.md`: a one-step contraction
`g_{k+1} ≤ c g_k` implies the geometric bound `g_n ≤ c^n g_0`.

The later theorems in this file package the same scalar recurrence with
PL/smooth-improvement hypotheses, explicit complexity bounds, and convergence
of the residual.
-/

open scoped Topology

namespace MathlibProject.GlobalOptimality

open Filter

/-- A nonnegative contraction factor gives geometric decay. -/
theorem geometric_decay_of_step
    {g : ℕ → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (hstep : ∀ n, g (n + 1) ≤ c * g n) :
    ∀ n, g n ≤ c ^ n * g 0 := by
  intro n
  induction n with
  | zero =>
      simp
  | succ n ih =>
      calc
        g (n + 1) ≤ c * g n := hstep n
        _ ≤ c * (c ^ n * g 0) := mul_le_mul_of_nonneg_left ih hc
        _ = c ^ (n + 1) * g 0 := by ring

/-- Paper-style contraction with factor `1 - rho`. -/
theorem geometric_decay_of_one_sub_step
    {g : ℕ → ℝ} {rho : ℝ} (hrho_le_one : rho ≤ 1)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n) :
    ∀ n, g n ≤ (1 - rho) ^ n * g 0 := by
  exact geometric_decay_of_step (sub_nonneg.mpr hrho_le_one) hstep

/-- If a geometric upper bound is already below `eps`, then the sequence is below `eps`. -/
theorem decay_below_of_geometric_below
    {g : ℕ → ℝ} {c eps : ℝ} {T : ℕ}
    (hc : 0 ≤ c) (hstep : ∀ n, g (n + 1) ≤ c * g n)
    (hbound : c ^ T * g 0 ≤ eps) :
    g T ≤ eps :=
  le_trans (geometric_decay_of_step hc hstep T) hbound

/-- The same final-step rule for the paper-style factor `1 - rho`. -/
theorem decay_below_of_one_sub_geometric_below
    {g : ℕ → ℝ} {rho eps : ℝ} {T : ℕ}
    (hrho_le_one : rho ≤ 1)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n)
    (hbound : (1 - rho) ^ T * g 0 ≤ eps) :
    g T ≤ eps :=
  decay_below_of_geometric_below (sub_nonneg.mpr hrho_le_one) hstep hbound

/-- A nonnegative sequence satisfying a strict geometric contraction converges
to zero. -/
theorem tendsto_zero_of_geometric_step
    {g : ℕ → ℝ} {c : ℝ}
    (hc_nonneg : 0 ≤ c) (hc_lt_one : c < 1)
    (hg_nonneg : ∀ n, 0 ≤ g n)
    (hstep : ∀ n, g (n + 1) ≤ c * g n) :
    Tendsto g atTop (𝓝 0) := by
  have hbound : ∀ n, g n ≤ c ^ n * g 0 :=
    geometric_decay_of_step hc_nonneg hstep
  have hright : Tendsto (fun n : ℕ => c ^ n * g 0) atTop (𝓝 0) := by
    simpa using
      (tendsto_pow_atTop_nhds_zero_of_lt_one hc_nonneg hc_lt_one).mul tendsto_const_nhds
  exact squeeze_zero hg_nonneg hbound hright

/-- Paper-style strict contraction implies convergence of the scalar gap to
zero. -/
theorem tendsto_zero_of_one_sub_step
    {g : ℕ → ℝ} {rho : ℝ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hg_nonneg : ∀ n, 0 ≤ g n)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n) :
    Tendsto g atTop (𝓝 0) := by
  exact tendsto_zero_of_geometric_step
    (sub_nonneg.mpr hrho_le_one) (by linarith) hg_nonneg hstep

/-- The elementary exponential estimate used to pass from a geometric rate to an
`exp (-rho * T)` rate. -/
theorem one_sub_pow_le_exp_neg_mul
    {rho : ℝ} (hrho_le_one : rho ≤ 1) (T : ℕ) :
    (1 - rho) ^ T ≤ Real.exp (-(rho * T)) := by
  have hbase_nonneg : 0 ≤ 1 - rho := sub_nonneg.mpr hrho_le_one
  have hbase_le : 1 - rho ≤ Real.exp (-rho) := by
    simpa using Real.one_sub_le_exp_neg rho
  calc
    (1 - rho) ^ T ≤ (Real.exp (-rho)) ^ T :=
      pow_le_pow_left₀ hbase_nonneg hbase_le T
    _ = Real.exp (T * (-rho)) := by rw [← Real.exp_nat_mul]
    _ = Real.exp (-(rho * T)) := by ring_nf

/-- If the exponential upper bound is small enough according to the logarithmic
threshold, then it is below `eps`. -/
theorem exp_neg_mul_mul_le_eps_of_log_le
    {rho g0 eps : ℝ} {T : ℕ}
    (hg0_pos : 0 < g0) (heps_pos : 0 < eps)
    (hT : Real.log (g0 / eps) ≤ rho * T) :
    Real.exp (-(rho * T)) * g0 ≤ eps := by
  have hneg : -(rho * T) ≤ -Real.log (g0 / eps) := by linarith
  have hexp : Real.exp (-(rho * T)) ≤ Real.exp (-Real.log (g0 / eps)) :=
    Real.exp_le_exp.mpr hneg
  have hratio_pos : 0 < g0 / eps := div_pos hg0_pos heps_pos
  have hlog : Real.exp (-Real.log (g0 / eps)) = eps / g0 := by
    rw [Real.exp_neg, Real.exp_log hratio_pos]
    field_simp [hg0_pos.ne', heps_pos.ne']
  have hmul : Real.exp (-(rho * T)) * g0 ≤ (eps / g0) * g0 :=
    mul_le_mul_of_nonneg_right (by simpa [hlog] using hexp) hg0_pos.le
  calc
    Real.exp (-(rho * T)) * g0 ≤ (eps / g0) * g0 := hmul
    _ = eps := by field_simp [hg0_pos.ne']

/-- Logarithmic stopping condition for a sequence satisfying
`g_{k+1} ≤ (1-rho) g_k`. -/
theorem decay_below_of_log_bound
    {g : ℕ → ℝ} {rho eps : ℝ} {T : ℕ}
    (hrho_le_one : rho ≤ 1) (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n)
    (hT : Real.log (g 0 / eps) ≤ rho * T) :
    g T ≤ eps := by
  have hgeom := geometric_decay_of_one_sub_step hrho_le_one hstep T
  have hpow_exp := one_sub_pow_le_exp_neg_mul hrho_le_one T
  have hpow_mul : (1 - rho) ^ T * g 0 ≤ Real.exp (-(rho * T)) * g 0 :=
    mul_le_mul_of_nonneg_right hpow_exp hg0_pos.le
  exact le_trans hgeom <| le_trans hpow_mul <|
    exp_neg_mul_mul_le_eps_of_log_le hg0_pos heps_pos hT

/-- Tail version of `decay_below_of_log_bound`: once the logarithmic threshold
has been reached, every later iterate is below `eps`. -/
theorem decay_below_of_log_bound_forall_ge
    {g : ℕ → ℝ} {rho eps : ℝ} {T : ℕ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n)
    (hT : Real.log (g 0 / eps) ≤ rho * T) :
    ∀ n, T ≤ n → g n ≤ eps := by
  intro n hn
  have hTn : Real.log (g 0 / eps) ≤ rho * n := by
    have hmono : rho * (T : ℝ) ≤ rho * (n : ℝ) := by
      exact mul_le_mul_of_nonneg_left (by exact_mod_cast hn) hrho_pos.le
    exact le_trans hT hmono
  exact decay_below_of_log_bound hrho_le_one hg0_pos heps_pos hstep hTn

/-- Logarithmic stopping condition written as
`rho⁻¹ * log(g₀ / eps) ≤ T`. -/
theorem decay_below_of_inv_mul_log_bound
    {g : ℕ → ℝ} {rho eps : ℝ} {T : ℕ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n)
    (hT : rho⁻¹ * Real.log (g 0 / eps) ≤ T) :
    g T ≤ eps := by
  have hmul := mul_le_mul_of_nonneg_left hT hrho_pos.le
  have hcancel : rho * (rho⁻¹ * Real.log (g 0 / eps)) = Real.log (g 0 / eps) := by
    field_simp [hrho_pos.ne']
  have hT' : Real.log (g 0 / eps) ≤ rho * T := by
    nlinarith
  exact decay_below_of_log_bound hrho_le_one hg0_pos heps_pos hstep hT'

/-- Ceiling version of the logarithmic stopping condition. -/
theorem decay_below_of_natCeil_inv_mul_log_bound
    {g : ℕ → ℝ} {rho eps : ℝ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n) :
    g ⌈rho⁻¹ * Real.log (g 0 / eps)⌉₊ ≤ eps := by
  refine decay_below_of_inv_mul_log_bound hrho_pos hrho_le_one hg0_pos heps_pos hstep ?_
  exact Nat.le_ceil _

/-- Tail version of the ceiling logarithmic stopping condition. -/
theorem decay_below_of_natCeil_inv_mul_log_bound_forall_ge
    {g : ℕ → ℝ} {rho eps : ℝ}
    (hrho_pos : 0 < rho) (hrho_le_one : rho ≤ 1)
    (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - rho) * g n) :
    ∀ n, ⌈rho⁻¹ * Real.log (g 0 / eps)⌉₊ ≤ n → g n ≤ eps := by
  let T : ℕ := ⌈rho⁻¹ * Real.log (g 0 / eps)⌉₊
  have hceil : rho⁻¹ * Real.log (g 0 / eps) ≤ (T : ℝ) := Nat.le_ceil _
  have hmul := mul_le_mul_of_nonneg_left hceil hrho_pos.le
  have hcancel : rho * (rho⁻¹ * Real.log (g 0 / eps)) = Real.log (g 0 / eps) := by
    field_simp [hrho_pos.ne']
  have hT : Real.log (g 0 / eps) ≤ rho * T := by
    nlinarith
  exact decay_below_of_log_bound_forall_ge
    hrho_pos hrho_le_one hg0_pos heps_pos hstep hT

/-- Paper-style stopping time with the contraction rate written as
`rho = (6 L)⁻¹`.  This is the scalar recurrence conclusion behind the
iteration bound `⌈6 L log(g₀ / ε)⌉₊`. -/
theorem decay_below_of_six_mul_L_log_bound
    {g : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - (6 * L)⁻¹) * g n) :
    g ⌈6 * L * Real.log (g 0 / eps)⌉₊ ≤ eps := by
  have h6L_pos : 0 < 6 * L := by positivity
  have hrho_pos : 0 < (6 * L)⁻¹ := inv_pos.mpr h6L_pos
  have hrho_le_one : (6 * L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_rate
  have hceil :
      ⌈((6 * L)⁻¹)⁻¹ * Real.log (g 0 / eps)⌉₊ =
        ⌈6 * L * Real.log (g 0 / eps)⌉₊ := by
    congr 1
    rw [inv_inv]
  simpa [hceil] using
    (decay_below_of_natCeil_inv_mul_log_bound
      (g := g) (rho := (6 * L)⁻¹) (eps := eps)
      hrho_pos hrho_le_one hg0_pos heps_pos hstep)

/-- Tail version of the paper-style stopping time: every iterate after
`⌈6 L log(g₀ / ε)⌉₊` is below `eps`. -/
theorem decay_below_of_six_mul_L_log_bound_forall_ge
    {g : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hg0_pos : 0 < g 0) (heps_pos : 0 < eps)
    (hstep : ∀ n, g (n + 1) ≤ (1 - (6 * L)⁻¹) * g n) :
    ∀ n, ⌈6 * L * Real.log (g 0 / eps)⌉₊ ≤ n → g n ≤ eps := by
  have h6L_pos : 0 < 6 * L := by positivity
  have hrho_pos : 0 < (6 * L)⁻¹ := inv_pos.mpr h6L_pos
  have hrho_le_one : (6 * L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_rate
  have hceil :
      ⌈((6 * L)⁻¹)⁻¹ * Real.log (g 0 / eps)⌉₊ =
        ⌈6 * L * Real.log (g 0 / eps)⌉₊ := by
    congr 1
    rw [inv_inv]
  simpa [hceil] using
    (decay_below_of_natCeil_inv_mul_log_bound_forall_ge
      (g := g) (rho := (6 * L)⁻¹) (eps := eps)
      hrho_pos hrho_le_one hg0_pos heps_pos hstep)

/-- The same paper-style complexity conclusion stated directly for the gap
sequence `1 - q_k`. -/
theorem one_sub_q_decay_below_of_six_mul_L_log_bound
    {q : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - q 0) (heps_pos : 0 < eps)
    (hstep :
      ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n)) :
    1 - q ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ eps := by
  simpa using
    (decay_below_of_six_mul_L_log_bound
      (g := fun n => 1 - q n) (L := L) (eps := eps)
      hL_pos hL_rate hgap0_pos heps_pos hstep)

/-- Tail version of the paper-style complexity conclusion for the gap
sequence `1 - q_k`. -/
theorem one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge
    {q : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - q 0) (heps_pos : 0 < eps)
    (hstep :
      ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n)) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
        1 - q n ≤ eps := by
  simpa using
    (decay_below_of_six_mul_L_log_bound_forall_ge
      (g := fun n => 1 - q n) (L := L) (eps := eps)
      hL_pos hL_rate hgap0_pos heps_pos hstep)

/-- If the initial gap is zero and gaps are nonnegative, the contraction
recurrence forces every later gap to remain zero. -/
theorem one_sub_q_eq_zero_of_initial_eq_one_and_step
    {q : ℕ → ℝ} {L : ℝ}
    (_hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - q n)
    (hq0 : q 0 = 1)
    (hstep :
      ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n)) :
    ∀ n, 1 - q n = 0 := by
  intro n
  induction n with
  | zero =>
      simp [hq0]
  | succ n ih =>
      have hle : 1 - q (n + 1) ≤ 0 := by
        simpa [ih] using hstep n
      exact le_antisymm hle (hgap_nonneg (n + 1))

/-- Tail complexity for the gap sequence without excluding the already-optimal
case `q₀ = 1`.  If `q₀ < 1`, this is the logarithmic stopping-time theorem; if
`q₀ = 1`, all later gaps are zero. -/
theorem one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge_of_le_one
    {q : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hq_le_one : ∀ n, q n ≤ 1) (heps_pos : 0 < eps)
    (hstep :
      ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n)) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
        1 - q n ≤ eps := by
  have hgap_nonneg : ∀ n, 0 ≤ 1 - q n := by
    intro n
    exact sub_nonneg.mpr (hq_le_one n)
  rcases lt_or_eq_of_le (hgap_nonneg 0) with hgap0_pos | hgap0_zero
  · exact one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge
      hL_pos hL_rate hgap0_pos heps_pos hstep
  · have hq0 : q 0 = 1 := by linarith
    have hzero :=
      one_sub_q_eq_zero_of_initial_eq_one_and_step
        hL_rate hgap_nonneg hq0 hstep
    intro n _hn
    simpa [hzero n] using heps_pos.le

/-- With the paper-style contraction rate `1 - (6L)⁻¹`, any nonnegative gap
sequence converges to zero. -/
theorem tendsto_zero_of_six_mul_L_step
    {g : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hg_nonneg : ∀ n, 0 ≤ g n)
    (hstep : ∀ n, g (n + 1) ≤ (1 - (6 * L)⁻¹) * g n) :
    Tendsto g atTop (𝓝 0) := by
  have h6L_pos : 0 < 6 * L := by positivity
  have hrho_pos : 0 < (6 * L)⁻¹ := inv_pos.mpr h6L_pos
  have hrho_le_one : (6 * L)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ hL_rate
  exact tendsto_zero_of_one_sub_step hrho_pos hrho_le_one hg_nonneg hstep

/-- The paper-style gap statement as an actual convergence theorem:
`1 - q_k → 0`. -/
theorem one_sub_q_tendsto_zero_of_six_mul_L_step
    {q : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - q n)
    (hstep :
      ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n)) :
    Tendsto (fun n => 1 - q n) atTop (𝓝 0) :=
  tendsto_zero_of_six_mul_L_step hL_pos hL_rate hgap_nonneg hstep

/-- Equivalently, under the same contraction hypotheses, the objective values
`q_k` converge to the optimal value `1`. -/
theorem q_tendsto_one_of_six_mul_L_step
    {q : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - q n)
    (hstep :
      ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n)) :
    Tendsto q atTop (𝓝 1) := by
  have hgap :
      Tendsto (fun n => 1 - q n) atTop (𝓝 0) :=
    one_sub_q_tendsto_zero_of_six_mul_L_step hL_pos hL_rate hgap_nonneg hstep
  have hq :
      Tendsto (fun n => (1 : ℝ) - (1 - q n)) atTop (𝓝 ((1 : ℝ) - 0)) :=
    tendsto_const_nhds.sub hgap
  simpa using hq

/-- Objective convergence to the optimal value is equivalently convergence of
the optimality gap to zero.  This small wrapper is useful in final packaged
statements, where the paper usually states the gap convergence explicitly. -/
theorem one_sub_tendsto_zero_of_tendsto_one
    {q : ℕ → ℝ} (hq : Tendsto q atTop (𝓝 1)) :
    Tendsto (fun n => 1 - q n) atTop (𝓝 0) := by
  have hgap :
      Tendsto (fun n => (1 : ℝ) - q n) atTop (𝓝 ((1 : ℝ) - 1)) :=
    tendsto_const_nhds.sub hq
  simpa using hgap

/-- If the objective values are bounded above by the optimum `1`, then the
optimality gaps are nonnegative. -/
theorem one_sub_nonneg_of_le_one {q : ℕ → ℝ} (hq_le_one : ∀ n, q n ≤ 1) :
    ∀ n, 0 ≤ 1 - q n := by
  intro n
  exact sub_nonneg.mpr (hq_le_one n)

/-- If the initial objective value is strictly below the optimum `1`, then the
initial optimality gap is positive. -/
theorem one_sub_pos_of_lt_one {q : ℕ → ℝ} (hq0_lt_one : q 0 < 1) :
    0 < 1 - q 0 :=
  sub_pos.mpr hq0_lt_one

/-- The numeric lower bound on `L` used to make `(6L)⁻¹ ≤ 1`, stated in the
more recognizable form `1/6 ≤ L`. -/
theorem six_mul_L_rate_of_one_div_six_le {L : ℝ} (hL_min : (1 / 6 : ℝ) ≤ L) :
    1 ≤ 6 * L := by
  nlinarith

/-- The same lower bound also gives positivity of `L`. -/
theorem L_pos_of_one_div_six_le {L : ℝ} (hL_min : (1 / 6 : ℝ) ≤ L) :
    0 < L := by
  nlinarith

/-- The scalar PL inequality used in the global-optimality application follows
from the commutator-trace shape `2q(1-q)` on the region `q ≥ 1/6`. -/
theorem one_third_gap_le_two_mul_q_gap
    {q : ℝ} (hq_min : (1 / 6 : ℝ) ≤ q) (hq_le_one : q ≤ 1) :
    (1 / 3 : ℝ) * (1 - q) ≤ 2 * q * (1 - q) := by
  have hgap_nonneg : 0 ≤ 1 - q := sub_nonneg.mpr hq_le_one
  have hcoeff : (1 / 3 : ℝ) ≤ 2 * q := by nlinarith
  exact mul_le_mul_of_nonneg_right hcoeff hgap_nonneg

/-- Sequence version of `one_third_gap_le_two_mul_q_gap`.  If a squared-gradient
quantity has the commutator-trace form `2 q_k (1-q_k)` and the trajectory stays
in `1/6 ≤ q_k ≤ 1`, then the PL inequality is automatic. -/
theorem PL_of_two_mul_q_gap_formula
    {q gradSq : ℕ → ℝ}
    (hq_min : ∀ n, (1 / 6 : ℝ) ≤ q n)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hgradSq : ∀ n, gradSq n = 2 * q n * (1 - q n)) :
    ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n := by
  intro n
  rw [hgradSq n]
  exact one_third_gap_le_two_mul_q_gap (hq_min n) (hq_le_one n)

/-- A per-step objective improvement of at least `(6L)⁻¹` times the current
gap implies the paper-style gap contraction. -/
theorem one_sub_q_step_of_gap_improvement
    {q : ℕ → ℝ} {L : ℝ}
    (himprove :
      ∀ n, (6 * L)⁻¹ * (1 - q n) ≤ q (n + 1) - q n) :
    ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n) := by
  intro n
  calc
    1 - q (n + 1) = (1 - q n) - (q (n + 1) - q n) := by ring
    _ ≤ (1 - q n) - (6 * L)⁻¹ * (1 - q n) :=
      sub_le_sub_left (himprove n) (1 - q n)
    _ = (1 - (6 * L)⁻¹) * (1 - q n) := by ring

/-- The usual one-dimensional consequence of an `L`-smooth lower quadratic
model at the step size `η = L⁻¹`: if the model gives

`f(x⁺) - f(x) ≥ η ‖∇f(x)‖² - (L / 2) η² ‖∇f(x)‖²`,

then at `η = L⁻¹` it gives the familiar improvement
`f(x⁺) - f(x) ≥ (2L)⁻¹ ‖∇f(x)‖²`.

The theorem is stated for an abstract scalar `improve n`, so it can be reused
both for objective sequences `q n` and for explicit trajectories `f (U n)`. -/
theorem smooth_improvement_of_unit_over_L_quadratic_model
    {improve gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L)
    (hsmoothModel :
      ∀ n, L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤ improve n) :
    ∀ n, (2 * L)⁻¹ * gradSq n ≤ improve n := by
  intro n
  have hcoeff :
      L⁻¹ - (L / 2) * (L⁻¹) ^ 2 = (2 * L)⁻¹ := by
    field_simp [hL_pos.ne']
    ring
  calc
    (2 * L)⁻¹ * gradSq n
        = (L⁻¹ - (L / 2) * (L⁻¹) ^ 2) * gradSq n := by
          rw [hcoeff]
    _ = L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n := by ring
    _ ≤ improve n := hsmoothModel n

/-- PL plus a smoothness-based objective improvement step yields the
paper-style gap contraction.  Here `gradSq k` abstracts
`‖grad f(U_k)‖²`. -/
theorem one_sub_q_step_of_PL_smooth_improvement
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n) := by
  refine one_sub_q_step_of_gap_improvement (q := q) (L := L) ?_
  intro n
  have hscale_nonneg : 0 ≤ (2 * L)⁻¹ := by positivity
  have hscaled :
      (2 * L)⁻¹ * ((1 / 3 : ℝ) * (1 - q n)) ≤
        (2 * L)⁻¹ * gradSq n :=
    mul_le_mul_of_nonneg_left (hPL n) hscale_nonneg
  have hrewrite :
      (2 * L)⁻¹ * ((1 / 3 : ℝ) * (1 - q n)) =
        (6 * L)⁻¹ * (1 - q n) := by
    field_simp [hL_pos.ne']
    ring
  calc
    (6 * L)⁻¹ * (1 - q n)
        = (2 * L)⁻¹ * ((1 / 3 : ℝ) * (1 - q n)) := hrewrite.symm
    _ ≤ (2 * L)⁻¹ * gradSq n := hscaled
    _ ≤ q (n + 1) - q n := hsmooth n

/-- PL plus the standard `η = L⁻¹` smoothness lower quadratic model yields the
paper-style gap contraction.  This is stronger than taking the improvement
inequality as a hypothesis: the improvement is proved by
`smooth_improvement_of_unit_over_L_quadratic_model`. -/
theorem one_sub_q_step_of_PL_smooth_model
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    ∀ n, 1 - q (n + 1) ≤ (1 - (6 * L)⁻¹) * (1 - q n) :=
  one_sub_q_step_of_PL_smooth_improvement hL_pos hPL
    (smooth_improvement_of_unit_over_L_quadratic_model hL_pos hsmoothModel)

/-- PL plus smoothness improvement gives an explicit geometric gap bound for
every iterate, not only a stopping-time statement. -/
theorem one_sub_q_geometric_bound_of_PL_smooth_improvement
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    ∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0) := by
  have hstep := one_sub_q_step_of_PL_smooth_improvement hL_pos hPL hsmooth
  exact geometric_decay_of_one_sub_step
    (rho := (6 * L)⁻¹) (inv_le_one_of_one_le₀ hL_rate) hstep

/-- PL plus the standard smoothness lower quadratic model gives an explicit
geometric gap bound for every iterate. -/
theorem one_sub_q_geometric_bound_of_PL_smooth_model
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    ∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0) := by
  exact one_sub_q_geometric_bound_of_PL_smooth_improvement hL_pos hL_rate hPL
    (smooth_improvement_of_unit_over_L_quadratic_model hL_pos hsmoothModel)

/-- PL plus smoothness improvement gives the exponential-form global rate
`1 - q_n ≤ exp(-n/(6L)) (1-q₀)`. -/
theorem one_sub_q_exponential_bound_of_PL_smooth_improvement
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_nonneg : 0 ≤ 1 - q 0)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    ∀ n,
      1 - q n ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - q 0) := by
  intro n
  have hgeom := one_sub_q_geometric_bound_of_PL_smooth_improvement
    hL_pos hL_rate hPL hsmooth n
  have hexp :
      (1 - (6 * L)⁻¹) ^ n ≤ Real.exp (-((6 * L)⁻¹ * n)) :=
    one_sub_pow_le_exp_neg_mul
      (rho := (6 * L)⁻¹) (inv_le_one_of_one_le₀ hL_rate) n
  exact le_trans hgeom (mul_le_mul_of_nonneg_right hexp hgap0_nonneg)

/-- PL plus the standard smoothness lower quadratic model gives the
exponential-form global rate
`1 - q_n ≤ exp(-n/(6L)) (1-q₀)`. -/
theorem one_sub_q_exponential_bound_of_PL_smooth_model
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_nonneg : 0 ≤ 1 - q 0)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    ∀ n,
      1 - q n ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - q 0) := by
  exact one_sub_q_exponential_bound_of_PL_smooth_improvement
    hL_pos hL_rate hgap0_nonneg hPL
    (smooth_improvement_of_unit_over_L_quadratic_model hL_pos hsmoothModel)

/-- Finite-time complexity stated from PL and smoothness improvement
assumptions, rather than taking the contraction recurrence as a hypothesis. -/
theorem one_sub_q_decay_below_of_PL_smooth_improvement
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - q 0) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    1 - q ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ eps := by
  exact one_sub_q_decay_below_of_six_mul_L_log_bound
    hL_pos hL_rate hgap0_pos heps_pos
    (one_sub_q_step_of_PL_smooth_improvement hL_pos hPL hsmooth)

/-- Tail finite-time complexity from PL and smoothness improvement: every
iterate after the paper stopping time has gap at most `eps`. -/
theorem one_sub_q_decay_below_of_PL_smooth_improvement_forall_ge
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - q 0) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
        1 - q n ≤ eps := by
  exact one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge
    hL_pos hL_rate hgap0_pos heps_pos
    (one_sub_q_step_of_PL_smooth_improvement hL_pos hPL hsmooth)

/-- Tail finite-time complexity from PL and smoothness improvement, including
the already-optimal case `q₀ = 1`. -/
theorem one_sub_q_decay_below_of_PL_smooth_improvement_forall_ge_of_le_one
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hq_le_one : ∀ n, q n ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
        1 - q n ≤ eps := by
  exact one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge_of_le_one
    hL_pos hL_rate hq_le_one heps_pos
    (one_sub_q_step_of_PL_smooth_improvement hL_pos hPL hsmooth)

/-- Finite-time complexity from PL and the standard smoothness lower quadratic
model at the step size `η = L⁻¹`. -/
theorem one_sub_q_decay_below_of_PL_smooth_model
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - q 0) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    1 - q ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ eps := by
  exact one_sub_q_decay_below_of_six_mul_L_log_bound
    hL_pos hL_rate hgap0_pos heps_pos
    (one_sub_q_step_of_PL_smooth_model hL_pos hPL hsmoothModel)

/-- Tail finite-time complexity from PL and the standard smoothness lower
quadratic model at the step size `η = L⁻¹`. -/
theorem one_sub_q_decay_below_of_PL_smooth_model_forall_ge
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - q 0) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
        1 - q n ≤ eps := by
  exact one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge
    hL_pos hL_rate hgap0_pos heps_pos
    (one_sub_q_step_of_PL_smooth_model hL_pos hPL hsmoothModel)

/-- Tail finite-time complexity from PL and the standard smoothness model,
including the already-optimal case `q₀ = 1`. -/
theorem one_sub_q_decay_below_of_PL_smooth_model_forall_ge_of_le_one
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hq_le_one : ∀ n, q n ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
        1 - q n ≤ eps := by
  exact one_sub_q_decay_below_of_six_mul_L_log_bound_forall_ge_of_le_one
    hL_pos hL_rate hq_le_one heps_pos
    (one_sub_q_step_of_PL_smooth_model hL_pos hPL hsmoothModel)

/-- Asymptotic convergence from the same PL and smoothness improvement
assumptions: the scalar objective values converge to the optimal value `1`. -/
theorem q_tendsto_one_of_PL_smooth_improvement
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - q n)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ q (n + 1) - q n) :
    Tendsto q atTop (𝓝 1) :=
  q_tendsto_one_of_six_mul_L_step hL_pos hL_rate hgap_nonneg
    (one_sub_q_step_of_PL_smooth_improvement hL_pos hPL hsmooth)

/-- Asymptotic convergence from PL and the standard smoothness lower quadratic
model at the step size `η = L⁻¹`: the scalar objective values converge to the
optimal value `1`. -/
theorem q_tendsto_one_of_PL_smooth_model
    {q gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - q n)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    Tendsto q atTop (𝓝 1) :=
  q_tendsto_one_of_six_mul_L_step hL_pos hL_rate hgap_nonneg
    (one_sub_q_step_of_PL_smooth_model hL_pos hPL hsmoothModel)

/-- Combined finite-time and asymptotic PL/smoothness complexity statement.
The per-step improvement inequality is derived from the smoothness model,
rather than assumed directly. -/
theorem PL_smooth_complexity_and_convergence
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    1 - q ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ eps ∧
      Tendsto q atTop (𝓝 1) :=
  ⟨one_sub_q_decay_below_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_pos_of_lt_one hq0_lt_one) heps_pos hPL hsmoothModel,
    q_tendsto_one_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_nonneg_of_le_one hq_le_one) hPL hsmoothModel⟩

/-- Stronger combined PL/smoothness convergence theorem: in addition to the
paper stopping-time bound and asymptotic convergence, it records the explicit
geometric error bound for every iterate. -/
theorem PL_smooth_geometric_complexity_and_convergence
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    (∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0)) ∧
      1 - q ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ eps ∧
        Tendsto q atTop (𝓝 1) := by
  refine ⟨?_, PL_smooth_complexity_and_convergence
    hL_min hq_le_one hq0_lt_one heps_pos hPL hsmoothModel⟩
  exact one_sub_q_geometric_bound_of_PL_smooth_model
    (L_pos_of_one_div_six_le hL_min)
    (six_mul_L_rate_of_one_div_six_le hL_min) hPL hsmoothModel

/-- Strongest packaged scalar PL/smoothness theorem in this file: it records
both the discrete geometric rate and the exponential rate, together with the
paper stopping-time bound and asymptotic convergence. -/
theorem PL_smooth_rate_complexity_and_convergence
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    (∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0)) ∧
      (∀ n, 1 - q n ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - q 0)) ∧
        1 - q ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ eps ∧
          Tendsto q atTop (𝓝 1) := by
  refine ⟨?_, ?_, PL_smooth_complexity_and_convergence
    hL_min hq_le_one hq0_lt_one heps_pos hPL hsmoothModel⟩
  · exact one_sub_q_geometric_bound_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min) hPL hsmoothModel
  · exact one_sub_q_exponential_bound_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_nonneg_of_le_one hq_le_one 0) hPL hsmoothModel

/-- Tail-strengthened version of
`PL_smooth_rate_complexity_and_convergence`: after the paper stopping time,
every later iterate has gap at most `eps`. -/
theorem PL_smooth_tail_rate_complexity_and_convergence
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hq_le_one : ∀ n, q n ≤ 1)
    (hq0_lt_one : q 0 < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    (∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0)) ∧
      (∀ n, 1 - q n ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - q 0)) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
            1 - q n ≤ eps) ∧
          Tendsto q atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_sub_q_geometric_bound_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min) hPL hsmoothModel
  · exact one_sub_q_exponential_bound_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_nonneg_of_le_one hq_le_one 0) hPL hsmoothModel
  · exact one_sub_q_decay_below_of_PL_smooth_model_forall_ge
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_pos_of_lt_one hq0_lt_one) heps_pos hPL hsmoothModel
  · exact q_tendsto_one_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_nonneg_of_le_one hq_le_one) hPL hsmoothModel

/-- Strongest packaged scalar PL/smoothness theorem in the natural closed
region `q_k ≤ 1`: it does not exclude the already-optimal case `q₀ = 1`.
The conclusion still gives geometric and exponential rates, a tail
finite-time guarantee, and convergence to `1`. -/
theorem PL_smooth_tail_rate_complexity_and_convergence_of_le_one
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hq_le_one : ∀ n, q n ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    (∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0)) ∧
      (∀ n, 1 - q n ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - q 0)) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
            1 - q n ≤ eps) ∧
          Tendsto q atTop (𝓝 1) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · exact one_sub_q_geometric_bound_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min) hPL hsmoothModel
  · exact one_sub_q_exponential_bound_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_nonneg_of_le_one hq_le_one 0) hPL hsmoothModel
  · exact one_sub_q_decay_below_of_PL_smooth_model_forall_ge_of_le_one
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      hq_le_one heps_pos hPL hsmoothModel
  · exact q_tendsto_one_of_PL_smooth_model
      (L_pos_of_one_div_six_le hL_min)
      (six_mul_L_rate_of_one_div_six_le hL_min)
      (one_sub_nonneg_of_le_one hq_le_one) hPL hsmoothModel

/-- Strongest scalar PL/smoothness package: geometric and exponential rates,
tail finite-time complexity, explicit gap convergence, and objective
convergence.  This closed-region version also covers the already-optimal case
`q₀ = 1`. -/
theorem PL_smooth_tail_rate_gap_and_convergence_of_le_one
    {q gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hq_le_one : ∀ n, q n ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - q n) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          q (n + 1) - q n) :
    (∀ n, 1 - q n ≤ (1 - (6 * L)⁻¹) ^ n * (1 - q 0)) ∧
      (∀ n, 1 - q n ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - q 0)) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - q 0) / eps)⌉₊ ≤ n →
            1 - q n ≤ eps) ∧
          Tendsto (fun n => 1 - q n) atTop (𝓝 0) ∧
            Tendsto q atTop (𝓝 1) := by
  obtain ⟨hgeom, hexp, htail, hconv⟩ :=
    PL_smooth_tail_rate_complexity_and_convergence_of_le_one
      (q := q) (gradSq := gradSq) (L := L) (eps := eps)
      hL_min hq_le_one heps_pos hPL hsmoothModel
  exact ⟨hgeom, hexp, htail, one_sub_tendsto_zero_of_tendsto_one hconv, hconv⟩

/-- Finite-time complexity for an explicit algorithm trajectory `U_k` and
objective `f`.  The scalar `q_k` is now `f (U_k)`. -/
theorem trajectory_objective_decay_below_of_PL_smooth_improvement
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - f (U 0)) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ f (U (n + 1)) - f (U n)) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps := by
  simpa using
    (one_sub_q_decay_below_of_PL_smooth_improvement
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap0_pos heps_pos hPL hsmooth)

/-- Tail finite-time complexity for an explicit algorithm trajectory under PL
and a smoothness-improvement step. -/
theorem trajectory_objective_decay_below_of_PL_smooth_improvement_forall_ge
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - f (U 0)) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ f (U (n + 1)) - f (U n)) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
        1 - f (U n) ≤ eps := by
  simpa using
    (one_sub_q_decay_below_of_PL_smooth_improvement_forall_ge
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap0_pos heps_pos hPL hsmooth)

/-- Tail finite-time complexity for an explicit algorithm trajectory under PL
and a smoothness-improvement step, including the already-optimal initial case. -/
theorem trajectory_objective_decay_below_of_PL_smooth_improvement_forall_ge_of_le_one
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hf_le_one : ∀ n, f (U n) ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ f (U (n + 1)) - f (U n)) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
        1 - f (U n) ≤ eps := by
  simpa using
    (one_sub_q_decay_below_of_PL_smooth_improvement_forall_ge_of_le_one
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hf_le_one heps_pos hPL hsmooth)

/-- Explicit geometric gap bound for an algorithm trajectory under PL and a
smoothness-improvement step. -/
theorem trajectory_objective_geometric_bound_of_PL_smooth_improvement
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ f (U (n + 1)) - f (U n)) :
    ∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0)) := by
  simpa using
    (one_sub_q_geometric_bound_of_PL_smooth_improvement
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hPL hsmooth)

/-- Exponential-form gap bound for an algorithm trajectory under PL and a
smoothness-improvement step. -/
theorem trajectory_objective_exponential_bound_of_PL_smooth_improvement
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_nonneg : 0 ≤ 1 - f (U 0))
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ f (U (n + 1)) - f (U n)) :
    ∀ n,
      1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0)) := by
  simpa using
    (one_sub_q_exponential_bound_of_PL_smooth_improvement
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap0_nonneg hPL hsmooth)

/-- Finite-time complexity for an explicit algorithm trajectory using the
standard smoothness lower quadratic model at the step size `η = L⁻¹`. -/
theorem trajectory_objective_decay_below_of_PL_smooth_model
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - f (U 0)) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps := by
  simpa using
    (one_sub_q_decay_below_of_PL_smooth_model
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap0_pos heps_pos hPL hsmoothModel)

/-- Tail finite-time complexity for an explicit algorithm trajectory using the
standard smoothness lower quadratic model at the step size `η = L⁻¹`. -/
theorem trajectory_objective_decay_below_of_PL_smooth_model_forall_ge
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_pos : 0 < 1 - f (U 0)) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
        1 - f (U n) ≤ eps := by
  simpa using
    (one_sub_q_decay_below_of_PL_smooth_model_forall_ge
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap0_pos heps_pos hPL hsmoothModel)

/-- Tail finite-time complexity for an explicit algorithm trajectory under
the standard smoothness model, including the already-optimal initial case. -/
theorem trajectory_objective_decay_below_of_PL_smooth_model_forall_ge_of_le_one
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hf_le_one : ∀ n, f (U n) ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    ∀ n,
      ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
        1 - f (U n) ≤ eps := by
  simpa using
    (one_sub_q_decay_below_of_PL_smooth_model_forall_ge_of_le_one
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hf_le_one heps_pos hPL hsmoothModel)

/-- Explicit geometric gap bound for an algorithm trajectory under PL and the
standard smoothness lower quadratic model. -/
theorem trajectory_objective_geometric_bound_of_PL_smooth_model
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    ∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0)) := by
  simpa using
    (one_sub_q_geometric_bound_of_PL_smooth_model
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hPL hsmoothModel)

/-- Exponential-form gap bound for an algorithm trajectory under PL and the
standard smoothness lower quadratic model. -/
theorem trajectory_objective_exponential_bound_of_PL_smooth_model
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap0_nonneg : 0 ≤ 1 - f (U 0))
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    ∀ n,
      1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0)) := by
  simpa using
    (one_sub_q_exponential_bound_of_PL_smooth_model
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap0_nonneg hPL hsmoothModel)

/-- Asymptotic convergence for an explicit algorithm trajectory `U_k` and
objective `f`: the objective values converge to the optimal value `1`. -/
theorem trajectory_objective_tendsto_one_of_PL_smooth_improvement
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - f (U n))
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmooth :
      ∀ n, (2 * L)⁻¹ * gradSq n ≤ f (U (n + 1)) - f (U n)) :
    Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  simpa using
    (q_tendsto_one_of_PL_smooth_improvement
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap_nonneg hPL hsmooth)

/-- Asymptotic convergence for an explicit algorithm trajectory using the
standard smoothness lower quadratic model at the step size `η = L⁻¹`. -/
theorem trajectory_objective_tendsto_one_of_PL_smooth_model
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L : ℝ}
    (hL_pos : 0 < L) (hL_rate : 1 ≤ 6 * L)
    (hgap_nonneg : ∀ n, 0 ≤ 1 - f (U n))
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  simpa using
    (q_tendsto_one_of_PL_smooth_model
      (q := fun n => f (U n)) (gradSq := gradSq)
      hL_pos hL_rate hgap_nonneg hPL hsmoothModel)

/-- Combined complexity and convergence theorem for an explicit trajectory.
The smoothness-improvement inequality is proved from the lower quadratic model
for the chosen `η = L⁻¹` step. -/
theorem trajectory_objective_complexity_and_convergence
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) :=
  by
    simpa using
      (PL_smooth_complexity_and_convergence
        (q := fun n => f (U n)) (gradSq := gradSq) (L := L) (eps := eps)
        hL_min hf_le_one hf0_lt_one heps_pos hPL hsmoothModel)

/-- Stronger combined complexity and convergence theorem for an explicit
trajectory.  It includes the every-iterate geometric gap bound in addition to
the stopping-time estimate and asymptotic convergence. -/
theorem trajectory_objective_geometric_complexity_and_convergence
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
        Tendsto (fun n => f (U n)) atTop (𝓝 1) :=
  by
    simpa using
      (PL_smooth_geometric_complexity_and_convergence
        (q := fun n => f (U n)) (gradSq := gradSq) (L := L) (eps := eps)
        hL_min hf_le_one hf0_lt_one heps_pos hPL hsmoothModel)

/-- Strongest packaged trajectory theorem in this file: it includes both the
discrete geometric and exponential-form rates, the stopping-time estimate, and
asymptotic convergence. -/
theorem trajectory_objective_rate_complexity_and_convergence
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) :=
  by
    simpa using
      (PL_smooth_rate_complexity_and_convergence
        (q := fun n => f (U n)) (gradSq := gradSq) (L := L) (eps := eps)
        hL_min hf_le_one hf0_lt_one heps_pos hPL hsmoothModel)

/-- Tail-strengthened trajectory theorem: besides the geometric and
exponential rates, every iterate after the paper stopping time has gap at most
`eps`. -/
theorem trajectory_objective_tail_rate_complexity_and_convergence
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) :=
  by
    simpa using
      (PL_smooth_tail_rate_complexity_and_convergence
        (q := fun n => f (U n)) (gradSq := gradSq) (L := L) (eps := eps)
        hL_min hf_le_one hf0_lt_one heps_pos hPL hsmoothModel)

/-- Tail-strengthened trajectory theorem in the natural closed region
`f(U_k) ≤ 1`.  Unlike
`trajectory_objective_tail_rate_complexity_and_convergence`, it also covers the
already-optimal case `f(U₀)=1`. -/
theorem trajectory_objective_tail_rate_complexity_and_convergence_of_le_one
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) :=
  by
    simpa using
      (PL_smooth_tail_rate_complexity_and_convergence_of_le_one
        (q := fun n => f (U n)) (gradSq := gradSq) (L := L) (eps := eps)
        hL_min hf_le_one heps_pos hPL hsmoothModel)

/-- Strongest packaged trajectory theorem in the closed feasible region:
geometric and exponential gap rates, tail complexity, explicit convergence of
the optimality gap to zero, and convergence of the objective to `1`. -/
theorem trajectory_objective_tail_rate_gap_and_convergence_of_le_one
    {State : Type*} {U : ℕ → State} {f : State → ℝ}
    {gradSq : ℕ → ℝ} {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1) (heps_pos : 0 < eps)
    (hPL : ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ gradSq n)
    (hsmoothModel :
      ∀ n,
        L⁻¹ * gradSq n - (L / 2) * (L⁻¹) ^ 2 * gradSq n ≤
          f (U (n + 1)) - f (U n)) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        (∀ n,
          ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊ ≤ n →
            1 - f (U n) ≤ eps) ∧
          Tendsto (fun n => 1 - f (U n)) atTop (𝓝 0) ∧
            Tendsto (fun n => f (U n)) atTop (𝓝 1) :=
  by
    simpa using
      (PL_smooth_tail_rate_gap_and_convergence_of_le_one
        (q := fun n => f (U n)) (gradSq := gradSq) (L := L) (eps := eps)
        hL_min hf_le_one heps_pos hPL hsmoothModel)

/-- A concrete Hilbert-space gradient-ascent step supplies the smoothness model
used by the scalar PL proof.  The assumption `hsmoothLower` is the standard
lower quadratic model for ascent:

`f(x+d)-f(x) ≥ <grad x, d> - (L/2) ‖d‖²`.

Specializing it to the actual update `d = L⁻¹ • grad x` gives exactly the
`hsmoothModel` used above, with `gradSq n = ‖grad (U n)‖²`. -/
theorem smoothModel_of_gradient_ascent_step
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State} {L : ℝ}
    (hL_pos : 0 < L)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    ∀ n,
      L⁻¹ * ‖grad (U n)‖ ^ 2 -
          (L / 2) * (L⁻¹) ^ 2 * ‖grad (U n)‖ ^ 2 ≤
        f (U (n + 1)) - f (U n) := by
  intro n
  let g := grad (U n)
  have hmodel := hsmoothLower (U n) (L⁻¹ • g)
  have hstep' : f (U n + L⁻¹ • g) - f (U n) = f (U (n + 1)) - f (U n) := by
    rw [hstep n]
  have hLinv_nonneg : 0 ≤ L⁻¹ := inv_nonneg.mpr hL_pos.le
  have hnorm : ‖L⁻¹ • g‖ = L⁻¹ * ‖g‖ := by
    rw [norm_smul, Real.norm_of_nonneg hLinv_nonneg]
  have hlhs :
      inner ℝ g (L⁻¹ • g) - (L / 2) * ‖L⁻¹ • g‖ ^ 2 =
        L⁻¹ * ‖g‖ ^ 2 - (L / 2) * (L⁻¹) ^ 2 * ‖g‖ ^ 2 := by
    rw [inner_smul_right, real_inner_self_eq_norm_sq, hnorm]
    ring
  simpa [g, hlhs, hstep'] using hmodel

/-- Under the lower smoothness model and the `L⁻¹` gradient-ascent step, the
objective values are monotone nondecreasing. -/
theorem gradient_ascent_objective_monotone
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State} {L : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    Monotone (fun n => f (U n)) := by
  have hL_pos : 0 < L := L_pos_of_one_div_six_le hL_min
  have hsmoothModel := smoothModel_of_gradient_ascent_step
    (U := U) (f := f) (grad := grad) (L := L)
    hL_pos hstep hsmoothLower
  have hsmooth :
      ∀ n, (2 * L)⁻¹ * ‖grad (U n)‖ ^ 2 ≤ f (U (n + 1)) - f (U n) :=
    smooth_improvement_of_unit_over_L_quadratic_model hL_pos hsmoothModel
  refine monotone_nat_of_le_succ ?_
  intro n
  have hcoeff_nonneg : 0 ≤ (2 * L)⁻¹ := by positivity
  have hgrad_nonneg : 0 ≤ ‖grad (U n)‖ ^ 2 := sq_nonneg _
  have hnonneg : 0 ≤ (2 * L)⁻¹ * ‖grad (U n)‖ ^ 2 :=
    mul_nonneg hcoeff_nonneg hgrad_nonneg
  have hdiff_nonneg : 0 ≤ f (U (n + 1)) - f (U n) :=
    le_trans hnonneg (hsmooth n)
  exact sub_nonneg.mp hdiff_nonneg

/-- If the initial point lies in the PL region `f(U₀) ≥ 1/6`, then monotonicity
keeps the whole gradient-ascent trajectory in that region. -/
theorem gradient_ascent_objective_lower_bound_of_initial
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State} {L : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf0_min : (1 / 6 : ℝ) ≤ f (U 0))
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    ∀ n, (1 / 6 : ℝ) ≤ f (U n) := by
  have hmono : Monotone (fun n => f (U n)) :=
    gradient_ascent_objective_monotone hL_min hstep hsmoothLower
  intro n
  exact le_trans hf0_min (hmono (Nat.zero_le n))

/-- Combined finite-time complexity and asymptotic convergence for a concrete
Hilbert-space gradient-ascent trajectory.  Compared with
`trajectory_objective_complexity_and_convergence`, this theorem no longer takes
an abstract `gradSq` sequence or a per-iterate smoothness model as inputs:
`gradSq` is concretely `‖grad (U n)‖²`, and the model is derived from the
global lower quadratic bound and the update rule. -/
theorem gradient_ascent_complexity_and_convergence
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hPL :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact trajectory_objective_complexity_and_convergence
    (U := U) (f := f) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
    hL_min hf_le_one hf0_lt_one heps_pos hPL
    (smoothModel_of_gradient_ascent_step
      (L_pos_of_one_div_six_le hL_min) hstep hsmoothLower)

/-- Stronger concrete Hilbert-space gradient-ascent convergence theorem with
an explicit every-iterate geometric bound. -/
theorem gradient_ascent_geometric_complexity_and_convergence
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hPL :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
        Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact trajectory_objective_geometric_complexity_and_convergence
    (U := U) (f := f) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
    hL_min hf_le_one hf0_lt_one heps_pos hPL
    (smoothModel_of_gradient_ascent_step
      (L_pos_of_one_div_six_le hL_min) hstep hsmoothLower)

/-- Strongest packaged concrete gradient-ascent theorem in this file: it
includes both geometric and exponential-form rates, the stopping-time estimate,
and asymptotic convergence. -/
theorem gradient_ascent_rate_complexity_and_convergence
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hPL :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2)
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact trajectory_objective_rate_complexity_and_convergence
    (U := U) (f := f) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
    hL_min hf_le_one hf0_lt_one heps_pos hPL
    (smoothModel_of_gradient_ascent_step
      (L_pos_of_one_div_six_le hL_min) hstep hsmoothLower)

/-- Tail-strengthened concrete Hilbert-space gradient-ascent theorem.  In
addition to geometric and exponential rates, every iterate after the paper
stopping time has objective gap at most `eps`. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hPL :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2)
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
  exact trajectory_objective_tail_rate_complexity_and_convergence
    (U := U) (f := f) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
    hL_min hf_le_one hf0_lt_one heps_pos hPL
    (smoothModel_of_gradient_ascent_step
      (L_pos_of_one_div_six_le hL_min) hstep hsmoothLower)

/-- Tail-strengthened concrete Hilbert-space gradient-ascent theorem in the
closed feasible region `f(U_k) ≤ 1`.  It covers both the nontrivial case
`f(U₀)<1` and the already-optimal case `f(U₀)=1`. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_le_one
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hPL :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2)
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
  exact trajectory_objective_tail_rate_complexity_and_convergence_of_le_one
    (U := U) (f := f) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
    hL_min hf_le_one heps_pos hPL
    (smoothModel_of_gradient_ascent_step
      (L_pos_of_one_div_six_le hL_min) hstep hsmoothLower)

/-- Strongest concrete Hilbert-space gradient-ascent theorem in the closed
feasible region: geometric and exponential gap rates, tail complexity,
explicit optimality-gap convergence, and objective convergence. -/
theorem gradient_ascent_tail_rate_gap_and_convergence_of_le_one
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_le_one : ∀ n, f (U n) ≤ 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hPL :
      ∀ n, (1 / 3 : ℝ) * (1 - f (U n)) ≤ ‖grad (U n)‖ ^ 2)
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
  exact trajectory_objective_tail_rate_gap_and_convergence_of_le_one
    (U := U) (f := f) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
    hL_min hf_le_one heps_pos hPL
    (smoothModel_of_gradient_ascent_step
      (L_pos_of_one_div_six_le hL_min) hstep hsmoothLower)

/-- Concrete Hilbert-space gradient-ascent convergence where the PL inequality
is derived from the commutator-trace scalar formula
`‖grad f(U_k)‖² = 2 f(U_k) (1-f(U_k))`.

Thus the final theorem no longer assumes an abstract PL condition; it only
requires the trajectory to remain in the natural region `1/6 ≤ f(U_k) ≤ 1`
where the scalar formula implies PL. -/
theorem gradient_ascent_complexity_and_convergence_of_two_mul_q_gap
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
      Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact gradient_ascent_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep
    (PL_of_two_mul_q_gap_formula
      (q := fun n => f (U n)) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hf_min hf_le_one hgradSq)
    hsmoothLower

/-- Concrete Hilbert-space gradient-ascent convergence with explicit geometric
rate, where the PL inequality is derived from the scalar formula
`‖grad f(U_k)‖² = 2 f(U_k) (1-f(U_k))`. -/
theorem gradient_ascent_geometric_complexity_and_convergence_of_two_mul_q_gap
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
        Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact gradient_ascent_geometric_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep
    (PL_of_two_mul_q_gap_formula
      (q := fun n => f (U n)) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hf_min hf_le_one hgradSq)
    hsmoothLower

/-- Strongest concrete gradient-ascent theorem with the PL inequality derived
from `‖grad f(U_k)‖² = 2 f(U_k)(1-f(U_k))`: it includes both geometric and
exponential-form rates, the stopping-time estimate, and asymptotic convergence. -/
theorem gradient_ascent_rate_complexity_and_convergence_of_two_mul_q_gap
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
    (hsmoothLower :
      ∀ x d,
        inner ℝ (grad x) d - (L / 2) * ‖d‖ ^ 2 ≤ f (x + d) - f x) :
    (∀ n,
      1 - f (U n) ≤ (1 - (6 * L)⁻¹) ^ n * (1 - f (U 0))) ∧
      (∀ n,
        1 - f (U n) ≤ Real.exp (-((6 * L)⁻¹ * n)) * (1 - f (U 0))) ∧
        1 - f (U ⌈6 * L * Real.log ((1 - f (U 0)) / eps)⌉₊) ≤ eps ∧
          Tendsto (fun n => f (U n)) atTop (𝓝 1) := by
  exact gradient_ascent_rate_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep
    (PL_of_two_mul_q_gap_formula
      (q := fun n => f (U n)) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hf_min hf_le_one hgradSq)
    hsmoothLower

/-- Tail-strengthened concrete gradient-ascent theorem with the PL inequality
derived from `‖grad f(U_k)‖² = 2 f(U_k)(1-f(U_k))`. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_two_mul_q_gap
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (hf0_lt_one : f (U 0) < 1) (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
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
  exact gradient_ascent_tail_rate_complexity_and_convergence
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one hf0_lt_one heps_pos hstep
    (PL_of_two_mul_q_gap_formula
      (q := fun n => f (U n)) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hf_min hf_le_one hgradSq)
    hsmoothLower

/-- Tail-strengthened concrete gradient-ascent theorem with PL derived from
`‖grad f(U_k)‖² = 2 f(U_k)(1-f(U_k))`, including the already-optimal initial
case. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_two_mul_q_gap_of_le_one
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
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
  exact gradient_ascent_tail_rate_complexity_and_convergence_of_le_one
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one heps_pos hstep
    (PL_of_two_mul_q_gap_formula
      (q := fun n => f (U n)) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hf_min hf_le_one hgradSq)
    hsmoothLower

/-- Tail-strengthened concrete gradient-ascent theorem with PL derived from
`‖grad f(U_k)‖² = 2 f(U_k)(1-f(U_k))`, where the lower PL-region condition is
only assumed at the initial point.  Monotonicity of the gradient-ascent
trajectory proves the region condition for all later iterates. -/
theorem gradient_ascent_tail_rate_complexity_and_convergence_of_two_mul_q_gap_of_initial
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf0_min : (1 / 6 : ℝ) ≤ f (U 0))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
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
  have hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n) :=
    gradient_ascent_objective_lower_bound_of_initial
      hL_min hf0_min hstep hsmoothLower
  exact gradient_ascent_tail_rate_complexity_and_convergence_of_two_mul_q_gap_of_le_one
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_min hf_le_one heps_pos hstep hgradSq hsmoothLower

/-- Strongest concrete gradient-ascent theorem with PL derived from
`‖grad f(U_k)‖² = 2 f(U_k)(1-f(U_k))`, where the lower PL-region condition is
required only initially.  The conclusion includes the geometric and exponential
gap rates, the tail finite-time guarantee, explicit convergence of the
optimality gap to zero, and objective convergence to `1`. -/
theorem gradient_ascent_tail_rate_gap_and_convergence_of_two_mul_q_gap_of_initial
    {State : Type*} [NormedAddCommGroup State] [InnerProductSpace ℝ State]
    {U : ℕ → State} {f : State → ℝ} {grad : State → State}
    {L eps : ℝ}
    (hL_min : (1 / 6 : ℝ) ≤ L)
    (hf0_min : (1 / 6 : ℝ) ≤ f (U 0))
    (hf_le_one : ∀ n, f (U n) ≤ 1)
    (heps_pos : 0 < eps)
    (hstep : ∀ n, U (n + 1) = U n + L⁻¹ • grad (U n))
    (hgradSq :
      ∀ n, ‖grad (U n)‖ ^ 2 = 2 * f (U n) * (1 - f (U n)))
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
  have hf_min : ∀ n, (1 / 6 : ℝ) ≤ f (U n) :=
    gradient_ascent_objective_lower_bound_of_initial
      hL_min hf0_min hstep hsmoothLower
  exact gradient_ascent_tail_rate_gap_and_convergence_of_le_one
    (U := U) (f := f) (grad := grad) (L := L) (eps := eps)
    hL_min hf_le_one heps_pos hstep
    (PL_of_two_mul_q_gap_formula
      (q := fun n => f (U n)) (gradSq := fun n => ‖grad (U n)‖ ^ 2)
      hf_min hf_le_one hgradSq)
    hsmoothLower

end MathlibProject.GlobalOptimality
