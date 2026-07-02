/-
Copyright (c) 2026 Chenyi Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chenyi Li
-/

import MathlibProject.GlobalOptimality.GroverInvariantPlane

/-!
# Zero-step algebra for the five-factor retraction

This file formalizes the minimal Target 4 requested in
`FormalizationTargets.md`: the five-factor retraction reduces to the
identity at zero step.  It includes both the reusable algebraic cancellation
form and a concrete version where the five update factors are actual
Banach-algebra exponentials whose scalar coefficients vanish at zero.
-/

noncomputable section

namespace MathlibProject.GlobalOptimality

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]

/-- The five-factor product acting on a base operator `U`. -/
def fiveFactorProduct
    (A₁ B₁ A₂ B₂ A₃ U : E →L[ℂ] E) : E →L[ℂ] E :=
  (((((A₁.comp B₁).comp A₂).comp B₂).comp A₃).comp U)

/-- The composition-style definition of the five-factor product agrees with
the Banach-algebra multiplication on endomorphisms.  This lets calculus lemmas
for products apply directly to the retraction update. -/
lemma fiveFactorProduct_eq_mul
    (A₁ B₁ A₂ B₂ A₃ U : E →L[ℂ] E) :
    fiveFactorProduct A₁ B₁ A₂ B₂ A₃ U =
      A₁ * B₁ * A₂ * B₂ * A₃ * U := by
  ext x
  rfl

/-- The zero-step condition in its simplest form: if all five update factors
are identity, the product is the original operator. -/
theorem fiveFactorProduct_identity
    (U : E →L[ℂ] E) :
    fiveFactorProduct
      (ContinuousLinearMap.id ℂ E) (ContinuousLinearMap.id ℂ E)
      (ContinuousLinearMap.id ℂ E) (ContinuousLinearMap.id ℂ E)
      (ContinuousLinearMap.id ℂ E) U = U := by
  ext x
  rfl

/-- If the five update factors multiply to the identity, then the retraction
product leaves the base operator unchanged. -/
theorem fiveFactorProduct_of_update_identity
    {A₁ B₁ A₂ B₂ A₃ U : E →L[ℂ] E}
    (hupdate :
      ((((A₁.comp B₁).comp A₂).comp B₂).comp A₃) =
        ContinuousLinearMap.id ℂ E) :
    fiveFactorProduct A₁ B₁ A₂ B₂ A₃ U = U := by
  unfold fiveFactorProduct
  rw [hupdate]
  ext x
  rfl

/-- A parameterized five-factor product, for statements such as
`R_U(0)=U`. -/
def fiveFactorProductAt
    (A₁ B₁ A₂ B₂ A₃ : ℝ → E →L[ℂ] E) (U : E →L[ℂ] E) (t : ℝ) :
    E →L[ℂ] E :=
  fiveFactorProduct (A₁ t) (B₁ t) (A₂ t) (B₂ t) (A₃ t) U

/-- Parameterized zero-step condition: if the update factors multiply to the
identity at `t = 0`, then the retraction returns the base operator at
`t = 0`. -/
theorem fiveFactorProductAt_zero_of_update_identity
    {A₁ B₁ A₂ B₂ A₃ : ℝ → E →L[ℂ] E} {U : E →L[ℂ] E}
    (hupdate :
      ((((A₁ 0).comp (B₁ 0)).comp (A₂ 0)).comp (B₂ 0)).comp (A₃ 0) =
        ContinuousLinearMap.id ℂ E) :
    fiveFactorProductAt A₁ B₁ A₂ B₂ A₃ U 0 = U :=
  fiveFactorProduct_of_update_identity hupdate

/-- Zero-step condition with nontrivial `H`-phase cancellation and identity
`ψ₀`-phase factors.  This is the algebraic core of
`γ(0; x, y) = I`/`R_U(0) = U`. -/
theorem fiveFactorProduct_zero_of_phase_cancellation
    {A₁ A₂ A₃ U : E →L[ℂ] E}
    (hHphase :
      ((A₁.comp A₂).comp A₃) = ContinuousLinearMap.id ℂ E) :
    fiveFactorProduct
      A₁ (ContinuousLinearMap.id ℂ E)
      A₂ (ContinuousLinearMap.id ℂ E)
      A₃ U = U := by
  exact fiveFactorProduct_of_update_identity (by
    rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id, hHphase])

/-- A version stated for the update product itself, without the final base
operator `U`. -/
theorem fiveFactorUpdate_zero_of_phase_cancellation
    {A₁ A₂ A₃ : E →L[ℂ] E}
    (hHphase :
      ((A₁.comp A₂).comp A₃) = ContinuousLinearMap.id ℂ E) :
    ((((A₁.comp (ContinuousLinearMap.id ℂ E)).comp A₂).comp
        (ContinuousLinearMap.id ℂ E)).comp A₃) =
      ContinuousLinearMap.id ℂ E := by
  rw [ContinuousLinearMap.comp_id, ContinuousLinearMap.comp_id, hHphase]

/-- First-order product rule for the five update factors at a point where all
five factors are identity.  This is the calculus skeleton behind the paper's
condition `γ'(0;x,y)=xX₀+yY₀`: after the individual factor derivatives are
identified, the derivative of the full update is their sum. -/
theorem fiveFactorUpdate_hasDerivAt_of_identity_factors
    {A₁ B₁ A₂ B₂ A₃ : ℝ → E →L[ℂ] E}
    {A₁' B₁' A₂' B₂' A₃' : E →L[ℂ] E}
    (hA₁ : HasDerivAt A₁ A₁' 0) (hB₁ : HasDerivAt B₁ B₁' 0)
    (hA₂ : HasDerivAt A₂ A₂' 0) (hB₂ : HasDerivAt B₂ B₂' 0)
    (hA₃ : HasDerivAt A₃ A₃' 0)
    (hA₁0 : A₁ 0 = 1) (hB₁0 : B₁ 0 = 1) (hA₂0 : A₂ 0 = 1)
    (hB₂0 : B₂ 0 = 1) (hA₃0 : A₃ 0 = 1) :
    HasDerivAt (A₁ * B₁ * A₂ * B₂ * A₃)
      (A₁' + B₁' + A₂' + B₂' + A₃') 0 := by
  have hA₁B₁ : HasDerivAt (A₁ * B₁) (A₁' + B₁') 0 := by
    simpa [hA₁0, hB₁0] using hA₁.mul hB₁
  have hA₁B₁A₂ : HasDerivAt (A₁ * B₁ * A₂) (A₁' + B₁' + A₂') 0 := by
    simpa [hA₁0, hB₁0, hA₂0, add_assoc] using hA₁B₁.mul hA₂
  have hA₁B₁A₂B₂ :
      HasDerivAt (A₁ * B₁ * A₂ * B₂) (A₁' + B₁' + A₂' + B₂') 0 := by
    simpa [hA₁0, hB₁0, hA₂0, hB₂0, add_assoc] using hA₁B₁A₂.mul hB₂
  simpa [hA₁0, hB₁0, hA₂0, hB₂0, hA₃0, add_assoc] using hA₁B₁A₂B₂.mul hA₃

/-- First-order product rule for the full five-factor retraction at an
identity update.  The derivative of the update is right-multiplied by the base
operator `U`, as expected for `R_U(t)=γ(t)U`. -/
theorem fiveFactorProductAt_hasDerivAt_of_identity_factors
    {A₁ B₁ A₂ B₂ A₃ : ℝ → E →L[ℂ] E}
    {A₁' B₁' A₂' B₂' A₃' U : E →L[ℂ] E}
    (hA₁ : HasDerivAt A₁ A₁' 0) (hB₁ : HasDerivAt B₁ B₁' 0)
    (hA₂ : HasDerivAt A₂ A₂' 0) (hB₂ : HasDerivAt B₂ B₂' 0)
    (hA₃ : HasDerivAt A₃ A₃' 0)
    (hA₁0 : A₁ 0 = 1) (hB₁0 : B₁ 0 = 1) (hA₂0 : A₂ 0 = 1)
    (hB₂0 : B₂ 0 = 1) (hA₃0 : A₃ 0 = 1) :
    HasDerivAt (fun t => fiveFactorProductAt A₁ B₁ A₂ B₂ A₃ U t)
      ((A₁' + B₁' + A₂' + B₂' + A₃') * U) 0 := by
  have hupdate :
      HasDerivAt (A₁ * B₁ * A₂ * B₂ * A₃)
        (A₁' + B₁' + A₂' + B₂' + A₃') 0 :=
    fiveFactorUpdate_hasDerivAt_of_identity_factors
      hA₁ hB₁ hA₂ hB₂ hA₃ hA₁0 hB₁0 hA₂0 hB₂0 hA₃0
  have hbase :
      HasDerivAt (fun t => A₁ t * B₁ t * A₂ t * B₂ t * A₃ t * U)
        ((A₁' + B₁' + A₂' + B₂' + A₃') * U) 0 := by
    exact hupdate.mul_const U
  simpa [fiveFactorProductAt, fiveFactorProduct_eq_mul] using hbase

section ActualExponentialZeroStep

variable [CompleteSpace E]

/-- The concrete five-factor exponential retraction used by the paper's
zero-step statement.  The five scalar coefficient functions are kept abstract,
but the update factors are the actual Banach-algebra exponentials. -/
def fiveFactorExponentialProductAt
    (H Ψ U : E →L[ℂ] E) (a₁ b₁ a₂ b₂ a₃ : ℝ → ℂ) (t : ℝ) :
    E →L[ℂ] E :=
  fiveFactorProduct
    (NormedSpace.exp ((a₁ t) • H))
    (NormedSpace.exp ((b₁ t) • Ψ))
    (NormedSpace.exp ((a₂ t) • H))
    (NormedSpace.exp ((b₂ t) • Ψ))
    (NormedSpace.exp ((a₃ t) • H))
    U

/-- Actual exponential zero-step theorem: if all five scalar coefficients vanish
at `t = 0`, then the five-factor exponential retraction returns the base
operator exactly.  This removes the previous abstraction that the update factors
are merely assumed to be identities. -/
theorem fiveFactorExponentialProductAt_zero
    (H Ψ U : E →L[ℂ] E) {a₁ b₁ a₂ b₂ a₃ : ℝ → ℂ}
    (ha₁ : a₁ 0 = 0) (hb₁ : b₁ 0 = 0) (ha₂ : a₂ 0 = 0)
    (hb₂ : b₂ 0 = 0) (ha₃ : a₃ 0 = 0) :
    fiveFactorExponentialProductAt H Ψ U a₁ b₁ a₂ b₂ a₃ 0 = U := by
  unfold fiveFactorExponentialProductAt
  rw [ha₁, hb₁, ha₂, hb₂, ha₃]
  ext x
  simp [fiveFactorProduct, NormedSpace.exp_zero]

/-- The common case where each scalar coefficient is literally the zero
function. -/
theorem fiveFactorExponentialProductAt_zero_coefficients
    (H Ψ U : E →L[ℂ] E) :
    fiveFactorExponentialProductAt H Ψ U
      (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) (fun _ => 0) 0 = U := by
  exact fiveFactorExponentialProductAt_zero H Ψ U rfl rfl rfl rfl rfl

/-- A single real-parameter exponential factor has the expected derivative at
zero.  If `a(0)=0`, then
`d/dt exp(a(t) X)|₀ = a'(0) X`.

This is the reusable calculus input for differentiating the five-factor
retraction once the scalar coefficient functions have been identified. -/
theorem realScalar_exponential_hasDerivAt_zero
    (X : E →L[ℂ] E) {a : ℝ → ℝ} {a' : ℝ}
    (ha : HasDerivAt a a' 0) (ha0 : a 0 = 0) :
    HasDerivAt (fun t : ℝ => NormedSpace.exp ((a t) • X)) (a' • X) 0 := by
  have hexpF :
      HasFDerivAt (fun u : ℝ => NormedSpace.exp (u • X))
        (ContinuousLinearMap.toSpanSingleton ℝ (NormedSpace.exp ((a 0) • X) * X)) (a 0) := by
    rw [ha0]
    exact (hasDerivAt_exp_smul_const X (0 : ℝ)).hasFDerivAt
  have hcomp := hexpF.comp_hasDerivAt 0 ha
  simpa [Function.comp_def, ha0, NormedSpace.exp_zero,
    ContinuousLinearMap.toSpanSingleton] using hcomp

/-- A real-coefficient version of the five-factor exponential product.  The
directions are left abstract so this can model either the paper's `H/ψ₀`
directions or a later skew-Hermitian tangent basis after multiplying by `i`. -/
def fiveFactorRealExponentialProductAt
    (X₁ Y₁ X₂ Y₂ X₃ U : E →L[ℂ] E) (a₁ b₁ a₂ b₂ a₃ : ℝ → ℝ) (t : ℝ) :
    E →L[ℂ] E :=
  fiveFactorProduct
    (NormedSpace.exp ((a₁ t) • X₁))
    (NormedSpace.exp ((b₁ t) • Y₁))
    (NormedSpace.exp ((a₂ t) • X₂))
    (NormedSpace.exp ((b₂ t) • Y₂))
    (NormedSpace.exp ((a₃ t) • X₃))
    U

/-- Derivative of the real-coefficient five-factor exponential product at zero.
At an identity update, the product derivative is the sum of the five individual
exponential derivatives, right-multiplied by the base operator `U`. -/
theorem fiveFactorRealExponentialProductAt_hasDerivAt_zero
    (X₁ Y₁ X₂ Y₂ X₃ U : E →L[ℂ] E)
    {a₁ b₁ a₂ b₂ a₃ : ℝ → ℝ} {a₁' b₁' a₂' b₂' a₃' : ℝ}
    (ha₁ : HasDerivAt a₁ a₁' 0) (hb₁ : HasDerivAt b₁ b₁' 0)
    (ha₂ : HasDerivAt a₂ a₂' 0) (hb₂ : HasDerivAt b₂ b₂' 0)
    (ha₃ : HasDerivAt a₃ a₃' 0)
    (ha₁0 : a₁ 0 = 0) (hb₁0 : b₁ 0 = 0) (ha₂0 : a₂ 0 = 0)
    (hb₂0 : b₂ 0 = 0) (ha₃0 : a₃ 0 = 0) :
    HasDerivAt
      (fun t => fiveFactorRealExponentialProductAt X₁ Y₁ X₂ Y₂ X₃ U a₁ b₁ a₂ b₂ a₃ t)
      ((a₁' • X₁ + b₁' • Y₁ + a₂' • X₂ + b₂' • Y₂ + a₃' • X₃) * U) 0 := by
  unfold fiveFactorRealExponentialProductAt
  refine fiveFactorProductAt_hasDerivAt_of_identity_factors
    (A₁ := fun t => NormedSpace.exp ((a₁ t) • X₁))
    (B₁ := fun t => NormedSpace.exp ((b₁ t) • Y₁))
    (A₂ := fun t => NormedSpace.exp ((a₂ t) • X₂))
    (B₂ := fun t => NormedSpace.exp ((b₂ t) • Y₂))
    (A₃ := fun t => NormedSpace.exp ((a₃ t) • X₃))
    (A₁' := a₁' • X₁) (B₁' := b₁' • Y₁) (A₂' := a₂' • X₂)
    (B₂' := b₂' • Y₂) (A₃' := a₃' • X₃) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact realScalar_exponential_hasDerivAt_zero X₁ ha₁ ha₁0
  · exact realScalar_exponential_hasDerivAt_zero Y₁ hb₁ hb₁0
  · exact realScalar_exponential_hasDerivAt_zero X₂ ha₂ ha₂0
  · exact realScalar_exponential_hasDerivAt_zero Y₂ hb₂ hb₂0
  · exact realScalar_exponential_hasDerivAt_zero X₃ ha₃ ha₃0
  · simp [ha₁0, NormedSpace.exp_zero]
  · simp [hb₁0, NormedSpace.exp_zero]
  · simp [ha₂0, NormedSpace.exp_zero]
  · simp [hb₂0, NormedSpace.exp_zero]
  · simp [ha₃0, NormedSpace.exp_zero]

/-- Paper-shaped real-coefficient specialization of the previous theorem:
for a five-factor product in the directions `H, Ψ, H, Ψ, H`, the derivative at
zero groups into the `H` and `Ψ` directions. -/
theorem fiveFactorRealExponentialProductAt_HPsi_hasDerivAt_zero
    (H Ψ U : E →L[ℂ] E)
    {a₁ b₁ a₂ b₂ a₃ : ℝ → ℝ} {a₁' b₁' a₂' b₂' a₃' : ℝ}
    (ha₁ : HasDerivAt a₁ a₁' 0) (hb₁ : HasDerivAt b₁ b₁' 0)
    (ha₂ : HasDerivAt a₂ a₂' 0) (hb₂ : HasDerivAt b₂ b₂' 0)
    (ha₃ : HasDerivAt a₃ a₃' 0)
    (ha₁0 : a₁ 0 = 0) (hb₁0 : b₁ 0 = 0) (ha₂0 : a₂ 0 = 0)
    (hb₂0 : b₂ 0 = 0) (ha₃0 : a₃ 0 = 0) :
    HasDerivAt
      (fun t => fiveFactorRealExponentialProductAt H Ψ H Ψ H U a₁ b₁ a₂ b₂ a₃ t)
      (((a₁' + a₂' + a₃') • H + (b₁' + b₂') • Ψ) * U) 0 := by
  have h := fiveFactorRealExponentialProductAt_hasDerivAt_zero H Ψ H Ψ H U
    ha₁ hb₁ ha₂ hb₂ ha₃ ha₁0 hb₁0 ha₂0 hb₂0 ha₃0
  convert h using 1
  · rw [add_smul, add_smul, add_smul]
    abel_nf

/-- Same paper-shaped derivative theorem, with the scalar derivative sums
already identified as the target coefficients `x` and `y`. -/
theorem fiveFactorRealExponentialProductAt_HPsi_hasDerivAt_zero_of_deriv_sums
    (H Ψ U : E →L[ℂ] E) {x y : ℝ}
    {a₁ b₁ a₂ b₂ a₃ : ℝ → ℝ} {a₁' b₁' a₂' b₂' a₃' : ℝ}
    (ha₁ : HasDerivAt a₁ a₁' 0) (hb₁ : HasDerivAt b₁ b₁' 0)
    (ha₂ : HasDerivAt a₂ a₂' 0) (hb₂ : HasDerivAt b₂ b₂' 0)
    (ha₃ : HasDerivAt a₃ a₃' 0)
    (ha₁0 : a₁ 0 = 0) (hb₁0 : b₁ 0 = 0) (ha₂0 : a₂ 0 = 0)
    (hb₂0 : b₂ 0 = 0) (ha₃0 : a₃ 0 = 0)
    (hHsum : a₁' + a₂' + a₃' = x) (hΨsum : b₁' + b₂' = y) :
    HasDerivAt
      (fun t => fiveFactorRealExponentialProductAt H Ψ H Ψ H U a₁ b₁ a₂ b₂ a₃ t)
      ((x • H + y • Ψ) * U) 0 := by
  have h := fiveFactorRealExponentialProductAt_HPsi_hasDerivAt_zero H Ψ U
    ha₁ hb₁ ha₂ hb₂ ha₃ ha₁0 hb₁0 ha₂0 hb₂0 ha₃0
  convert h using 1
  rw [hHsum, hΨsum]

/-- A concrete linear-parameter realization of an arbitrary direction
`x • H + y • Ψ` in the paper-shaped five-factor product.

This is not meant to encode the paper's preferred coefficient choice; rather,
it proves that the formalized derivative mechanism is strong enough to realize
any prescribed first-order direction in the `H/Ψ` plane using actual
exponential factors. -/
theorem fiveFactorRealExponentialProductAt_HPsi_linear_hasDerivAt_zero
    (H Ψ U : E →L[ℂ] E) (x y : ℝ) :
    HasDerivAt
      (fun t =>
        fiveFactorRealExponentialProductAt H Ψ H Ψ H U
          (fun _ => 0) (fun t => y * t) (fun _ => 0) (fun _ => 0)
          (fun t => x * t) t)
      ((x • H + y • Ψ) * U) 0 := by
  refine fiveFactorRealExponentialProductAt_HPsi_hasDerivAt_zero_of_deriv_sums
    (H := H) (Ψ := Ψ) (U := U) (x := x) (y := y)
    (a₁ := fun _ => 0) (b₁ := fun t => y * t) (a₂ := fun _ => 0)
    (b₂ := fun _ => 0) (a₃ := fun t => x * t)
    (a₁' := 0) (b₁' := y) (a₂' := 0) (b₂' := 0) (a₃' := x)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  · simpa using (hasDerivAt_id (x := (0 : ℝ))).const_mul y
  · simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  · simpa using (hasDerivAt_const (x := (0 : ℝ)) (c := (0 : ℝ)))
  · simpa using (hasDerivAt_id (x := (0 : ℝ))).const_mul x
  · simp
  · simp
  · simp
  · simp
  · simp
  · ring
  · ring

end ActualExponentialZeroStep

end MathlibProject.GlobalOptimality
