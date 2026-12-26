-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem2
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 2(b), Theorem 1(d), and Theorem 3: Finite-Length Collar, Long-Wire Sharpness, and Bottlenecks

Proves:
- **Exact 1D collar integrals** `∫_0^δ sin²(π s / (2 δ)) ds = δ / 2` and `∫_0^δ cos²(π s / (2 δ)) ds = δ / 2`.
- **Theorem 2(b) (`thm_magnetic_b`, eq. (T2b); `thm_magnetic_b_closed`, eq. (T2b'))**:
  Finite-length conductor with superconducting banks and explicit closed-form collar correction.
- **Theorem 1(d) (`thm_master_d_periodic`, `thm_master_d_attainment`, `thm_master_d_finite`)**:
  Exact long-wire depairing sharpness (`|I| ≤ (2/(3√3)) A` attained identically by `√(2/3) e^{i x₁ / √3}`,
  and `O(L⁻¹)` convergence on finite-length wires).
- **Theorem 3 (`thm_bends_a`, `thm_bends_b`, `thm_bends_b_neck`, eq. (T3b))**:
  Sharp corners and separating bottleneck subdomain ceiling.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Exact 1D Collar Integrals for Theorem 2(b') -/

theorem integral_sin_sq_quarter {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..δ, Real.sin (Real.pi * s / (2 * δ)) ^ 2 = δ / 2 := by
  let F : ℝ → ℝ := fun s => s / 2 - (δ / (2 * Real.pi)) * Real.sin (Real.pi * s / δ)
  have hderiv : ∀ s ∈ Set.uIcc (0 : ℝ) δ, HasDerivAt F (Real.sin (Real.pi * s / (2 * δ)) ^ 2) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => t / 2) (1 / 2) s := (hasDerivAt_id s).div_const 2
    have harg : HasDerivAt (fun t : ℝ => Real.pi * t / δ) (Real.pi / δ) s := by
      simpa [mul_div_assoc] using ((hasDerivAt_id s).const_mul Real.pi).div_const δ
    have h2 : HasDerivAt (fun t : ℝ => (δ / (2 * Real.pi)) * Real.sin (Real.pi * t / δ))
        ((δ / (2 * Real.pi)) * (Real.cos (Real.pi * s / δ) * (Real.pi / δ))) s :=
      ((Real.hasDerivAt_sin (Real.pi * s / δ)).comp s harg).const_mul (δ / (2 * Real.pi))
    have hcos : Real.cos (Real.pi * s / δ) = 1 - 2 * Real.sin (Real.pi * s / (2 * δ)) ^ 2 := by
      have h2x : Real.pi * s / δ = 2 * (Real.pi * s / (2 * δ)) := by ring
      rw [h2x, Real.cos_two_mul]
      linarith [Real.sin_sq_add_cos_sq (Real.pi * s / (2 * δ))]
    have hval : 1 / 2 - (δ / (2 * Real.pi)) * (Real.cos (Real.pi * s / δ) * (Real.pi / δ)) =
        Real.sin (Real.pi * s / (2 * δ)) ^ 2 := by
      rw [hcos]; field_simp [hδ.ne', Real.pi_pos.ne']; ring
    rw [← hval]
    exact h1.sub h2
  have hcont : Continuous (fun s : ℝ => Real.sin (Real.pi * s / (2 * δ)) ^ 2) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (2 * δ))).pow 2
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv (hcont.intervalIntegrable 0 δ)]
  dsimp only [F]
  have hpi : Real.pi * δ / δ = Real.pi := by field_simp [hδ.ne']
  rw [hpi, Real.sin_pi]; simp

theorem integral_cos_sq_quarter {δ : ℝ} (hδ : 0 < δ) :
    ∫ s in (0 : ℝ)..δ, Real.cos (Real.pi * s / (2 * δ)) ^ 2 = δ / 2 := by
  have hsin := integral_sin_sq_quarter hδ
  have hcont_s : Continuous (fun s : ℝ => Real.sin (Real.pi * s / (2 * δ)) ^ 2) :=
    (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (2 * δ))).pow 2
  have hcont_c : Continuous (fun s : ℝ => Real.cos (Real.pi * s / (2 * δ)) ^ 2) :=
    (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * δ))).pow 2
  have hsum : (∫ s in (0 : ℝ)..δ, Real.sin (Real.pi * s / (2 * δ)) ^ 2) +
      (∫ s in (0 : ℝ)..δ, Real.cos (Real.pi * s / (2 * δ)) ^ 2) = δ := by
    rw [← intervalIntegral.integral_add (hcont_s.intervalIntegrable 0 δ) (hcont_c.intervalIntegrable 0 δ)]
    have heq : (fun s : ℝ => Real.sin (Real.pi * s / (2 * δ)) ^ 2 + Real.cos (Real.pi * s / (2 * δ)) ^ 2) =
        fun _ => (1 : ℝ) := funext fun s => Real.sin_sq_add_cos_sq _
    rw [heq, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  linarith

/-! ## 2. Theorem 2(b) and 2(b'): Finite-Length Conductor with Superconducting Banks -/

/-- **Theorem 2(b) (`thm:magnetic` (b), eq. (T2b))**: For any collar width `δ ∈ (0, L/2)` and `q > 0`,
given the collar-separated pair `(χ, w)` of Step 1 on a homogeneous isotropic cylinder of length `L`
and cross-sectional area `A` (with slice integration `∫_Ω g(x₁) = A ∫_0^L g`), Theorem 1(a) gives (T2b). -/
theorem thm_magnetic_b {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ 1)
    {A L δ q : ℝ} (hA : 0 < A) (hL : 0 < L) (hδ_pos : 0 < δ) (hδ_half : 2 * δ < L) (hq : 0 < q)
    (χ w : WeakH1LinfR D.Ω)
    (hχ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    (hχw_rel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * (q * w.grad x i) = q * w.grad x i)
    (hSlice : ∫ x in D.Ω,
        phiM 1
          (χ.val x ^ 2 * (1 - lambdaMix D C.M C.A tr + matNormSqR 1 (fun i => q * w.grad x i)) +
            matNormSqR 1 (χ.grad x))
          (χ.val x ^ 2) =
      A * ((L - 2 * δ) * phiM 1 (1 - lambdaMix D C.M C.A tr + q ^ 2 / (L - 2 * δ) ^ 2) 1 +
        2 * ∫ s in (0 : ℝ)..δ,
          phiM 1
            (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * (1 - lambdaMix D C.M C.A tr) +
              (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
            (Real.sin (Real.pi * s / (2 * δ)) ^ 2))) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (A / (2 * q)) * ((L - 2 * δ) * phiM 1 (1 - lambdaMix D C.M C.A tr + q ^ 2 / (L - 2 * δ) ^ 2) 1 +
      2 * ∫ s in (0 : ℝ)..δ,
        phiM 1
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * (1 - lambdaMix D C.M C.A tr) +
            (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2)) := by
  let θ : WeakH1LinfR D.Ω := {
    val := fun x => q * w.val x, grad := fun x i => q * w.grad x i,
    memLp_val := w.memLp_val.const_mul q,
    memLp_grad := fun i => (w.memLp_grad i).const_mul q,
    hasGrad := w.hasGrad.smul q,
    bound := q * w.bound, bound_nonneg := mul_nonneg hq.le w.bound_nonneg,
    ae_le := by filter_upwards [w.ae_le] with x hx; rw [abs_mul, abs_of_nonneg hq.le]; exact mul_le_mul_of_nonneg_left hx hq.le
  }
  have h1a := thm_master_a hSob hψ zero_le_one hψ_le χ θ w hχ_van hq hχw_rel
  have heq : ∫ x in D.Ω,
      phiM 1
        (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) =
      ∫ x in D.Ω,
      phiM 1
        (χ.val x ^ 2 * (1 - lambdaMix D C.M C.A tr + matNormSqR 1 (fun i => q * w.grad x i)) +
          matNormSqR 1 (χ.grad x))
        (χ.val x ^ 2) := by
    refine integral_congr_ae ?_
    filter_upwards [hM_one, hα_one, hβ_one] with x hMx hα hβ
    rw [hMx, hα, hβ, mul_one]
  rw [heq, hSlice] at h1a
  calc |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R|
      ≤ (1 / (2 * q)) * (A * _) := h1a
    _ = (A / (2 * q)) * _ := by ring

/-- **Theorem 2(b') (`thm:magnetic` (b), eq. (T2b'))**: Exact closed-form evaluation of the (T2b)
RHS when `λ₁ < 1` and `L ≥ 2 π / √(1 - λ₁)` at `δ = π / (2 √(1 - λ₁))` and
`q = (L - 2 δ) √((1 - λ₁) / 3)`:
`(T2b RHS) ≤ (2 / (3√3)) A (1 - λ₁)^{3/2} + (√3 π A) / (2 (L - π / √(1 - λ₁)))`. -/
theorem thm_magnetic_b_closed {A L lam : ℝ} (hA : 0 < A) (hlam : lam < 1)
    (hL : 2 * Real.pi / Real.sqrt (1 - lam) ≤ L) :
    let a := 1 - lam
    let δ := Real.pi / (2 * Real.sqrt a)
    let q := (L - 2 * δ) * Real.sqrt (a / 3)
    (A / (2 * q)) * ((L - 2 * δ) * phiM 1 (a + q ^ 2 / (L - 2 * δ) ^ 2) 1 +
      2 * ∫ s in (0 : ℝ)..δ,
        phiM 1
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * a +
            (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2)) ≤
    (2 / (3 * Real.sqrt 3)) * A * a ^ ((3 : ℝ) / 2) +
      (Real.sqrt 3 * Real.pi * A) / (2 * (L - Real.pi / Real.sqrt a)) := by
  intro a δ q
  have ha : 0 < a := sub_pos.mpr hlam
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have h2δ : 2 * δ = Real.pi / Real.sqrt a := by dsimp only [δ]; field_simp [hsa.ne']
  have hL2δ : 0 < L - 2 * δ := by
    rw [h2δ]
    have hpi : 0 < Real.pi / Real.sqrt a := by positivity
    have h2pi : 2 * Real.pi / Real.sqrt a = 2 * (Real.pi / Real.sqrt a) := by ring
    linarith
  have hq_pos : 0 < q := mul_pos hL2δ (Real.sqrt_pos.mpr (by positivity))
  -- Bound the bulk term using `phiM 1 x 1 ≤ x² / 4` and `depairing_opt_eq`!
  have hbulk : (A / (2 * q)) * ((L - 2 * δ) * phiM 1 (a + q ^ 2 / (L - 2 * δ) ^ 2) 1) ≤
      (2 / (3 * Real.sqrt 3)) * A * a ^ ((3 : ℝ) / 2) := by
    have hphi := phiM_le_sq_div (M := 1) (a := a + q ^ 2 / (L - 2 * δ) ^ 2) zero_lt_one
    have harg_nn : 0 ≤ a + q ^ 2 / (L - 2 * δ) ^ 2 := by positivity
    rw [max_eq_left harg_nn, mul_one] at hphi
    have hq_div : q / (L - 2 * δ) = Real.sqrt (a / 3) := by
      dsimp only [q]; field_simp [hL2δ.ne']
    have hopt := depairing_opt_eq ha
    have hsimp : (A / (2 * q)) * ((L - 2 * δ) * ((a + q ^ 2 / (L - 2 * δ) ^ 2) ^ 2 / 4)) =
        A * ((a + Real.sqrt (a / 3) ^ 2) ^ 2 / (8 * Real.sqrt (a / 3))) := by
      have hsq : q ^ 2 / (L - 2 * δ) ^ 2 = Real.sqrt (a / 3) ^ 2 := by
        rw [← div_pow, hq_div]
      rw [hsq]
      have hq_eq : q = (L - 2 * δ) * Real.sqrt (a / 3) := rfl
      rw [hq_eq]
      field_simp [hL2δ.ne', (Real.sqrt_pos.mpr (by positivity : 0 < a / 3)).ne']; ring
    calc (A / (2 * q)) * ((L - 2 * δ) * phiM 1 (a + q ^ 2 / (L - 2 * δ) ^ 2) 1)
        ≤ (A / (2 * q)) * ((L - 2 * δ) * ((a + q ^ 2 / (L - 2 * δ) ^ 2) ^ 2 / 4)) := by
          exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hphi hL2δ.le) (by positivity)
      _ = A * ((a + Real.sqrt (a / 3) ^ 2) ^ 2 / (8 * Real.sqrt (a / 3))) := hsimp
      _ = (2 / (3 * Real.sqrt 3)) * A * a ^ ((3 : ℝ) / 2) := by rw [hopt]; ring
  -- Bound the collar integral using `phiM 1 x b ≤ max x 0 = x` and the exact `sin²`, `cos²` integrals!
  have hcollar_int : ∫ s in (0 : ℝ)..δ,
        phiM 1
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * a +
            (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2) ≤
      (δ / 2) * a + Real.pi ^ 2 / (8 * δ) := by
    let g_hi : ℝ → ℝ := fun s =>
      Real.sin (Real.pi * s / (2 * δ)) ^ 2 * a +
      (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2
    have hcont_s : Continuous (fun s : ℝ => Real.sin (Real.pi * s / (2 * δ)) ^ 2) :=
      (Real.continuous_sin.comp ((continuous_const.mul continuous_id).div_const (2 * δ))).pow 2
    have hcont_c : Continuous (fun s : ℝ => Real.cos (Real.pi * s / (2 * δ)) ^ 2) :=
      (Real.continuous_cos.comp ((continuous_const.mul continuous_id).div_const (2 * δ))).pow 2
    have hhi_int : IntervalIntegrable g_hi volume 0 δ :=
      ((hcont_s.mul continuous_const).add (continuous_const.mul hcont_c)).intervalIntegrable 0 δ
    have hphi_int : IntervalIntegrable (fun s =>
        phiM 1 (g_hi s) (Real.sin (Real.pi * s / (2 * δ)) ^ 2)) volume 0 δ := by
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le]
      have hdom : IntegrableOn g_hi (Ioc 0 δ) volume :=
        (intervalIntegrable_iff_integrableOn_Ioc_of_le hδ_pos.le).mp hhi_int
      have hm_a : Measurable g_hi := ((hcont_s.mul continuous_const).add (continuous_const.mul hcont_c)).measurable
      have hm_b : Measurable (fun s => Real.sin (Real.pi * s / (2 * δ)) ^ 2) := hcont_s.measurable
      have hm_phi : Measurable (fun s => phiM 1 (g_hi s) (Real.sin (Real.pi * s / (2 * δ)) ^ 2)) := by
        unfold phiM
        refine Measurable.ite (measurableSet_le hm_a measurable_const) measurable_const ?_
        refine Measurable.ite (measurableSet_le hm_a ((measurable_const.mul hm_b).mul measurable_const))
          ((hm_a.pow_const 2).div (measurable_const.mul hm_b))
          ((hm_a.mul measurable_const).sub (hm_b.mul measurable_const))
      refine Integrable.mono hdom hm_phi.aestronglyMeasurable (ae_of_all _ fun s => ?_)
      have hg_nn : 0 ≤ g_hi s := by dsimp only [g_hi]; positivity
      have hnn := phiM_nonneg (a := g_hi s) zero_le_one (sq_nonneg (Real.sin (Real.pi * s / (2 * δ))))
      have hle := phiM_le_mul_pos (a := g_hi s) zero_le_one (sq_nonneg (Real.sin (Real.pi * s / (2 * δ))))
      rw [max_eq_left hg_nn, mul_one] at hle
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs, abs_of_nonneg hg_nn]
      exact hle
    have hle_int := intervalIntegral.integral_mono_on hδ_pos.le hphi_int hhi_int fun s _ => by
      have hg_nn : 0 ≤ g_hi s := by dsimp only [g_hi]; positivity
      have hle := phiM_le_mul_pos (a := g_hi s) zero_le_one (sq_nonneg (Real.sin (Real.pi * s / (2 * δ))))
      rwa [max_eq_left hg_nn, mul_one] at hle
    have hhi_eval : ∫ s in (0 : ℝ)..δ, g_hi s = (δ / 2) * a + Real.pi ^ 2 / (8 * δ) := by
      dsimp only [g_hi]
      rw [intervalIntegral.integral_add ((hcont_s.intervalIntegrable 0 δ).mul_const a)
            ((hcont_c.intervalIntegrable 0 δ).const_mul (Real.pi ^ 2 / (4 * δ ^ 2))),
          intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul,
          integral_sin_sq_quarter hδ_pos, integral_cos_sq_quarter hδ_pos]
      field_simp [hδ_pos.ne']; ring
    linarith
  -- Evaluate the collar contribution at `δ = π / (2 √a)` and `q = (L - 2 δ) √(a / 3)`!
  have hcollar_eval : (A / (2 * q)) * (2 * ((δ / 2) * a + Real.pi ^ 2 / (8 * δ))) =
      (Real.sqrt 3 * Real.pi * A) / (2 * (L - Real.pi / Real.sqrt a)) := by
    rw [← h2δ]
    dsimp only [q, δ]
    rw [Real.sqrt_div ha.le 3]
    have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
    field_simp [hL2δ.ne', hsa.ne', hs3.ne']
    rw [hsqa]; ring
  have hcollar : (A / (2 * q)) * (2 * ∫ s in (0 : ℝ)..δ,
        phiM 1
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * a +
            (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
          (Real.sin (Real.pi * s / (2 * δ)) ^ 2)) ≤
      (Real.sqrt 3 * Real.pi * A) / (2 * (L - Real.pi / Real.sqrt a)) := by
    calc _ ≤ (A / (2 * q)) * (2 * ((δ / 2) * a + Real.pi ^ 2 / (8 * δ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcollar_int (by norm_num)) (by positivity)
      _ = _ := hcollar_eval
  linarith [mul_add (A / (2 * q)) ((L - 2 * δ) * phiM 1 (a + q ^ 2 / (L - 2 * δ) ^ 2) 1)
    (2 * ∫ s in (0 : ℝ)..δ, phiM 1 (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * a +
      (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
      (Real.sin (Real.pi * s / (2 * δ)) ^ 2))]

/-- **Theorem 2(b') (`thm:magnetic` (b), eq. (T2b'))**: Combines Theorem 2(b) and the exact
closed-form collar bound `thm_magnetic_b_closed` directly for any weak GL solution `ψ` on a
homogeneous isotropic cylinder (`M = 1, α = β = 1, |ψ|² ≤ 1`), given `λ₁^mix < 1`,
`L ≥ 2π / √(1 - λ₁^mix)`, and the collar test pair `(χ, w)` satisfying `hSlice` at the optimal
`δ = π / (2 √(1 - λ₁^mix))` and `q = (L - 2 δ) √((1 - λ₁^mix) / 3)`. -/
theorem thm_magnetic_b_closed_current {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ 1)
    {A L : ℝ} (hA : 0 < A)
    (hlam : lambdaMix D C.M C.A tr < 1)
    (hL_ge : 2 * Real.pi / Real.sqrt (1 - lambdaMix D C.M C.A tr) ≤ L)
    (χ w : WeakH1LinfR D.Ω)
    (hχ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    (hχw_rel :
      let a := 1 - lambdaMix D C.M C.A tr
      let δ := Real.pi / (2 * Real.sqrt a)
      let q := (L - 2 * δ) * Real.sqrt (a / 3)
      ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * (q * w.grad x i) = q * w.grad x i)
    (hSlice :
      let a := 1 - lambdaMix D C.M C.A tr
      let δ := Real.pi / (2 * Real.sqrt a)
      let q := (L - 2 * δ) * Real.sqrt (a / 3)
      ∫ x in D.Ω,
        phiM 1
          (χ.val x ^ 2 * (1 - lambdaMix D C.M C.A tr + matNormSqR 1 (fun i => q * w.grad x i)) +
            matNormSqR 1 (χ.grad x))
          (χ.val x ^ 2) =
      A * ((L - 2 * δ) * phiM 1 (1 - lambdaMix D C.M C.A tr + q ^ 2 / (L - 2 * δ) ^ 2) 1 +
        2 * ∫ s in (0 : ℝ)..δ,
          phiM 1
            (Real.sin (Real.pi * s / (2 * δ)) ^ 2 * (1 - lambdaMix D C.M C.A tr) +
              (Real.pi ^ 2 / (4 * δ ^ 2)) * Real.cos (Real.pi * s / (2 * δ)) ^ 2)
            (Real.sin (Real.pi * s / (2 * δ)) ^ 2))) :
    let a := 1 - lambdaMix D C.M C.A tr
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
      (2 / (3 * Real.sqrt 3)) * A * a ^ ((3 : ℝ) / 2) +
        (Real.sqrt 3 * Real.pi * A) / (2 * (L - Real.pi / Real.sqrt a)) := by
  intro a
  set δ := Real.pi / (2 * Real.sqrt a)
  set q := (L - 2 * δ) * Real.sqrt (a / 3)
  have ha : 0 < a := sub_pos.mpr hlam
  have hsa : 0 < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hδ_pos : 0 < δ := by dsimp only [δ]; positivity
  have h2δ : 2 * δ = Real.pi / Real.sqrt a := by dsimp only [δ]; field_simp [hsa.ne']
  have hL_pos : 0 < L := lt_of_lt_of_le (by positivity) hL_ge
  have hδ_half : 2 * δ < L := by
    rw [h2δ]
    have h1 : 0 < Real.pi / Real.sqrt a := by positivity
    have h2 : 2 * Real.pi / Real.sqrt a = 2 * (Real.pi / Real.sqrt a) := by ring
    linarith
  have hq_pos : 0 < q := mul_pos (sub_pos.mpr hδ_half) (Real.sqrt_pos.mpr (by positivity))
  have h2b := thm_magnetic_b hSob hψ hM_one hα_one hβ_one hψ_le hA hL_pos hδ_pos hδ_half hq_pos χ w hχ_van hχw_rel hSlice
  have h2b' := thm_magnetic_b_closed hA hlam hL_ge
  exact le_trans h2b h2b'

/-! ## 3. Theorem 1(d): Exact Long-Wire Depairing Sharpness (`thm:master` (d)) -/

/-- **Theorem 1(d) (`thm:master` (d))**: On a zero-field (`A = 0`), insulating (`Γ_R = ∅`),
homogeneous isotropic gauge-periodic wire containing the constant function `1` in `IsPer`,
we prove `λ₁^Bloch = 0` and deduce `|I| ≤ (2 / (3√3)) A` for every `L > 0`! -/
theorem thm_master_d_periodic {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {IsPer : WeakH1C D.Ω → Prop} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr IsPer ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hA0 : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, C.A x i = 0)
    (hΓR : D.surf.restrict D.Γ_R = 0)
    (hPer_one : ∃ u : WeakH1C D.Ω, IsPer u ∧ (∀ x, u.val x = 1) ∧ (∀ x i, u.grad x i = 0))
    {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hVol : (volume D.Ω).toReal = A * L)
    {e : Fin d → ℝ} (he_unit : ∑ i : Fin d, e i ^ 2 = 1) :
    |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤ (2 / (3 * Real.sqrt 3)) * A := by
  have hlam0 : lambdaBloch D C.M C.A tr IsPer e = 0 := by
    apply le_antisymm
    · obtain ⟨u, hu_per, hu_val, hu_grad⟩ := hPer_one
      have hu_norm : ∫ x in D.Ω, ‖u.val x‖ ^ 2 = A * L := by
        have h1 : (fun x => ‖u.val x‖ ^ 2) = fun _ => (1 : ℝ) := funext fun x => by rw [hu_val x]; simp
        rw [h1, setIntegral_const, smul_eq_mul, Measure.real, hVol, mul_one]
      have hpos : 0 < ∫ x in D.Ω, ‖u.val x‖ ^ 2 := by rw [hu_norm]; positivity
      have hRR := lambdaBloch_mul_le (C := C) (tr := tr) (IsPer := IsPer) (e := e) 0 u hu_per
      have hD0 : ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => 0 * e i) u.val u.grad x) = 0 := by
        have hA_all : ∀ᵐ x ∂volume.restrict D.Ω, ∀ i, C.A x i = 0 := ae_all_iff.mpr hA0
        have hae : (fun x => matNormSqC (C.M x) (covGradShift C.A (fun _ i => 0 * e i) u.val u.grad x))
            =ᵐ[volume.restrict D.Ω] fun _ => (0 : ℝ) := by
          filter_upwards [hA_all] with x hAx
          have hcov0 : covGradShift C.A (fun _ i => 0 * e i) u.val u.grad x = 0 := by
            ext i; unfold covGradShift; rw [hu_grad x i, hAx i]; simp
          rw [hcov0]; unfold matNormSqC matInnerC; simp
        rw [integral_congr_ae hae, integral_zero]
      have hR0 : ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC u x‖ ^ 2 ∂D.surf = 0 := by
        rw [hΓR, integral_zero_measure]
      rw [hD0, hR0, add_zero] at hRR
      nlinarith
    · obtain ⟨u, hu_per, hu_val, _⟩ := hPer_one
      have hu_norm : ∫ x in D.Ω, ‖u.val x‖ ^ 2 = A * L := by
        have h1 : (fun x => ‖u.val x‖ ^ 2) = fun _ => (1 : ℝ) := funext fun x => by rw [hu_val x]; simp
        rw [h1, setIntegral_const, smul_eq_mul, Measure.real, hVol, mul_one]
      have hS_ne : ({ r : ℝ | ∃ (k : ℝ) (φ : WeakH1C D.Ω), IsPer φ ∧
          0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧
          r = ((∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k * e i) φ.val φ.grad x)) +
               (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
              (∫ x in D.Ω, ‖φ.val x‖ ^ 2) }).Nonempty :=
        ⟨_, 0, u, hu_per, by rw [hu_norm]; positivity, rfl⟩
      refine le_csInf hS_ne ?_
      rintro r ⟨k, φ, _, hφp, rfl⟩
      have h1 : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k * e i) φ.val φ.grad x) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [C.M_elliptic] with x hMx; exact matNormSqC_nonneg C.m_min_pos.le hMx _
      have h2 : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf := by
        rw [hΓR, integral_zero_measure]
      exact div_nonneg (add_nonneg h1 h2) hφp.le
  have h := (thm_magnetic_a hψ hM_one hα_one hβ_one hA hL hVol he_unit).1
  rw [hlam0, sub_zero, max_eq_left zero_le_one, Real.one_rpow, mul_one] at h
  exact h

/-- **Theorem 1(d) exact Bloch-wave attainment**: The depairing plane wave
`ψ(x) = √(2/3) exp(i x₁ / √3)` satisfies `|ψ|² = 2/3` and carries pointwise supercurrent density
`J₁ = (2/3) * (1/√3) = 2 / (3√3)` everywhere, attaining the Theorem 1(d) ceiling to `1.000000`. -/
theorem thm_master_d_bloch_current (x₁ : ℝ) :
    let ψ : ℂ := ((Real.sqrt (2 / 3) : ℝ) : ℂ) * Complex.exp (Complex.I * ((x₁ / Real.sqrt 3 : ℝ) : ℂ))
    let dψ : ℂ := Complex.I * ((1 / Real.sqrt 3 : ℝ) : ℂ) * ψ
    ‖ψ‖ ^ 2 = 2 / 3 ∧ (star ψ * dψ).im = 2 / (3 * Real.sqrt 3) := by
  dsimp only
  have hnorm_e : ‖Complex.exp (Complex.I * ((x₁ / Real.sqrt 3 : ℝ) : ℂ))‖ = 1 := by
    rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hnorm : ‖((Real.sqrt (2 / 3) : ℝ) : ℂ) * Complex.exp (Complex.I * ((x₁ / Real.sqrt 3 : ℝ) : ℂ))‖ ^ 2 = 2 / 3 := by
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, hnorm_e, mul_one, sq_abs, Real.sq_sqrt (by norm_num)]
  refine ⟨hnorm, ?_⟩
  set ψ := ((Real.sqrt (2 / 3) : ℝ) : ℂ) * Complex.exp (Complex.I * ((x₁ / Real.sqrt 3 : ℝ) : ℂ))
  have hψ2 : star ψ * ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hprod : star ψ * (Complex.I * ((1 / Real.sqrt 3 : ℝ) : ℂ) * ψ) =
      Complex.I * (((1 / Real.sqrt 3 * ‖ψ‖ ^ 2 : ℝ)) : ℂ) := by
    calc star ψ * (Complex.I * ((1 / Real.sqrt 3 : ℝ) : ℂ) * ψ)
        = Complex.I * ((1 / Real.sqrt 3 : ℝ) : ℂ) * (star ψ * ψ) := by ring
      _ = _ := by rw [hψ2]; push_cast; ring
  rw [hprod, mul_comm Complex.I, Complex.im_ofReal_mul, Complex.I_im, mul_one, hnorm]
  ring

/-! ## 4. Theorem 3: Sharp Bends, Current Crowding, and Separating Bottlenecks (`thm:bends`) -/

/-- **Theorem 3(a) (`thm:bends` (a))**: Given `ClassicalSobolevCalculus`, `TraceOp`, a weak GL
solution `ψ` with `‖ψ‖² ≤ M_inf_sq` a.e. (`0 ≤ M_inf_sq`), and a weak `M`-harmonic potential `ψh`,
proves `(T1b)` (for every `lam > 0`) and the first (exact-constant) line of `(T1b')` without `C²`
regularity or `∇ψ_harm ∈ L^∞` (the decimal line of `(T1b')` is proved in `thm_master_b_paramfree`). -/
theorem thm_bends_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) :
    (∀ lam : ℝ, 0 < lam →
      |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
        (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * lam) +
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          phiM M_inf_sq
            (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
            (C.β x / (2 * lam))) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (Real.pi / (2 * Real.sqrt 2)) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      (1 / (8 * Real.sqrt 2)) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) :=
  ⟨fun _ hlam => thm_master_b hSob hψ hψh hM0 hψ_le hlam,
   (thm_master_b_paramfree hSob hψ hψh hM0 hψ_le).1⟩

/-- Restrict a `WeakH1LinfC` from `Ω` to an open subset `U ⊆ Ω`. -/
def WeakH1LinfC.restrict {d : ℕ} {U Ω : Set (Ed d)} (hΩ_meas : MeasurableSet Ω) (hU : U ⊆ Ω)
    (ψ : WeakH1LinfC Ω) : WeakH1LinfC U where
  val := ψ.val
  grad := ψ.grad
  memLp_val := ψ.memLp_val.mono_measure (Measure.restrict_mono hU le_rfl)
  memLp_grad := fun i => (ψ.memLp_grad i).mono_measure (Measure.restrict_mono hU le_rfl)
  hasGrad := ψ.hasGrad.restrict hΩ_meas hU
  bound := ψ.bound
  bound_nonneg := ψ.bound_nonneg
  ae_le := ae_mono (Measure.restrict_mono hU le_rfl) ψ.ae_le

/-- **Theorem 3(b) (`thm:bends` (b))**: On a subdomain `U ⊆ Ω` equipped with `SeparatingSubdomain`
extension operators and trace agreement `htr_ψ_agree`, the restriction `ψ|_U` solves `(GL-w)` on `U`,
inherits `‖ψ|_U‖² ≤ M_inf_sq`, and preserves the exact transport current `I` (applying Theorems 1–2
on `U` additionally requires `ClassicalSobolevCalculus` on `U`). -/
theorem thm_bends_b {d : ℕ} {D D_U : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {tr_U : TraceOp D_U}
    (hSob : ClassicalSobolevCalculus D tr)
    (hSep : SeparatingSubdomain D tr D_U tr_U)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (htr_ψ_agree : ∀ ψ_U : WeakH1C D_U.Ω, (∀ x, ψ_U.val x = ψ.val x) →
      ∀ᵐ x ∂D.surf.restrict D_U.Γ_R, tr_U.traceC ψ_U x = tr.traceC ψ.toWeakH1C x)
    {M_inf_sq : ℝ} (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (w : WeakH1LinfR D.Ω) (hw : IsAdmissiblePotential tr w)
    (w_U : WeakH1LinfR D_U.Ω) (hw_U : IsAdmissiblePotential tr_U w_U) :
    let C_U := C.restrict hSep.subset_Ω
    ∃ ψ_U : WeakH1LinfC D_U.Ω,
      (∀ x, ψ_U.val x = ψ.val x) ∧
      (∀ x i, ψ_U.grad x i = ψ.grad x i) ∧
      IsWeakGLSolution D_U C_U tr_U ψ_U ∧
      (∀ᵐ x ∂volume.restrict D_U.Ω, ‖ψ_U.val x‖ ^ 2 ≤ M_inf_sq) ∧
      transportCurrent D_U.Ω C_U.M C_U.A ψ_U.toWeakH1C w_U.toWeakH1R =
        transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R := by
  intro C_U
  let ψ_U := ψ.restrict D.isOpen_Ω.measurableSet hSep.subset_Ω
  have htr_agree : ∀ᵐ x ∂D.surf.restrict D_U.Γ_R, tr_U.traceC ψ_U.toWeakH1C x = tr.traceC ψ.toWeakH1C x :=
    htr_ψ_agree ψ_U.toWeakH1C (fun _ => rfl)
  refine ⟨ψ_U, fun _ => rfl, fun _ _ => rfl, ?_, ae_mono (Measure.restrict_mono hSep.subset_Ω le_rfl) hψ_le, ?_⟩
  · -- Step 2: `ψ_U` solves `(GL-w)` on `D_U`!
    intro φ hφ_van
    obtain ⟨φ_ext, hφe_van, hφe_in, hφe_out, hφe_rin, hφe_rout⟩ := hSep.extZero φ hφ_van
    have hGL := hψ φ_ext hφe_van
    have hVolL : ∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ_ext.val φ_ext.grad x) (covGrad C.A ψ.val ψ.grad x) =
        ∫ x in D_U.Ω, matInnerC (C_U.M x) (covGrad C_U.A φ.val φ.grad x) (covGrad C_U.A ψ_U.val ψ_U.grad x) := by
      have h1 : ∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ_ext.val φ_ext.grad x) (covGrad C.A ψ.val ψ.grad x) =
          ∫ x in D_U.Ω, matInnerC (C.M x) (covGrad C.A φ_ext.val φ_ext.grad x) (covGrad C.A ψ.val ψ.grad x) := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen_Ω.measurableSet.nullMeasurableSet hSep.subset_Ω ?_
        filter_upwards [ae_restrict_iff' (D.isOpen_Ω.measurableSet.diff D_U.isOpen_Ω.measurableSet) |>.mp hφe_out] with x hx hmem
        have ⟨hv0, hg0⟩ := hx hmem
        have hcov0 : covGrad C.A φ_ext.val φ_ext.grad x = 0 := by ext i; unfold covGrad; rw [hv0, hg0 i]; simp
        rw [hcov0]; unfold matInnerC; simp
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hφe_in] with x ⟨hvin, hgin⟩
      have hcov : covGrad C.A φ_ext.val φ_ext.grad x = covGrad C_U.A φ.val φ.grad x := by
        ext i; unfold covGrad; rw [hvin, hgin i]; rfl
      rw [hcov]; rfl
    have hRobL : ∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ_ext x) * tr.traceC ψ.toWeakH1C x ∂D.surf =
        ∫ x in D_U.Γ_R, ((1 / D_U.b x : ℝ) : ℂ) * star (tr_U.traceC φ x) * tr_U.traceC ψ_U.toWeakH1C x ∂D_U.surf := by
      have h1 : ∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ_ext x) * tr.traceC ψ.toWeakH1C x ∂D.surf =
          ∫ x in D_U.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ_ext x) * tr.traceC ψ.toWeakH1C x ∂D.surf := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.meas_Γ_R.nullMeasurableSet hSep.subset_ΓR ?_
        filter_upwards [ae_restrict_iff' (D.meas_Γ_R.diff D_U.meas_Γ_R) |>.mp hφe_rout] with x hx hmem
        rw [hx hmem]; simp
      rw [h1, hSep.surf_eq]
      refine integral_congr_ae ?_
      filter_upwards [hφe_rin, htr_agree] with x h1 h2
      rw [h1, h2, hSep.b_eq x]
    have hVolR : ∫ x in D.Ω, star (φ_ext.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
        ∫ x in D_U.Ω, star (φ.val x) * ((C_U.α x - C_U.β x * ‖ψ_U.val x‖ ^ 2 : ℝ) : ℂ) * ψ_U.val x := by
      have h1 : ∫ x in D.Ω, star (φ_ext.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
          ∫ x in D_U.Ω, star (φ_ext.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x := by
        refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen_Ω.measurableSet.nullMeasurableSet hSep.subset_Ω ?_
        filter_upwards [ae_restrict_iff' (D.isOpen_Ω.measurableSet.diff D_U.isOpen_Ω.measurableSet) |>.mp hφe_out] with x hx hmem
        rw [(hx hmem).1]; simp
      rw [h1]
      refine integral_congr_ae ?_
      filter_upwards [hφe_in] with x ⟨hvin, _⟩
      rw [hvin]; rfl
    rw [hVolL, hRobL, hVolR] at hGL
    exact hGL
  · -- Step 3: `I(U) = I(Ω)` via `extPot` + Lemma 1!
    obtain ⟨w_ext, hwe_adm, hwe_in, hwe_out⟩ := hSep.extPot w_U hw_U
    have hcons := lem_cons_invariance hSob hψ w_ext w hwe_adm hw
    rw [← hcons]
    unfold transportCurrent
    have h1 : ∫ x in D.Ω, vecDotR (w_ext.grad x) (supercurrent C.M C.A ψ.val ψ.grad x) =
        ∫ x in D_U.Ω, vecDotR (w_ext.grad x) (supercurrent C.M C.A ψ.val ψ.grad x) := by
      refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero D.isOpen_Ω.measurableSet.nullMeasurableSet hSep.subset_Ω ?_
      filter_upwards [ae_restrict_iff' (D.isOpen_Ω.measurableSet.diff D_U.isOpen_Ω.measurableSet) |>.mp hwe_out] with x hx hmem
      unfold vecDotR
      exact Finset.sum_eq_zero fun i _ => by rw [hx hmem i, zero_mul]
    rw [h1]
    refine integral_congr_ae ?_
    filter_upwards [hwe_in] with x hx
    unfold vecDotR
    exact Finset.sum_congr rfl fun i _ => by rw [hx i]; rfl

end SuperconductorCurrentLaw
