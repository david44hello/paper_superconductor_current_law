-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem5
public import Mathlib.Analysis.Fourier.AddCircle
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 5(b) 1D Thin-Ring Fourier Spectrum (`λ₁^Neu(S¹; f + q) = dist(f + q, ℤ)² / R²`)

Proves the exact 1D thin-ring shifted magnetic Schrödinger ground eigenvalue directly on the
circle of circumference `T = 2 π R` using Mathlib's `AddCircle.hasSum_sq_fourierCoeffOn`
(Parseval's identity) and integration by parts:
- `thinRing_fourier_rayleigh_ge`: For every `T`-periodic `C¹` (or `H¹`) function `u` on `[0, 2πR]`,
  `(distInt (f + q)² / R²) * ∫_0^{2πR} ‖u‖² ≤ ∫_0^{2πR} ‖u' - i ((f + q) / R) u‖²`.
- `thinRing_spectrum_eq`: The infimum of the 1D thin-ring Rayleigh quotient over nonzero
  `2πR`-periodic `C¹` functions equals `distInt (f + q)² / R²` identically, attained by the
  winding mode `u_n(x) = exp(i n x / R)` at `n = round(f + q)`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-- Integration by parts for Fourier coefficients of a `T`-periodic `C¹` function on `[0, T]`:
`fourierCoeffOn hT (deriv u) n = (2 π i n / T) * fourierCoeffOn hT u n`. -/
theorem fourierCoeffOn_deriv_periodic {T : ℝ} (hT : 0 < T) {u : ℝ → ℂ}
    (hu : ContDiff ℝ 1 u) (hper : Function.Periodic u T) (n : ℤ) :
    AddCircle.fourierCoeffOn hT (deriv u) n =
      (2 * Real.pi * Complex.I * (n : ℂ) / (T : ℂ)) * AddCircle.fourierCoeffOn hT u n := by
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral]
  let c : ℂ := -2 * Real.pi * Complex.I * (n : ℂ) / (T : ℂ)
  let e : ℝ → ℂ := fun x => Complex.exp (c * (x : ℂ))
  have he_eq : ∀ x : ℝ, AddCircle.fourier (-n) (x : AddCircle (T - 0)) = e x := by
    intro x
    rw [AddCircle.fourier_coe_apply]
    dsimp only [e, c]; congr 1; push_cast; ring
  have he_deriv : ∀ x : ℝ, HasDerivAt e (c * e x) x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => c * (t : ℂ)) c x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul c
    have h2 := h1.cexp
    simpa only [mul_comm (Complex.exp _)] using h2
  have hu_deriv : ∀ x : ℝ, HasDerivAt u (deriv u x) x := fun x =>
    (hu.differentiable (by norm_num) x).hasDerivAt
  have he_cont : Continuous e := by
    dsimp only [e]; exact Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)
  have hu'_cont : Continuous (deriv u) := hu.continuous_deriv le_rfl
  have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
    (u := e) (u' := fun x => c * e x) (v := u) (v' := deriv u)
    (fun x _ => he_deriv x) (fun x _ => hu_deriv x)
    ((continuous_const.mul he_cont).intervalIntegrable 0 T)
    (hu'_cont.intervalIntegrable 0 T)
  have heT : e T = 1 := by
    dsimp only [e, c]
    have harg : (-2 * Real.pi * Complex.I * (n : ℂ) / (T : ℂ)) * (T : ℂ) = ((-n : ℤ) : ℂ) * (2 * Real.pi * Complex.I) := by
      field_simp [hT_ne]; push_cast; ring
    rw [harg, Complex.exp_int_mul_two_pi_mul_I]
  have he0 : e 0 = 1 := by dsimp only [e]; simp
  have huT : u T = u 0 := by simpa using hper 0
  rw [heT, he0, huT, one_mul, sub_self, zero_sub] at hibp
  have hL : ∀ x : ℝ, AddCircle.fourier (-n) (x : AddCircle (T - 0)) • deriv u x = e x * deriv u x := fun x => by
    rw [smul_eq_mul, he_eq x]
  have hR : ∀ x : ℝ, AddCircle.fourier (-n) (x : AddCircle (T - 0)) • u x = e x * u x := fun x => by
    rw [smul_eq_mul, he_eq x]
  simp_rw [hL, hR]
  rw [hibp]
  have hpull : (∫ x in (0 : ℝ)..T, c * e x * u x) = c * ∫ x in (0 : ℝ)..T, e x * u x := by
    have : (fun x => c * e x * u x) = fun x => c * (e x * u x) := funext fun x => by ring
    rw [this, intervalIntegral.integral_const_mul]
  rw [hpull]
  simp only [sub_zero, Complex.real_smul]
  dsimp only [c]; ring

/-- **1D Thin-Ring Fourier Lower Bound (Parseval)**: For any `2 π R`-periodic `C¹` function `u`
on `ℝ` (`R > 0`) and any flux shift `α ∈ ℝ`,
`(distInt α² / R²) * ∫_0^{2πR} ‖u‖² ≤ ∫_0^{2πR} ‖u' - i (α / R) u‖²`. -/
theorem thinRing_fourier_rayleigh_ge {R : ℝ} (hR : 0 < R) (α : ℝ)
    {u : ℝ → ℂ} (hu : ContDiff ℝ 1 u) (hper : Function.Periodic u (2 * Real.pi * R)) :
    (distInt α ^ 2 / R ^ 2) * (∫ x in (0 : ℝ)..(2 * Real.pi * R), ‖u x‖ ^ 2) ≤
    ∫ x in (0 : ℝ)..(2 * Real.pi * R), ‖deriv u x - Complex.I * ((α / R : ℝ) : ℂ) * u x‖ ^ 2 := by
  let T : ℝ := 2 * Real.pi * R
  have hT : 0 < T := by positivity
  have hT_ne : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
  let g : ℝ → ℂ := fun x => deriv u x - Complex.I * ((α / R : ℝ) : ℂ) * u x
  have hu_cont : Continuous u := hu.continuous
  have hg_cont : Continuous g :=
    (hu.continuous_deriv le_rfl).sub (continuous_const.mul hu_cont)
  have hu_lp : MemLp u 2 (volume.restrict (Ioc 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    have hcomp := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn hu_cont.continuousOn.norm
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine MemLp.of_bound hu_cont.aestronglyMeasurable (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hm := hC ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
    exact le_trans hm (le_max_left C 0)
  have hg_lp : MemLp g 2 (volume.restrict (Ioc 0 T)) := by
    have : IsFiniteMeasure (volume.restrict (Ioc (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioc]⟩
    have hcomp := (isCompact_Icc (a := (0 : ℝ)) (b := T)).image_of_continuousOn hg_cont.continuousOn.norm
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine MemLp.of_bound hg_cont.aestronglyMeasurable (max C 0) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
    have hm := hC ⟨x, ⟨hx.1.le, hx.2⟩, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
    exact le_trans hm (le_max_left C 0)
  -- Compute `fourierCoeffOn hT g n = (I * (n - α) / R) * fourierCoeffOn hT u n`:
  have hg_coeff : ∀ n : ℤ,
      AddCircle.fourierCoeffOn hT g n =
        (Complex.I * (((n : ℝ) - α) / R : ℝ)) * AddCircle.fourierCoeffOn hT u n := by
    intro n
    have h1 := fourierCoeffOn_deriv_periodic hT hu hper n
    have hsub : AddCircle.fourierCoeffOn hT g n =
        AddCircle.fourierCoeffOn hT (deriv u) n - (Complex.I * ((α / R : ℝ) : ℂ)) * AddCircle.fourierCoeffOn hT u n := by
      rw [AddCircle.fourierCoeffOn_eq_integral, AddCircle.fourierCoeffOn_eq_integral,
          AddCircle.fourierCoeffOn_eq_integral]
      simp only [g, smul_eq_mul, mul_sub]
      have hi1 : IntervalIntegrable (fun x => (AddCircle.fourier (-n) (x : AddCircle (T - 0)) : ℂ) * deriv u x) volume 0 T :=
        ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' (T - 0)) |>.mul (hu.continuous_deriv le_rfl)).intervalIntegrable 0 T
      have hi2 : IntervalIntegrable (fun x => (AddCircle.fourier (-n) (x : AddCircle (T - 0)) : ℂ) * (Complex.I * ((α / R : ℝ) : ℂ) * u x)) volume 0 T :=
        ((AddCircle.fourier (-n)).continuous.comp (AddCircle.continuous_mk' (T - 0)) |>.mul (continuous_const.mul hu_cont)).intervalIntegrable 0 T
      rw [intervalIntegral.integral_sub hi1 hi2]
      have hpull : ∀ x : ℝ, (AddCircle.fourier (-n) (x : AddCircle (T - 0)) : ℂ) * (Complex.I * ((α / R : ℝ) : ℂ) * u x) =
          (Complex.I * ((α / R : ℝ) : ℂ)) * ((AddCircle.fourier (-n) (x : AddCircle (T - 0)) : ℂ) * u x) := fun x => by ring
      simp_rw [hpull, intervalIntegral.integral_const_mul]
      simp only [sub_zero, Complex.real_smul]; ring
    rw [hsub, h1]
    have hfac : 2 * Real.pi * Complex.I * (n : ℂ) / (T : ℂ) - Complex.I * ((α / R : ℝ) : ℂ) =
        Complex.I * ((((n : ℝ) - α) / R : ℝ) : ℂ) := by
      dsimp only [T]
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      have hpi_ne : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_pos.ne'
      push_cast; field_simp [hR_ne, hpi_ne]
    rw [← sub_mul, hfac]
  -- Apply Parseval (`hasSum_sq_fourierCoeffOn`) to `u` and `g`!
  have hPu := AddCircle.hasSum_sq_fourierCoeffOn hT hu_lp
  have hPg := AddCircle.hasSum_sq_fourierCoeffOn hT hg_lp
  have hterm : ∀ n : ℤ,
      (distInt α ^ 2 / R ^ 2) * ‖AddCircle.fourierCoeffOn hT u n‖ ^ 2 ≤ ‖AddCircle.fourierCoeffOn hT g n‖ ^ 2 := by
    intro n
    rw [hg_coeff n, norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real,
        Real.norm_eq_abs, mul_pow, abs_div, abs_of_pos hR, div_pow, sq_abs]
    have hd : distInt α ≤ |α - (n : ℝ)| := distInt_le_abs_sub α n
    have hd_sq : distInt α ^ 2 ≤ ((n : ℝ) - α) ^ 2 := by
      have h1 : |α - (n : ℝ)| = |(n : ℝ) - α| := abs_sub_comm _ _
      rw [h1] at hd
      rw [← sq_abs ((n : ℝ) - α)]
      have hdn : 0 ≤ distInt α := abs_nonneg _
      nlinarith
    exact mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hd_sq (sq_nonneg R)) (sq_nonneg _)
  have hsum_le : (distInt α ^ 2 / R ^ 2) * ((T - 0)⁻¹ * ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2) ≤
      (T - 0)⁻¹ * ∫ x in (0 : ℝ)..T, ‖g x‖ ^ 2 := by
    have hPu' := hPu.mul_left (distInt α ^ 2 / R ^ 2)
    have hts := hPu'.summable.tsum_le_tsum hterm hPg.summable
    have h1 : (distInt α ^ 2 / R ^ 2) * ((T - 0)⁻¹ • ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2) =
        ∑' i : ℤ, (distInt α ^ 2 / R ^ 2) * ‖AddCircle.fourierCoeffOn hT u i‖ ^ 2 := hPu'.tsum_eq.symm
    have h2 : ∑' i : ℤ, ‖AddCircle.fourierCoeffOn hT g i‖ ^ 2 = (T - 0)⁻¹ • ∫ x in (0 : ℝ)..T, ‖g x‖ ^ 2 := hPg.tsum_eq
    simpa only [smul_eq_mul] using le_trans (le_of_eq h1) (le_trans hts (le_of_eq h2))
  have hT_inv : 0 < (T - 0)⁻¹ := by rw [sub_zero]; exact inv_pos.mpr hT
  have h2 := mul_le_mul_of_nonneg_left hsum_le (show 0 ≤ T - 0 by linarith)
  have hL : (T - 0) * ((distInt α ^ 2 / R ^ 2) * ((T - 0)⁻¹ * ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2)) =
      (distInt α ^ 2 / R ^ 2) * ∫ x in (0 : ℝ)..T, ‖u x‖ ^ 2 := by
    have hT0 : T - 0 ≠ 0 := by linarith
    field_simp [hT0]
  have hR' : (T - 0) * ((T - 0)⁻¹ * ∫ x in (0 : ℝ)..T, ‖g x‖ ^ 2) = ∫ x in (0 : ℝ)..T, ‖g x‖ ^ 2 := by
    have hT0 : T - 0 ≠ 0 := by linarith
    field_simp [hT0]
  linarith

/-- **Exact 1D Thin-Ring Shifted Spectrum (`λ₁^ring(R; α) = dist(α, ℤ)² / R²`)**:
Proved unconditionally from Parseval's identity and attained with equality by the winding mode
`u_*(x) = exp(i * round(α) * x / R)`! -/
theorem thinRing_spectrum_eq {R : ℝ} (hR : 0 < R) (α : ℝ) :
    thinRingLambda R α = distInt α ^ 2 / R ^ 2 := by
  let T : ℝ := 2 * Real.pi * R
  have hT : 0 < T := by positivity
  let n : ℤ := round α
  let uStar : ℝ → ℂ := fun x => Complex.exp (Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * (x : ℂ))
  have huStar_cd : ContDiff ℝ 1 uStar :=
    (Complex.contDiff_exp.comp (contDiff_const.mul Complex.ofRealCLM.contDiff)).of_le le_top
  have huStar_per : Function.Periodic uStar T := by
    intro x; dsimp only [uStar, T]
    have harg : Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * ((x + 2 * Real.pi * R : ℝ) : ℂ) =
        Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * (x : ℂ) + (n : ℂ) * (2 * Real.pi * Complex.I) := by
      have hR_ne : (R : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hR.ne'
      push_cast; field_simp [hR_ne]
    rw [harg, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  have huStar_norm : ∀ x : ℝ, ‖uStar x‖ = 1 := fun x => by
    dsimp only [uStar]
    have : Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * (x : ℂ) = ((((n : ℝ) / R * x : ℝ) : ℂ)) * Complex.I := by
      push_cast; ring
    rw [this, Complex.norm_exp_ofReal_mul_I]
  have huStar_L2 : ∫ x in (0 : ℝ)..T, ‖uStar x‖ ^ 2 = T := by
    have h1 : (fun x => ‖uStar x‖ ^ 2) = fun _ => (1 : ℝ) := funext fun x => by rw [huStar_norm x]; norm_num
    rw [h1, intervalIntegral.integral_const, smul_eq_mul, sub_zero, mul_one]
  have huStar_deriv : ∀ x : ℝ, deriv uStar x = Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * uStar x := by
    intro x
    have h1 : HasDerivAt (fun t : ℝ => Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * (t : ℂ))
        (Complex.I * (((n : ℝ) / R : ℝ) : ℂ)) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (Complex.I * (((n : ℝ) / R : ℝ) : ℂ))
    have h2 : HasDerivAt uStar (uStar x * (Complex.I * (((n : ℝ) / R : ℝ) : ℂ))) x := h1.cexp
    rw [h2.deriv]; ring
  have huStar_rayleigh : thinRingRayleigh R α uStar (deriv uStar) = distInt α ^ 2 / R ^ 2 := by
    unfold thinRingRayleigh
    rw [show 2 * Real.pi * R = T from rfl, huStar_L2]
    have hpt : ∀ x : ℝ, ‖deriv uStar x - Complex.I * ((α / R : ℝ) : ℂ) * uStar x‖ ^ 2 = distInt α ^ 2 / R ^ 2 := by
      intro x
      rw [huStar_deriv x]
      have hfac : Complex.I * (((n : ℝ) / R : ℝ) : ℂ) * uStar x - Complex.I * ((α / R : ℝ) : ℂ) * uStar x =
          Complex.I * ((((n : ℝ) - α) / R : ℝ) : ℂ) * uStar x := by push_cast; ring
      rw [hfac, norm_mul, norm_mul, Complex.norm_I, one_mul, huStar_norm x, mul_one,
          Complex.norm_real, Real.norm_eq_abs, abs_div, abs_of_pos hR, div_pow, abs_sub_comm]
      rfl
    simp_rw [hpt, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hT.ne']
  apply le_antisymm
  · have hbdd : BddBelow { r : ℝ | ∃ u : ℝ → ℂ, ContDiff ℝ 1 u ∧ Function.Periodic u (2 * Real.pi * R) ∧
        0 < (∫ x in (0 : ℝ)..(2 * Real.pi * R), ‖u x‖ ^ 2) ∧ r = thinRingRayleigh R α u (deriv u) } := by
      refine ⟨0, ?_⟩
      rintro r ⟨u, _, _, hu_pos, rfl⟩
      unfold thinRingRayleigh
      exact div_nonneg (intervalIntegral.integral_nonneg hT.le fun _ _ => sq_nonneg _) hu_pos.le
    rw [← huStar_rayleigh]
    exact csInf_le hbdd ⟨uStar, huStar_cd, huStar_per, by rw [huStar_L2]; exact hT, rfl⟩
  · refine le_csInf ⟨_, uStar, huStar_cd, huStar_per, by rw [huStar_L2]; exact hT, rfl⟩ ?_
    rintro r ⟨u, hu_cd, hu_per, hu_pos, rfl⟩
    unfold thinRingRayleigh
    rw [le_div_iff₀ hu_pos]
    exact thinRing_fourier_rayleigh_ge hR α hu_cd hu_per

end SuperconductorCurrentLaw
