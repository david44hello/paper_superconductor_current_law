-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem6
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 6 Steps 1–3: Time-Averaged TDGL Supercurrent Ceiling Directly from (TDGL-1)

Eliminates any assumed `|overline{I_s}| ≤ I_bound` hypothesis by proving Steps 1–3 of
Theorem 6 directly from the weak TDGL equation (TDGL-1), `covGradShift_expand`,
time-periodicity `Mass(T) = Mass(0)` via FTC, Rayleigh–Ritz, and pointwise `phiM` maximization.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-- **Theorem 6 Steps 1–3 (NSN supercurrent ceiling directly from (TDGL-1))**:
From the weak TDGL equation (TDGL-1) tested against `ψ(t)` (after `tdgl_scalar_potential_cancels`),
`T`-periodicity `Mass T = Mass 0`, the NSN Rayleigh–Ritz lower bound `lam_nsn`, and the parabolic
maximum principle `|ψ(t)|² ≤ M_∞²` (O.3), we prove for every `q > 0`:
`|timeAvg T I_s| ≤ (1 / (2 q)) ∫_Ω Φ_{M_∞²}(α - lam_nsn + q² |∇w|_M², β) dV`. -/
theorem tdgl_nsn_supercurrent_ceiling {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {T γ M_inf_sq lam_nsn q : ℝ}
    (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq) (hq : 0 < q)
    (w : WeakH1LinfR D.Ω)
    (ψ : ℝ → WeakH1LinfC D.Ω) (A : ℝ → Ed d → Fin d → ℝ)
    (hA_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin d, AEStronglyMeasurable (fun x => A t x i) (volume.restrict D.Ω))
    (hA_bd : ∀ t ∈ Icc (0 : ℝ) T, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A t x i| ≤ B)
    (Mass dMass Rob : ℝ → ℝ)
    (hMass_eq : ∀ t ∈ Icc (0 : ℝ) T, Mass t = ∫ x in D.Ω, ‖(ψ t).val x‖ ^ 2)
    (hMass_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt Mass (dMass t) t)
    (hMass_per : Mass T = Mass 0)
    (hInt_dMass : IntervalIntegrable dMass volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)) volume 0 T)
    -- Parabolic maximum principle (O.3)
    (hψ_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq)
    -- Weak TDGL equation (TDGL-1) tested with `ψ(t)` (real part; scalar potential `Φ_el` canceled by `tdgl_scalar_potential_cancels`)
    (hTDGL : ∀ t ∈ Icc (0 : ℝ) T,
      (γ / 2) * dMass t +
      (∫ x in D.Ω, matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x)) + Rob t =
      ∫ x in D.Ω, (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2)
    -- NSN Rayleigh–Ritz lower bound at each `t ∈ [0, T]` and sign `s = ±1`
    (hRR : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, s ^ 2 = 1 →
      lam_nsn * Mass t ≤
      (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift (A t) (fun x i => (s * q) * w.grad x i) (ψ t).val (ψ t).grad x)) + Rob t) :
    |timeAvg T (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x))| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x) := by
  let I_s : ℝ → ℝ := fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)
  let B_val : ℝ := ∫ x in D.Ω, phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x)
  have hI_wM := integrable_matNormSqR C w.memLp_grad
  have ha_int : Integrable (fun x => C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (volume.restrict D.Ω) := by
    have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    have hαl : Integrable (fun x => C.α x - lam_nsn) (volume.restrict D.Ω) := by
      refine MemLp.integrable one_le_two (MemLp.of_bound (C.α_meas.sub aestronglyMeasurable_const) (C.α_bound + |lam_nsn|) ?_)
      filter_upwards [C.α_ae_le] with x hx
      rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add hx le_rfl)
    exact hαl.add (hI_wM.const_mul (q ^ 2))
  have hI_phi : Integrable (fun x => phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x))
      (volume.restrict D.Ω) := by
    have hphi_m : AEStronglyMeasurable (fun x => phiM M_inf_sq
        (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x)) (volume.restrict D.Ω) := by
      unfold phiM
      let fa := ha_int.aestronglyMeasurable.mk _
      let fb := C.β_meas.mk _
      have hm : Measurable (fun x => if fa x ≤ 0 then (0 : ℝ)
          else if fa x ≤ 2 * fb x * M_inf_sq then fa x ^ 2 / (4 * fb x)
          else fa x * M_inf_sq - fb x * M_inf_sq ^ 2) :=
        Measurable.ite (measurableSet_le ha_int.aestronglyMeasurable.measurable_mk measurable_const) measurable_const
          (Measurable.ite (measurableSet_le ha_int.aestronglyMeasurable.measurable_mk
            ((measurable_const.mul C.β_meas.measurable_mk).mul measurable_const))
            ((ha_int.aestronglyMeasurable.measurable_mk.pow_const 2).div (measurable_const.mul C.β_meas.measurable_mk))
            ((ha_int.aestronglyMeasurable.measurable_mk.mul measurable_const).sub (C.β_meas.measurable_mk.mul measurable_const)))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ha_int.aestronglyMeasurable.ae_eq_mk, C.β_meas.ae_eq_mk] with x h1 h2; rw [h1, h2]
    refine (ha_int.norm.const_mul M_inf_sq).mono hphi_m ?_
    filter_upwards [C.β_ae_bounds] with x hβ
    have hb_nn : 0 ≤ C.β x := le_trans C.β_min_pos.le hβ.1
    have hnn := phiM_nonneg (a := C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) hM0 hb_nn
    have hle := phiM_le_mul_pos (a := C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) hM0 hb_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
    have hmax : max (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) 0 ≤
        |C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)| := max_le (le_abs_self _) (abs_nonneg _)
    nlinarith
  -- Step 2: For every `t ∈ [0, T]` and `s = ±1`, prove `(γ/2) dMass t + 2 q s I_s(t) ≤ B_val`!
  have hpt_t : ∀ (s : ℝ), s ^ 2 = 1 → ∀ t ∈ Icc (0 : ℝ) T,
      (γ / 2) * dMass t + 2 * q * (s * I_s t) ≤ B_val := by
    intro s hs2 t ht
    obtain ⟨B_A, hBA_nn, hBA_le⟩ := hA_bd t ht
    let Ct : GLCoeffs d D.Ω := {
      C with
      A := A t, A_bound := B_A, A_bound_nonneg := hBA_nn,
      A_meas := hA_meas t ht, A_ae_le := hBA_le
    }
    let ω : Ed d → Fin d → ℝ := fun x i => (s * q) * w.grad x i
    have hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω) := fun i => (w.memLp_grad i).const_mul (s * q)
    -- Pointwise gauge-shift expansion (`covGradShift_expand` with `χ = 1, gχ = 0`)!
    have hexp_ae : ∀ᵐ x ∂volume.restrict D.Ω,
        matNormSqC (C.M x) (covGradShift (A t) ω (ψ t).val (ψ t).grad x) =
        matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x) +
        q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2 -
        2 * q * s * vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x) := by
      filter_upwards [C.M_elliptic] with x hMx
      have h1 := covGradShift_expand hMx.1 (1 : ℝ) (0 : Fin d → ℝ) (ω x) ((ψ t).val x) (covGrad (A t) (ψ t).val (ψ t).grad x)
      have hcov : covGradShift (A t) ω (ψ t).val (ψ t).grad x =
          fun i => ((1 : ℝ) : ℂ) * covGrad (A t) (ψ t).val (ψ t).grad x i +
            ((((0 : Fin d → ℝ) i : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ) * (ω x i : ℂ)) * (ψ t).val x := by
        ext i; unfold covGradShift covGrad; simp only [Pi.zero_apply]; push_cast; ring
      have h0 : matNormSqR (C.M x) 0 = 0 := by unfold matNormSqR matInnerR; simp
      have hωM : matNormSqR (C.M x) (ω x) = q ^ 2 * matNormSqR (C.M x) (w.grad x) := by
        unfold ω; rw [matNormSqR_smul]
        calc (s * q) ^ 2 * matNormSqR (C.M x) (w.grad x) = s ^ 2 * (q ^ 2 * matNormSqR (C.M x) (w.grad x)) := by ring
          _ = q ^ 2 * matNormSqR (C.M x) (w.grad x) := by rw [hs2, one_mul]
      have hdot : ∑ i : Fin d, ω x i * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad (A t) (ψ t).val (ψ t).grad x j).im) =
          q * s * vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x) := by
        unfold vecDotR supercurrent ω; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
      rw [hcov, h1, h0, hωM, hdot]
      simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, one_pow, one_mul, zero_add, add_zero, mul_one]
      ring
    have hI_D := integrable_matNormSqC Ct (memLp_covGrad Ct (ψ t).toWeakH1C)
    have hI_wψ : Integrable (fun x => q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine ((hI_wM.const_mul (q ^ 2)).const_mul ((ψ t).bound ^ 2)).mono
        (((hI_wM.const_mul (q ^ 2)).aestronglyMeasurable).mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
      filter_upwards [C.M_elliptic, (ψ t).ae_le] with x hMx hψx
      have hnn := mul_nonneg (sq_nonneg q) (matNormSqR_nonneg C.m_min_pos.le hMx (w.grad x))
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      nlinarith
    have hI_J := integrable_supercurrent_dot Ct (ψ t) w.memLp_grad
    have hI_Dω : Integrable (fun x => matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x) +
        q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := hI_D.add hI_wψ
    have hInt_shift : ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift (A t) ω (ψ t).val (ψ t).grad x) =
        (∫ x in D.Ω, matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x)) +
        (∫ x in D.Ω, q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2) -
        2 * q * (s * I_s t) := by
      rw [integral_congr_ae hexp_ae, integral_sub hI_Dω (hI_J.const_mul (2 * q * s)),
          integral_add hI_D hI_wψ, integral_const_mul]
      dsimp only [I_s]; ring
    have hI_ψ2 : Integrable (fun x => ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) :=
      integrable_norm_sq_of_memLp (ψ t).memLp_val
    have hI_A : Integrable (fun x => (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) * ‖(ψ t).val x‖ ^ 2)
        (volume.restrict D.Ω) := by
      refine (ha_int.norm.const_mul ((ψ t).bound ^ 2)).mono
        (ha_int.aestronglyMeasurable.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
      filter_upwards [(ψ t).ae_le] with x hx
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (ψ t).bound) (norm_nonneg _)), Real.norm_eq_abs]
      nlinarith [abs_nonneg (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x))]
    have hI_B : Integrable (fun x => C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        (C.β_meas.mul (((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2).pow 2))
        (|C.β_max| * ((ψ t).bound ^ 2) ^ 2) ?_)
      filter_upwards [C.β_ae_bounds, (ψ t).ae_le] with x hβ hx
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      have hβ_abs : |C.β x| ≤ |C.β_max| := by
        rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖(ψ t).val x‖ ^ 2))]
      exact mul_le_mul hβ_abs (by nlinarith [sq_nonneg ‖(ψ t).val x‖]) (sq_nonneg _) (abs_nonneg _)
    have hI_quad := hI_A.sub hI_B
    have hI_rhs : Integrable (fun x => (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine ((hI_quad.sub hI_wψ).add (hI_ψ2.const_mul lam_nsn)).congr (ae_of_all _ fun x => by
        dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hquad_eq : ∫ x in D.Ω, ((C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) * ‖(ψ t).val x‖ ^ 2 -
          C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) =
        (∫ x in D.Ω, (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) +
        (∫ x in D.Ω, q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2) -
        lam_nsn * Mass t := by
      have hadd := integral_add hI_rhs hI_wψ
      have hsub := integral_sub (hI_rhs.add hI_wψ) (hI_ψ2.const_mul lam_nsn)
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
      rw [hMass_eq t ht, ← integral_const_mul, ← hadd, ← hsub]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
    have hstep1 : (γ / 2) * dMass t + 2 * q * (s * I_s t) ≤
        ∫ x in D.Ω, ((C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) * ‖(ψ t).val x‖ ^ 2 -
          C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) := by
      linarith [hTDGL t ht, hRR t ht s hs2, hInt_shift, hquad_eq]
    refine le_trans hstep1 (integral_mono_ae hI_quad hI_phi ?_)
    filter_upwards [C.β_ae_bounds, hψ_le t ht] with x hβ hx
    exact quad_le_phiM (le_trans C.β_min_pos.le hβ.1) (sq_nonneg _) hx
  -- Step 3: Time-average over `[0, T]` — FTC kills `dMass` since `Mass T = Mass 0`!
  have hdMass_zero : ∫ t in (0 : ℝ)..T, dMass t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hMass_deriv hInt_dMass, hMass_per, sub_self]
  have hsign_avg : ∀ s : ℝ, s ^ 2 = 1 → 2 * q * (s * timeAvg T I_s) ≤ B_val := by
    intro s hs2
    have hint := intervalIntegral.integral_mono_on hT.le
      ((hInt_dMass.const_mul (γ / 2)).add ((hInt_Is.const_mul s).const_mul (2 * q)))
      intervalIntegrable_const (fun t ht => hpt_t s hs2 t ht)
    rw [intervalIntegral.integral_add (hInt_dMass.const_mul (γ / 2)) ((hInt_Is.const_mul s).const_mul (2 * q)),
        intervalIntegral.integral_const_mul, hdMass_zero, mul_zero, zero_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hdiv := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le)
    have hL : (1 / T) * (2 * q * (s * ∫ t in (0 : ℝ)..T, I_s t)) = 2 * q * (s * timeAvg T I_s) := by
      unfold timeAvg; ring
    have hR : (1 / T) * (T * B_val) = B_val := by field_simp [hT.ne']
    linarith
  have hpos := hsign_avg 1 (by norm_num)
  have hneg := hsign_avg (-1) (by norm_num)
  have habs : 2 * q * |timeAvg T I_s| ≤ B_val := by
    rcases le_or_gt 0 (timeAvg T I_s) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  have h2q : 0 < 2 * q := by positivity
  calc |timeAvg T I_s|
      = (1 / (2 * q)) * (2 * q * |timeAvg T I_s|) := by field_simp [h2q.ne']
    _ ≤ (1 / (2 * q)) * B_val := mul_le_mul_of_nonneg_left habs (by positivity)

/-- **Theorem 6(b) Steps 1–3 (Superconducting-banks supercurrent ceiling directly from (TDGL-1))**:
From the static-`A` weak TDGL equation (TDGL-1) tested against `χ² ψ(t)` (with `χ = 0` on `Γ₀ ∪ Γ₁`
and `χ² ∇θ = q ∇w`), `T`-periodicity `Massχ T = Massχ 0`, the mixed Rayleigh–Ritz lower bound
`lam_mix`, and the parabolic maximum principle `|ψ(t)|² ≤ M_∞²` (O.3), we prove:
`|timeAvg T I_s| ≤ (1 / (2 q)) ∫_Ω Φ_{M_∞²}(χ² (α - lam_mix + |∇θ|_M²) + |∇χ|_M², χ² β) dV`. -/
theorem tdgl_banks_supercurrent_ceiling {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {T γ M_inf_sq lam_mix q : ℝ}
    (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq) (hq : 0 < q)
    (χ θ w : WeakH1LinfR D.Ω)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i)
    (ψ : ℝ → WeakH1LinfC D.Ω)
    (Massχ dMassχ Robχ : ℝ → ℝ)
    (hMass_eq : ∀ t ∈ Icc (0 : ℝ) T, Massχ t = ∫ x in D.Ω, χ.val x ^ 2 * ‖(ψ t).val x‖ ^ 2)
    (hMass_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt Massχ (dMassχ t) t)
    (hMass_per : Massχ T = Massχ 0)
    (hInt_dMass : IntervalIntegrable dMassχ volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) volume 0 T)
    (hψ_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq)
    -- Weak TDGL equation (TDGL-1) tested against `χ² ψ(t)` (real part; scalar potential canceled by `tdgl_scalar_potential_cancels`)
    (hTDGL_χ : ∀ t ∈ Icc (0 : ℝ) T,
      (γ / 2) * dMassχ t +
      (∫ x in D.Ω, (χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) +
        2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re)))) +
      Robχ t =
      ∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2)
    -- Mixed Rayleigh–Ritz lower bound for the gauge-shifted state `e^{-i s θ} χ ψ(t)` (`s = ±1`)
    (hRR_χ : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, s ^ 2 = 1 →
      lam_mix * Massχ t ≤
      (∫ x in D.Ω, matNormSqC (C.M x) (fun i =>
        (χ.val x : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
        ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * ((s * θ.grad x i : ℝ) : ℂ)) * (ψ t).val x)) + Robχ t) :
    |timeAvg T (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x))| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  let I_s : ℝ → ℝ := fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)
  let B_val : ℝ := ∫ x in D.Ω,
    phiM M_inf_sq
      (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
      (χ.val x ^ 2 * C.β x)
  have hI_χg := integrable_matNormSqR C χ.memLp_grad
  have hI_θg := integrable_matNormSqR C θ.memLp_grad
  have hI_χ2θg : Integrable (fun x => χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) (volume.restrict D.Ω) := by
    refine (hI_θg.const_mul (χ.bound ^ 2)).mono ((χ.memLp_val.aestronglyMeasurable.pow 2).mul hI_θg.aestronglyMeasurable) ?_
    filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
    have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (θ.grad x)
    have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
    rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
    exact mul_le_mul_of_nonneg_right hχ2 hnn
  have ha_int : Integrable (fun x => χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) +
      matNormSqR (C.M x) (χ.grad x)) (volume.restrict D.Ω) := by
    have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    have hαl : Integrable (fun x => χ.val x ^ 2 * (C.α x - lam_mix)) (volume.restrict D.Ω) := by
      refine MemLp.integrable one_le_two (MemLp.of_bound
        ((χ.memLp_val.aestronglyMeasurable.pow 2).mul (C.α_meas.sub aestronglyMeasurable_const))
        (χ.bound ^ 2 * (C.α_bound + |lam_mix|)) ?_)
      filter_upwards [χ.ae_le, C.α_ae_le] with x hχx hα
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x))]
      exact mul_le_mul hχ2 (le_trans (abs_sub _ _) (add_le_add hα le_rfl)) (abs_nonneg _) (sq_nonneg _)
    refine ((hαl.add hI_χ2θg).add hI_χg).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
  have hI_phi : Integrable (fun x => phiM M_inf_sq
      (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
      (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
    have hb_m : AEStronglyMeasurable (fun x => χ.val x ^ 2 * C.β x) (volume.restrict D.Ω) :=
      (χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas
    have hphi_m : AEStronglyMeasurable (fun x => phiM M_inf_sq
        (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
      unfold phiM
      let fa := ha_int.aestronglyMeasurable.mk _
      let fb := hb_m.mk _
      have hm : Measurable (fun x => if fa x ≤ 0 then (0 : ℝ)
          else if fa x ≤ 2 * fb x * M_inf_sq then fa x ^ 2 / (4 * fb x)
          else fa x * M_inf_sq - fb x * M_inf_sq ^ 2) :=
        Measurable.ite (measurableSet_le ha_int.aestronglyMeasurable.measurable_mk measurable_const) measurable_const
          (Measurable.ite (measurableSet_le ha_int.aestronglyMeasurable.measurable_mk
            ((measurable_const.mul hb_m.measurable_mk).mul measurable_const))
            ((ha_int.aestronglyMeasurable.measurable_mk.pow_const 2).div (measurable_const.mul hb_m.measurable_mk))
            ((ha_int.aestronglyMeasurable.measurable_mk.mul measurable_const).sub (hb_m.measurable_mk.mul measurable_const)))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [ha_int.aestronglyMeasurable.ae_eq_mk, hb_m.ae_eq_mk] with x h1 h2; rw [h1, h2]
    refine (ha_int.norm.const_mul M_inf_sq).mono hphi_m ?_
    filter_upwards [C.β_ae_bounds] with x hβ
    have hb_nn : 0 ≤ χ.val x ^ 2 * C.β x := mul_nonneg (sq_nonneg _) (le_trans C.β_min_pos.le hβ.1)
    have hnn := phiM_nonneg (a := χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
    have hle := phiM_le_mul_pos (a := χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
    have hmax : max (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) 0 ≤
        |χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)| :=
      max_le (le_abs_self _) (abs_nonneg _)
    nlinarith
  have hpt_t : ∀ (s : ℝ), s ^ 2 = 1 → ∀ t ∈ Icc (0 : ℝ) T,
      (γ / 2) * dMassχ t + 2 * q * (s * I_s t) ≤ B_val := by
    intro s hs2 t ht
    have hrel_all : ∀ᵐ x ∂volume.restrict D.Ω, ∀ i : Fin d, χ.val x ^ 2 * θ.grad x i = q * w.grad x i :=
      ae_all_iff.mpr hrel
    have hexp_ae : ∀ᵐ x ∂volume.restrict D.Ω,
        matNormSqC (C.M x) (fun i =>
          (χ.val x : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
          ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * ((s * θ.grad x i : ℝ) : ℂ)) * (ψ t).val x) =
        (χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) +
          2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re))) +
        (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) * ‖(ψ t).val x‖ ^ 2 -
        2 * q * s * vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x) := by
      filter_upwards [C.M_elliptic, hrel_all] with x hMx hrx
      have h1 := covGradShift_expand hMx.1 (χ.val x) (χ.grad x) (fun i => s * θ.grad x i) ((ψ t).val x) (covGrad C.A (ψ t).val (ψ t).grad x)
      have hθM : matNormSqR (C.M x) (fun i => s * θ.grad x i) = matNormSqR (C.M x) (θ.grad x) := by
        rw [matNormSqR_smul, hs2, one_mul]
      have hdot : χ.val x ^ 2 * (∑ i : Fin d, (s * θ.grad x i) * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im)) =
          q * s * vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x) := by
        unfold vecDotR supercurrent
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        have hri := hrx i
        calc χ.val x ^ 2 * (s * θ.grad x i * ∑ j, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im)
            = s * (χ.val x ^ 2 * θ.grad x i) * ∑ j, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im := by ring
          _ = s * (q * w.grad x i) * ∑ j, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im := by rw [hri]
          _ = _ := by ring
      rw [h1, hθM]; linarith
    have hI_D := integrable_matNormSqC C (memLp_covGrad C (ψ t).toWeakH1C)
    have hI_χ2D : Integrable (fun x => χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x)) (volume.restrict D.Ω) := by
      refine (hI_D.const_mul (χ.bound ^ 2)).mono ((χ.memLp_val.aestronglyMeasurable.pow 2).mul hI_D.aestronglyMeasurable) ?_
      filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
      have hnn := matNormSqC_nonneg C.m_min_pos.le hMx (covGrad C.A (ψ t).val (ψ t).grad x)
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      exact mul_le_mul_of_nonneg_right hχ2 hnn
    have hI_cross : Integrable (fun x => 2 * χ.val x * (∑ i : Fin d, χ.grad x i *
        (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re))) (volume.restrict D.Ω) := by
      have hu : ∀ i, MemLp (fun x => 2 * χ.val x * χ.grad x i) 2 (volume.restrict D.Ω) := fun i =>
        memLp_mul_of_ae_bound_R (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) χ.bound_nonneg)
          (χ.memLp_val.aestronglyMeasurable.const_mul 2)
          (by filter_upwards [χ.ae_le] with x hx; rw [abs_mul, abs_of_pos two_pos]; linarith)
          (χ.memLp_grad i)
      have hv : ∀ j, MemLp (fun x => (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re) 2 (volume.restrict D.Ω) := fun j =>
        Complex.reCLM.comp_memLp' (memLp_mul_of_ae_bound_C (ψ t).bound_nonneg
          (Complex.conjCLE.continuous.comp_aestronglyMeasurable (ψ t).memLp_val.aestronglyMeasurable)
          (by filter_upwards [(ψ t).ae_le] with x hx; simpa using hx)
          (memLp_covGrad C (ψ t).toWeakH1C j))
      refine (integrable_matInnerR C hu hv).congr (ae_of_all _ fun x => ?_)
      dsimp only; unfold matInnerR
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => by ring
    have hI_gψ : Integrable (fun x => (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) *
        ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine ((hI_χg.add hI_χ2θg).const_mul ((ψ t).bound ^ 2)).mono
        (((hI_χg.add hI_χ2θg).aestronglyMeasurable).mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
      filter_upwards [C.M_elliptic, (ψ t).ae_le] with x hMx hψx
      have hnn := add_nonneg (matNormSqR_nonneg C.m_min_pos.le hMx (χ.grad x))
        (mul_nonneg (sq_nonneg (χ.val x)) (matNormSqR_nonneg C.m_min_pos.le hMx (θ.grad x)))
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      dsimp only [Pi.add_apply]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg ‖(ψ t).val x‖)),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (ψ t).bound) hnn)]
      nlinarith
    have hI_J := integrable_supercurrent_dot C (ψ t) w.memLp_grad
    have hInt_shift : ∫ x in D.Ω, matNormSqC (C.M x) (fun i =>
          (χ.val x : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
          ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * ((s * θ.grad x i : ℝ) : ℂ)) * (ψ t).val x) =
        (∫ x in D.Ω, (χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) +
          2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re)))) +
        (∫ x in D.Ω, (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) * ‖(ψ t).val x‖ ^ 2) -
        2 * q * (s * I_s t) := by
      have hsub := integral_sub ((hI_χ2D.add hI_cross).add hI_gψ) (hI_J.const_mul (2 * q * s))
      have hadd := integral_add (hI_χ2D.add hI_cross) hI_gψ
      dsimp only [Pi.add_apply, Pi.sub_apply] at hsub hadd
      rw [integral_congr_ae hexp_ae, hsub, hadd, integral_const_mul]
      dsimp only [I_s]; ring
    have hI_χ2ψ2 : Integrable (fun x => χ.val x ^ 2 * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        ((χ.memLp_val.aestronglyMeasurable.pow 2).mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2))
        (χ.bound ^ 2 * (ψ t).bound ^ 2) ?_)
      filter_upwards [χ.ae_le, (ψ t).ae_le] with x hχx hψx
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul hχ2 hψ2 (sq_nonneg _) (sq_nonneg _)
    have hI_A : Integrable (fun x => (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) +
        matNormSqR (C.M x) (χ.grad x)) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine (ha_int.norm.const_mul ((ψ t).bound ^ 2)).mono
        (ha_int.aestronglyMeasurable.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
      filter_upwards [(ψ t).ae_le] with x hx
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (ψ t).bound) (norm_nonneg _)), Real.norm_eq_abs]
      nlinarith [abs_nonneg (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))]
    have hI_B : Integrable (fun x => (χ.val x ^ 2 * C.β x) * (‖(ψ t).val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        (((χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas).mul (((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2).pow 2))
        (χ.bound ^ 2 * |C.β_max| * ((ψ t).bound ^ 2) ^ 2) ?_)
      filter_upwards [χ.ae_le, C.β_ae_bounds, (ψ t).ae_le] with x hχx hβ hx
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
      have hβ_abs : |C.β x| ≤ |C.β_max| := by
        rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x)), abs_of_nonneg (sq_nonneg (‖(ψ t).val x‖ ^ 2))]
      exact mul_le_mul (mul_le_mul hχ2 hβ_abs (abs_nonneg _) (sq_nonneg _)) (by nlinarith [sq_nonneg ‖(ψ t).val x‖]) (sq_nonneg _) (by positivity)
    have hI_quad := hI_A.sub hI_B
    have hI_rhs : Integrable (fun x => χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine ((hI_quad.sub hI_gψ).add (hI_χ2ψ2.const_mul lam_mix)).congr (ae_of_all _ fun x => by
        dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
    have hquad_eq : ∫ x in D.Ω, ((χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) * ‖(ψ t).val x‖ ^ 2 - (χ.val x ^ 2 * C.β x) * (‖(ψ t).val x‖ ^ 2) ^ 2) =
        (∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) +
        (∫ x in D.Ω, (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) * ‖(ψ t).val x‖ ^ 2) -
        lam_mix * Massχ t := by
      have hadd := integral_add hI_rhs hI_gψ
      have hsub := integral_sub (hI_rhs.add hI_gψ) (hI_χ2ψ2.const_mul lam_mix)
      dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
      rw [hMass_eq t ht, ← integral_const_mul, ← hadd, ← hsub]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
    have hstep1 : (γ / 2) * dMassχ t + 2 * q * (s * I_s t) ≤
        ∫ x in D.Ω, ((χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) * ‖(ψ t).val x‖ ^ 2 - (χ.val x ^ 2 * C.β x) * (‖(ψ t).val x‖ ^ 2) ^ 2) := by
      linarith [hTDGL_χ t ht, hRR_χ t ht s hs2, hInt_shift, hquad_eq]
    refine le_trans hstep1 (integral_mono_ae hI_quad hI_phi ?_)
    filter_upwards [C.β_ae_bounds, hψ_le t ht] with x hβ hx
    exact quad_le_phiM (mul_nonneg (sq_nonneg _) (le_trans C.β_min_pos.le hβ.1)) (sq_nonneg _) hx
  have hdMass_zero : ∫ t in (0 : ℝ)..T, dMassχ t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hMass_deriv hInt_dMass, hMass_per, sub_self]
  have hsign_avg : ∀ s : ℝ, s ^ 2 = 1 → 2 * q * (s * timeAvg T I_s) ≤ B_val := by
    intro s hs2
    have hint := intervalIntegral.integral_mono_on hT.le
      ((hInt_dMass.const_mul (γ / 2)).add ((hInt_Is.const_mul s).const_mul (2 * q)))
      intervalIntegrable_const (fun t ht => hpt_t s hs2 t ht)
    rw [intervalIntegral.integral_add (hInt_dMass.const_mul (γ / 2)) ((hInt_Is.const_mul s).const_mul (2 * q)),
        intervalIntegral.integral_const_mul, hdMass_zero, mul_zero, zero_add,
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint
    have hdiv := mul_le_mul_of_nonneg_left hint (one_div_nonneg.mpr hT.le)
    have hL : (1 / T) * (2 * q * (s * ∫ t in (0 : ℝ)..T, I_s t)) = 2 * q * (s * timeAvg T I_s) := by
      unfold timeAvg; ring
    have hR : (1 / T) * (T * B_val) = B_val := by field_simp [hT.ne']
    linarith
  have hpos := hsign_avg 1 (by norm_num)
  have hneg := hsign_avg (-1) (by norm_num)
  have habs : 2 * q * |timeAvg T I_s| ≤ B_val := by
    rcases le_or_gt 0 (timeAvg T I_s) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  have h2q : 0 < 2 * q := by positivity
  calc |timeAvg T I_s|
      = (1 / (2 * q)) * (2 * q * |timeAvg T I_s|) := by field_simp [h2q.ne']
    _ ≤ (1 / (2 * q)) * B_val := mul_le_mul_of_nonneg_left habs (by positivity)

/-- **Theorem 6(a) End-to-End (`thm:tdgl` (a), eq. (T6a))**: Given the tested weak TDGL mass
identity (with the explicit Robin boundary integral on `Γ_R`), `T`-periodicity, the NSN
Rayleigh–Ritz lower bound `lam_nsn`, parabolic modulus bound `‖ψ(t)‖² ≤ M_∞²`, weak `σ`-harmonic
potential `w`, equipotential contacts, `T`-periodic magnetic flux `F_A`, and weak charge
conservation, derives the time-averaged supercurrent ceiling `I_bound` and proves all four
voltage and Joule-dissipation floors of (T6a). -/
theorem thm_tdgl_a_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T γ M_inf_sq lam_nsn q : ℝ}
    (hσ_pos : 0 < σ_min) (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq) (hq : 0 < q)
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    {w : WeakH1LinfR D.Ω} (hw : IsHarmonicPotential D σ tr w)
    (hG_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (ψ : ℝ → WeakH1LinfC D.Ω) (A dA : ℝ → Ed d → Fin d → ℝ)
    (hA_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin d, AEStronglyMeasurable (fun x => A t x i) (volume.restrict D.Ω))
    (hA_bd : ∀ t ∈ Icc (0 : ℝ) T, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A t x i| ≤ B)
    (Φ_el : ℝ → WeakH1R D.Ω) (V I F_A Mass dMass : ℝ → ℝ)
    (hMass_eq : ∀ t ∈ Icc (0 : ℝ) T, Mass t = ∫ x in D.Ω, ‖(ψ t).val x‖ ^ 2)
    (hMass_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt Mass (dMass t) t)
    (hMass_per : Mass T = Mass 0)
    (hInt_dMass : IntervalIntegrable dMass volume 0 T)
    (hψ_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq)
    (hTDGL : ∀ t ∈ Icc (0 : ℝ) T,
      (γ / 2) * dMass t +
      (∫ x in D.Ω, matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x)) +
      (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf) =
      ∫ x in D.Ω, (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2)
    (hRR : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, s ^ 2 = 1 →
      lam_nsn * Mass t ≤
      (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift (A t) (fun x i => (s * q) * w.grad x i) (ψ t).val (ψ t).grad x)) +
      (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf))
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₀ (Φ_el t) (V t))
    (hΦ1 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₁ (Φ_el t) 0)
    (hI_wΦ : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) ((Φ_el t).grad x)) (volume.restrict D.Ω))
    (hI_wdA : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (dA t x)) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) (volume.restrict D.Ω))
    (hFA_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F_A (∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) t)
    (hFA_per : F_A T = F_A 0)
    (hInt_dA : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) volume 0 T)
    (hInt_V : IntervalIntegrable V volume 0 T)
    (hInt_I : IntervalIntegrable I volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)) volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) volume 0 T)
    (hCharge : ∀ t ∈ Icc (0 : ℝ) T,
      I t = (∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)) +
        ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (fun i => -((Φ_el t).grad x i) - dA t x i)) :
    let I_bound := (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x)
    let R_n := (conductance D.Ω σ w.toWeakH1R)⁻¹
    let P_Joule := fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)
    R_n * (timeAvg T I - I_bound) ≤ timeAvg T V ∧
    R_n * max (|timeAvg T I| - I_bound) 0 ≤ |timeAvg T V| ∧
    (timeAvg T V) ^ 2 / R_n ≤ timeAvg T P_Joule ∧
    R_n * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
  have hIs_bd := tdgl_nsn_supercurrent_ceiling hT hM0 hq w ψ A hA_meas hA_bd
    Mass dMass (fun t => ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf)
    hMass_eq hMass_deriv hMass_per hInt_dMass hInt_Is hψ_le hTDGL hRR
  exact thm_tdgl_a hσ_pos hT hσ_ell hw hG_pos hI_ww Φ_el dA V I
    (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)) F_A
    hΦ0 hΦ1 hI_wΦ hI_wdA hI_E hFA_deriv hFA_per hInt_dA hInt_V hInt_I hInt_Is hInt_PJ hCharge hIs_bd

/-- **Theorem 6(b) End-to-End (`thm:tdgl` (b), eqs. (T6b)–(T6b'))**: Derives the superconducting-banks
supercurrent ceiling `I_bound` directly from `(TDGL-1)` via `tdgl_banks_supercurrent_ceiling` and
proves the power-dissipation floor (T6b) and galvanostatic voltage floor (T6b') with ZERO assumed
supercurrent ceiling! -/
theorem thm_tdgl_b_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T γ M_inf_sq lam_mix q : ℝ}
    (hσ_pos : 0 < σ_min) (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq) (hq : 0 < q)
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    (χ θ w : WeakH1LinfR D.Ω)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i)
    (hGw_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (ψ : ℝ → WeakH1LinfC D.Ω) (E : ℝ → Ed d → Fin d → ℝ)
    (I V P_relax F_GL dF_GL Massχ dMassχ Robχ : ℝ → ℝ)
    (hMass_eq : ∀ t ∈ Icc (0 : ℝ) T, Massχ t = ∫ x in D.Ω, χ.val x ^ 2 * ‖(ψ t).val x‖ ^ 2)
    (hMass_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt Massχ (dMassχ t) t)
    (hMass_per : Massχ T = Massχ 0)
    (hInt_dMass : IntervalIntegrable dMassχ volume 0 T)
    (hψ_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq)
    (hTDGL_χ : ∀ t ∈ Icc (0 : ℝ) T,
      (γ / 2) * dMassχ t +
      (∫ x in D.Ω, (χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) +
        2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re)))) +
      Robχ t =
      ∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2)
    (hRR_χ : ∀ t ∈ Icc (0 : ℝ) T, ∀ s : ℝ, s ^ 2 = 1 →
      lam_mix * Massχ t ≤
      (∫ x in D.Ω, matNormSqC (C.M x) (fun i =>
        (χ.val x : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
        ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * ((s * θ.grad x i : ℝ) : ℂ)) * (ψ t).val x)) + Robχ t)
    (hI_in : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (E t x)) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (E t x)) (volume.restrict D.Ω))
    (hInt_In : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x)) volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)) volume 0 T)
    (hInt_I : IntervalIntegrable I volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) volume 0 T)
    (hInt_IV : IntervalIntegrable (fun t => I t * V t) volume 0 T)
    (hInt_Pr : IntervalIntegrable P_relax volume 0 T)
    (hInt_dF : IntervalIntegrable dF_GL volume 0 T)
    (hPr_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ P_relax t)
    (hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F_GL (dF_GL t) t)
    (hF_per : F_GL T = F_GL 0)
    (hCharge : ∀ t ∈ Icc (0 : ℝ) T,
      I t = (∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) +
        ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x))
    (hBalance : ∀ t ∈ Icc (0 : ℝ) T,
      (1 / 2 : ℝ) * dF_GL t + P_relax t + (∫ x in D.Ω, matNormSqR (σ x) (E t x)) = I t * V t) :
    let I_bound := (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (C.α x - lam_mix + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x)
    let R_w := (conductance D.Ω σ w.toWeakH1R)⁻¹
    let P_Joule := fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)
    (timeAvg T (fun t => I t * V t) = timeAvg T P_relax + timeAvg T P_Joule) ∧
    (R_w * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T (fun t => I t * V t)) ∧
    (∀ I₀ : ℝ, 0 < I₀ → (∀ t ∈ Icc (0 : ℝ) T, I t = I₀) → IntervalIntegrable V volume 0 T →
      R_w * (max (I₀ - I_bound) 0) ^ 2 / I₀ ≤ timeAvg T V) := by
  have hIs_bd := tdgl_banks_supercurrent_ceiling hT hM0 hq χ θ w hrel ψ
    Massχ dMassχ Robχ hMass_eq hMass_deriv hMass_per hInt_dMass hInt_Is hψ_le hTDGL_χ hRR_χ
  exact thm_tdgl_b hσ_pos hT hσ_ell w hGw_pos hI_ww E I
    (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x))
    V P_relax F_GL dF_GL hI_in hI_E hInt_In hInt_PJ hInt_I hInt_Is hInt_IV hInt_Pr hInt_dF
    hPr_nn hF_deriv hF_per hCharge hBalance hIs_bd

end SuperconductorCurrentLaw
