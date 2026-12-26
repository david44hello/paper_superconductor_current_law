-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem1
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 6: Dynamic 3D TDGL Exact Voltage and Dissipation Floors (`thm:tdgl`)

Proves both parts of Theorem 6:
- **Algebraic Cancellation & Space-Time Cauchy–Schwarz**:
  - `tdgl_scalar_potential_cancels`: `Re(γ χ² ψ* (∂_t ψ + i Φ_el ψ)) = γ χ² Re(ψ* ∂_t ψ)` (scalar
    potential `Φ_el` cancels identically!).
  - `tdgl_temporal_gauge_algebra`: exact pointwise algebraic identity of Step 6 connecting
    `Re(u* · M ∂_t u)` to `Re((D(D_t ψ))* · M Dψ) + J_s · E`.
  - `space_time_cauchy_schwarz`: `(timeAvg T (fun t => ∫_Ω ∇w · σ E(t)))² ≤ G_σ * timeAvg T (fun t => ∫_Ω E(t) · σ E(t))`.
- **Theorem 6(a) (`thm_tdgl_a`, eq. (T6a))**: NSN normal-metal or Robin contacts — exact linear
  Ohmic voltage floors `overline{V} ≥ R_n (overline{I} - I_bound)` and
  `|overline{V}| ≥ R_n (|overline{I}| - I_bound)_+`, plus exact Joule dissipation floor
  `overline{P_Joule} ≥ overline{V}² / R_n ≥ R_n (|overline{I}| - I_bound)_+²` amid arbitrary moving
  3D vortices, phase slips, and time-varying `A(x, t)`.
- **Theorem 6(b) (`thm_tdgl_b`, eqs. (T6b)–(T6b'))**: Superconducting banks with static `A` —
  exact power-dissipation identity & floor
  `overline{I · V} = overline{P_relax} + overline{P_Joule} ≥ R_w (|overline{I}| - I_bound)_+²`,
  and galvanostatic voltage floor `overline{V} ≥ R_w (I - I_bound)_+² / I` for constant `I > 0`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Pointwise TDGL Identities & Space-Time Cauchy–Schwarz -/

/-- **Step 1 Cancellation**: The electric scalar potential `i γ χ² Φ_el |ψ|²` is purely imaginary
and cancels identically when taking real parts of `γ χ² ψ* D_t ψ`! -/
theorem tdgl_scalar_potential_cancels (γ χ Φ_el : ℝ) (ψ dtψ : ℂ) :
    ((γ : ℂ) * ((χ ^ 2 : ℝ) : ℂ) * star ψ * (dtψ + Complex.I * (Φ_el : ℂ) * ψ)).re =
    γ * χ ^ 2 * (star ψ * dtψ).re := by
  have hψ2 : (starRingEnd ℂ) ψ * ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  have hexp : (γ : ℂ) * ((χ ^ 2 : ℝ) : ℂ) * star ψ * (dtψ + Complex.I * (Φ_el : ℂ) * ψ) =
      ((γ * χ ^ 2 : ℝ) : ℂ) * (star ψ * dtψ) +
      Complex.I * (((γ * χ ^ 2 * Φ_el * ‖ψ‖ ^ 2 : ℝ) : ℂ)) := by
    simp only [Complex.star_def]
    calc (γ : ℂ) * ((χ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) ψ * (dtψ + Complex.I * (Φ_el : ℂ) * ψ)
        = ((γ * χ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) ψ * dtψ) +
          Complex.I * ((γ : ℂ) * ((χ ^ 2 : ℝ) : ℂ) * (Φ_el : ℂ) * ((starRingEnd ℂ) ψ * ψ)) := by push_cast; ring
      _ = _ := by rw [hψ2]; push_cast; ring
  rw [hexp, Complex.add_re, Complex.re_ofReal_mul, mul_comm Complex.I, Complex.re_ofReal_mul]
  simp

/-- **Step 6 Temporal-Gauge Algebraic Identity**: With `u = e^{i Λ} Dψ` and
`∂_t u = e^{i Λ} (D(D_t ψ) - i (∇Φ_el) ψ)` and `E = -∇Φ_el` (static `A`),
`Re(u* · M ∂_t u) = Re((D(D_t ψ))* · M Dψ) + J_s · E` identically! -/
theorem tdgl_temporal_gauge_algebra {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (Λ : ℝ) (ψ : ℂ) (Dψ D_Dtψ : Fin d → ℂ) (gΦ : Fin d → ℝ) :
    let eΛ : ℂ := Complex.exp (Complex.I * (Λ : ℂ))
    let u : Fin d → ℂ := fun i => eΛ * Dψ i
    let dtu : Fin d → ℂ := fun i => eΛ * (D_Dtψ i - Complex.I * (gΦ i : ℂ) * ψ)
    (matInnerC M u dtu).re =
      (matInnerC M D_Dtψ Dψ).re +
      ∑ i : Fin d, (-gΦ i) * (∑ j : Fin d, M i j * (star ψ * Dψ j).im) := by
  dsimp only
  set eΛ := Complex.exp (Complex.I * (Λ : ℂ))
  have hunit : star eΛ * eΛ = 1 := by
    have hn : ‖eΛ‖ = 1 := by dsimp only [eΛ]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
  have h1 : matInnerC M (fun i => eΛ * Dψ i) (fun i => eΛ * (D_Dtψ i - Complex.I * (gΦ i : ℂ) * ψ)) =
      matInnerC M Dψ (fun i => D_Dtψ i - Complex.I * (gΦ i : ℂ) * ψ) := by
    rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc, hunit, one_mul]
  rw [h1]
  have hsplit : (fun i => D_Dtψ i - Complex.I * (gΦ i : ℂ) * ψ) =
      fun i => D_Dtψ i + (-Complex.I * (gΦ i : ℂ) * ψ) := by ext i; ring
  rw [hsplit, matInnerC_add_right, Complex.add_re, matInnerC_conj_symm hM Dψ D_Dtψ]
  congr 1
  rw [matInnerC_conj_symm hM Dψ (fun i => -Complex.I * (gΦ i : ℂ) * ψ)]
  unfold matInnerC
  simp only [Complex.re_sum, Complex.star_def, map_mul, map_neg, Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hterm : (- -Complex.I * (gΦ i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * Dψ j).re =
      -gΦ i * (M i j * ((starRingEnd ℂ) ψ * Dψ j).im) := by
    have : - -Complex.I * (gΦ i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * Dψ j =
        ((gΦ i * M i j : ℝ) : ℂ) * (Complex.I * ((starRingEnd ℂ) ψ * Dψ j)) := by push_cast; ring
    rw [this, Complex.re_ofReal_mul]
    simp [Complex.mul_re]; ring
  exact hterm

/-- **Space-Time Cauchy–Schwarz Inequality**: For symmetric elliptic `σ`, time-independent `∇w ∈ L²(Ω)`,
and time-dependent electric field `E(t, x)`,
`(timeAvg T (fun t => ∫_Ω ∇w · σ E(t)))² ≤ (∫_Ω ∇w · σ ∇w) * timeAvg T (fun t => ∫_Ω E(t) · σ E(t))`. -/
theorem space_time_cauchy_schwarz {d : ℕ} {Ω : Set (Ed d)}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T : ℝ}
    (hσ_pos : 0 < σ_min) (hT : 0 < T)
    (hσ_ell : ∀ᵐ x ∂volume.restrict Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    (gw : Ed d → Fin d → ℝ) (E : ℝ → Ed d → Fin d → ℝ)
    (hI_gw : Integrable (fun x => matNormSqR (σ x) (gw x)) (volume.restrict Ω))
    (hI_in : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (gw x) (E t x)) (volume.restrict Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (E t x)) (volume.restrict Ω))
    (hInt_t_in : IntervalIntegrable (fun t => ∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) volume 0 T)
    (hInt_t_E : IntervalIntegrable (fun t => ∫ x in Ω, matNormSqR (σ x) (E t x)) volume 0 T) :
    (timeAvg T (fun t => ∫ x in Ω, matInnerR (σ x) (gw x) (E t x))) ^ 2 ≤
    (∫ x in Ω, matNormSqR (σ x) (gw x)) *
      timeAvg T (fun t => ∫ x in Ω, matNormSqR (σ x) (E t x)) := by
  set A := timeAvg T (fun t => ∫ x in Ω, matInnerR (σ x) (gw x) (E t x))
  set G := ∫ x in Ω, matNormSqR (σ x) (gw x)
  set P := timeAvg T (fun t => ∫ x in Ω, matNormSqR (σ x) (E t x))
  -- For every `λ : ℝ`, `0 ≤ timeAvg T (fun t => ∫_Ω |E(t) + λ ∇w|_σ²) = P + 2 λ A + λ² G`!
  have hquad : ∀ lam : ℝ, 0 ≤ G * lam ^ 2 + 2 * A * lam + P := by
    intro lam
    have hpt_t : ∀ t ∈ Icc (0 : ℝ) T,
        0 ≤ (∫ x in Ω, matNormSqR (σ x) (E t x)) +
            2 * lam * (∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) +
            lam ^ 2 * G := by
      intro t ht
      have hnn : 0 ≤ ∫ x in Ω, (matNormSqR (σ x) (E t x) +
          2 * lam * matInnerR (σ x) (gw x) (E t x) + lam ^ 2 * matNormSqR (σ x) (gw x)) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [hσ_ell] with x hσx
        have h1 := matNormSqR_nonneg hσ_pos.le hσx (fun i => E t x i + lam * gw x i)
        have hexp : matNormSqR (σ x) (fun i => E t x i + lam * gw x i) =
            matNormSqR (σ x) (E t x) + 2 * lam * matInnerR (σ x) (gw x) (E t x) +
            lam ^ 2 * matNormSqR (σ x) (gw x) := by
          unfold matNormSqR
          rw [matInnerR_add_left, matInnerR_add_right, matInnerR_add_right,
              matInnerR_smul_left, matInnerR_smul_right, matInnerR_smul_left, matInnerR_smul_right,
              matInnerR_symm hσx.1 (E t x) (gw x)]
          ring
        change 0 ≤ matNormSqR (σ x) (E t x) + 2 * lam * matInnerR (σ x) (gw x) (E t x) + lam ^ 2 * matNormSqR (σ x) (gw x)
        linarith
      have hsplit : ∫ x in Ω, (matNormSqR (σ x) (E t x) +
            2 * lam * matInnerR (σ x) (gw x) (E t x) + lam ^ 2 * matNormSqR (σ x) (gw x)) =
          (∫ x in Ω, matNormSqR (σ x) (E t x)) +
          2 * lam * (∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) +
          lam ^ 2 * G := by
        have ha1 := integral_add (hI_E t ht) ((hI_in t ht).const_mul (2 * lam))
        have ha2 := integral_add ((hI_E t ht).add ((hI_in t ht).const_mul (2 * lam))) (hI_gw.const_mul (lam ^ 2))
        dsimp only [Pi.add_apply] at ha1 ha2
        rw [ha2, ha1, integral_const_mul, integral_const_mul]
      linarith
    have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
        ((∫ x in Ω, matNormSqR (σ x) (E t x)) +
         2 * lam * (∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) + lam ^ 2 * G) :=
      intervalIntegral.integral_nonneg hT.le fun t ht => hpt_t t ht
    have htsplit : ∫ t in (0 : ℝ)..T,
        ((∫ x in Ω, matNormSqR (σ x) (E t x)) +
         2 * lam * (∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) + lam ^ 2 * G) =
        (∫ t in (0 : ℝ)..T, ∫ x in Ω, matNormSqR (σ x) (E t x)) +
        2 * lam * (∫ t in (0 : ℝ)..T, ∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) +
        lam ^ 2 * G * T := by
      rw [intervalIntegral.integral_add (hInt_t_E.add (hInt_t_in.const_mul (2 * lam))) intervalIntegrable_const,
          intervalIntegral.integral_add hInt_t_E (hInt_t_in.const_mul (2 * lam)),
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
      ring
    have hdiv : 0 ≤ (1 / T) * ((∫ t in (0 : ℝ)..T, ∫ x in Ω, matNormSqR (σ x) (E t x)) +
        2 * lam * (∫ t in (0 : ℝ)..T, ∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) + lam ^ 2 * G * T) :=
      mul_nonneg (by positivity) (by linarith)
    have heq : (1 / T) * ((∫ t in (0 : ℝ)..T, ∫ x in Ω, matNormSqR (σ x) (E t x)) +
        2 * lam * (∫ t in (0 : ℝ)..T, ∫ x in Ω, matInnerR (σ x) (gw x) (E t x)) + lam ^ 2 * G * T) =
        G * lam ^ 2 + 2 * A * lam + P := by
      dsimp only [A, P, timeAvg]; field_simp [hT.ne']; ring
    linarith
  have hG_nn : 0 ≤ G := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hσ_ell] with x hσx; exact matNormSqR_nonneg hσ_pos.le hσx _
  by_cases hG0 : G = 0
  · have hlin : ∀ lam : ℝ, 0 ≤ 2 * A * lam + P := fun lam => by simpa [hG0] using hquad lam
    have hA0 : A = 0 := by
      by_contra hne
      have hbad := hlin (-(P + 1) / (2 * A))
      have hmul : 2 * A * (-(P + 1) / (2 * A)) = -(P + 1) := by field_simp [hne]
      linarith
    simp [hG0, hA0]
  · have hGp : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
    have hmin := hquad (-A / G)
    have hsimp : G * (-A / G) ^ 2 + 2 * A * (-A / G) + P = (G * P - A ^ 2) / G := by
      field_simp [hGp.ne']; ring
    rw [hsimp, le_div_iff₀ hGp] at hmin
    linarith

/-! ## 2. Theorem 6(a): NSN Normal-Metal or Robin Contacts (`T6a`) -/

/-- Step 4 algebraic core of Theorem 6 (`eq:thm6_In`): from `I_bar = Is_bar + In_bar` and
`|Is_bar| ≤ I_bound`, deduce the signed, unsigned, and squared normal-current floors. -/
theorem tdgl_normal_current_floors {I_bar Is_bar In_bar I_bound : ℝ}
    (hcons : I_bar = Is_bar + In_bar) (hIs : |Is_bar| ≤ I_bound) :
    I_bar - I_bound ≤ In_bar ∧
    max (|I_bar| - I_bound) 0 ≤ |In_bar| ∧
    (max (|I_bar| - I_bound) 0) ^ 2 ≤ In_bar ^ 2 := by
  have h1 : Is_bar ≤ I_bound := (abs_le.mp hIs).2
  have h2 : -I_bound ≤ Is_bar := (abs_le.mp hIs).1
  have hsigned : I_bar - I_bound ≤ In_bar := by linarith
  have hmag : max (|I_bar| - I_bound) 0 ≤ |In_bar| := by
    apply max_le
    · rcases le_or_gt 0 I_bar with h | h
      · rw [abs_of_nonneg h]; linarith [le_abs_self In_bar]
      · rw [abs_of_neg h]; linarith [neg_le_abs In_bar]
    · exact abs_nonneg _
  have hsq : (max (|I_bar| - I_bound) 0) ^ 2 ≤ In_bar ^ 2 := by
    rw [← sq_abs In_bar]
    nlinarith [le_max_right (|I_bar| - I_bound) 0, abs_nonneg In_bar]
  exact ⟨hsigned, hmag, hsq⟩

/-- **Step 5 of Theorem 6(a)**: Testing weak `σ`-harmonicity of `w = ψ_harm^(σ)` against
`Φ̃ = Φ_el - V(t)(1 - w)` (vanishing on `Γ₀ ∪ Γ₁`) yields `-∫_Ω ∇w · σ ∇Φ_el = V(t) * G_σ`
with zero boundary-regularity assumptions (valid verbatim at sharp corners)! -/
theorem tdgl_ohmic_potential_identity {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max : ℝ}
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    {w : WeakH1LinfR D.Ω} (hw : IsHarmonicPotential D σ tr w)
    (Φ_el : WeakH1R D.Ω) {V : ℝ}
    (hΦ0 : HasConstTraceR tr D.Γ₀ Φ_el V) (hΦ1 : HasConstTraceR tr D.Γ₁ Φ_el 0)
    (hI_wΦ : Integrable (fun x => matInnerR (σ x) (w.grad x) (Φ_el.grad x)) (volume.restrict D.Ω))
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω)) :
    -(∫ x in D.Ω, matInnerR (σ x) (w.grad x) (Φ_el.grad x)) = V * conductance D.Ω σ w.toWeakH1R := by
  let c1 : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top 1
  let oneSub : WeakH1LinfR D.Ω := c1.sub w
  let VoneSub : WeakH1R D.Ω := {
    val := fun x => (-V) * oneSub.val x, grad := fun x i => (-V) * oneSub.grad x i,
    memLp_val := oneSub.memLp_val.const_mul (-V),
    memLp_grad := fun i => (oneSub.memLp_grad i).const_mul (-V),
    hasGrad := oneSub.hasGrad.smul (-V)
  }
  let Φtilde : WeakH1R D.Ω := {
    val := fun x => Φ_el.val x + VoneSub.val x,
    grad := fun x i => Φ_el.grad x i + VoneSub.grad x i,
    memLp_val := Φ_el.memLp_val.add VoneSub.memLp_val,
    memLp_grad := fun i => (Φ_el.memLp_grad i).add (VoneSub.memLp_grad i),
    hasGrad := Φ_el.hasGrad.add Φ_el.memLp_val VoneSub.memLp_val Φ_el.memLp_grad VoneSub.memLp_grad VoneSub.hasGrad
  }
  have hΦtilde_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) Φtilde := by
    have htr_c1 := tr.traceR_const 1 c1.toWeakH1R (ae_of_all _ fun _ => rfl)
    have htr_os : ∀ᵐ x ∂D.surf, tr.traceR oneSub.toWeakH1R x = 1 - tr.traceR w.toWeakH1R x := by
      have hadd := tr.traceR_add oneSub.toWeakH1R w.toWeakH1R c1.toWeakH1R
        (ae_of_all _ fun x => by change (1 : ℝ) = (1 - w.val x) + w.val x; ring)
      filter_upwards [hadd, htr_c1] with x h1 h2; linarith
    have htr_V := tr.traceR_smul (-V) oneSub.toWeakH1R VoneSub (ae_of_all _ fun _ => rfl)
    have htr_t := tr.traceR_add Φ_el VoneSub Φtilde (ae_of_all _ fun _ => rfl)
    have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceR Φtilde x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_t, ae_restrict_of_ae htr_V, ae_restrict_of_ae htr_os,
        hΦ0, hw.1.1] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]; ring
    have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceR Φtilde x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_t, ae_restrict_of_ae htr_V, ae_restrict_of_ae htr_os,
        hΦ1, hw.1.2] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]; ring
    exact ae_restrict_union h0 h1
  have hharm := hw.2.2 Φtilde hΦtilde_van
  have hsplit : ∫ x in D.Ω, matInnerR (σ x) (Φtilde.grad x) (w.grad x) =
      (∫ x in D.Ω, matInnerR (σ x) (w.grad x) (Φ_el.grad x)) +
      V * conductance D.Ω σ w.toWeakH1R := by
    unfold conductance
    rw [← integral_const_mul, ← integral_add hI_wΦ (hI_ww.const_mul V)]
    refine integral_congr_ae ?_
    filter_upwards [hσ_ell] with x hσx
    have hgv : Φtilde.grad x = fun i => Φ_el.grad x i + V * w.grad x i := by
      ext i; change Φ_el.grad x i + (-V) * (0 - w.grad x i) = _; ring
    rw [hgv, matInnerR_add_left, matInnerR_smul_left, matInnerR_symm hσx.1 (Φ_el.grad x) (w.grad x)]
    rfl
  linarith

/-- **Theorem 6(a) (`thm:tdgl` (a), eq. (T6a))**: Exact 3D TDGL Linear Ohmic Voltage Floor and
Joule-Dissipation Floor for NSN normal-metal / Robin contacts under arbitrary moving 3D vortices,
phase slips, and time-varying `A(x, t)`!
Given:
- the time-periodic TDGL energy-shift inequality on `[0, T]` yielding `|overline{I_s}| ≤ I_bound`,
- weak charge conservation `I(t) = I_s(t) + I_n(t)`,
- equipotential contacts `Φ_el(t)|_{Γ₀} = V(t)`, `Φ_el(t)|_{Γ₁} = 0` and `T`-periodic magnetic
  flux `F_A(t) = ∫_Ω ∇w · σ A(t)` (`F_A(T) = F_A(0)` with `F_A'(t) = ∫_Ω ∇w · σ ∂_t A(t)`),
we prove EVERY inequality in (T6a):
1. `overline{V} ≥ R_n * (overline{I} - I_bound)`
2. `|overline{V}| ≥ R_n * max (|overline{I}| - I_bound) 0`
3. `overline{P_Joule} ≥ overline{V}² / R_n ≥ R_n * (max (|overline{I}| - I_bound) 0)²`! -/
theorem thm_tdgl_a {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T : ℝ}
    (hσ_pos : 0 < σ_min) (hT : 0 < T)
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    {w : WeakH1LinfR D.Ω} (hw : IsHarmonicPotential D σ tr w)
    (hG_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (Φ_el : ℝ → WeakH1R D.Ω) (dA : ℝ → Ed d → Fin d → ℝ)
    (V I I_s F_A : ℝ → ℝ) {I_bound : ℝ}
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₀ (Φ_el t) (V t))
    (hΦ1 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₁ (Φ_el t) 0)
    (hI_wΦ : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) ((Φ_el t).grad x)) (volume.restrict D.Ω))
    (hI_wdA : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (dA t x)) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) (volume.restrict D.Ω))
    -- Exact time-derivative & periodicity of `F_A(t) = ∫_Ω ∇w · σ A(t)`
    (hFA_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F_A (∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) t)
    (hFA_per : F_A T = F_A 0)
    (hInt_dA : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) volume 0 T)
    (hInt_V : IntervalIntegrable V volume 0 T)
    (hInt_I : IntervalIntegrable I volume 0 T)
    (hInt_Is : IntervalIntegrable I_s volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) volume 0 T)
    -- Weak charge conservation `I(t) = I_s(t) + ∫_Ω ∇w · σ E(t)`
    (hCharge : ∀ t ∈ Icc (0 : ℝ) T,
      I t = I_s t + ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (fun i => -((Φ_el t).grad x i) - dA t x i))
    -- Time-averaged supercurrent ceiling from Steps 1–3 (`|overline{I_s}| ≤ I_bound`)
    (hIs_bd : |timeAvg T I_s| ≤ I_bound) :
    let R_n := (conductance D.Ω σ w.toWeakH1R)⁻¹
    let P_Joule := fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)
    R_n * (timeAvg T I - I_bound) ≤ timeAvg T V ∧
    R_n * max (|timeAvg T I| - I_bound) 0 ≤ |timeAvg T V| ∧
    (timeAvg T V) ^ 2 / R_n ≤ timeAvg T P_Joule ∧
    R_n * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
  intro R_n P_Joule
  set G := conductance D.Ω σ w.toWeakH1R
  let E : ℝ → Ed d → Fin d → ℝ := fun t x i => -((Φ_el t).grad x i) - dA t x i
  let I_n : ℝ → ℝ := fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x)
  have hRn_pos : 0 < R_n := inv_pos.mpr hG_pos
  -- Step 5a: Compute `I_n(t) = V(t) / R_n - F_A'(t)` for every `t ∈ [0, T]`!
  have hIn_eq : ∀ t ∈ Icc (0 : ℝ) T, I_n t = V t * G - ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x) := by
    intro t ht
    have hohm := tdgl_ohmic_potential_identity hσ_ell hw (Φ_el t) (hΦ0 t ht) (hΦ1 t ht) (hI_wΦ t ht) hI_ww
    have hsplit : I_n t = -(∫ x in D.Ω, matInnerR (σ x) (w.grad x) ((Φ_el t).grad x)) -
        (∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) := by
      dsimp only [I_n, E]
      have hsub := integral_sub (hI_wΦ t ht).neg (hI_wdA t ht)
      dsimp only [Pi.neg_apply, Pi.sub_apply] at hsub
      rw [← integral_neg, ← hsub]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hvec : (fun i => -((Φ_el t).grad x i) - dA t x i) =
          fun i => (-1 : ℝ) * (Φ_el t).grad x i + (-1 : ℝ) * dA t x i := by ext i; ring
      rw [hvec, matInnerR_add_right, matInnerR_smul_right, matInnerR_smul_right]; ring
    linarith
  have hInt_In : IntervalIntegrable I_n volume 0 T := by
    have h1 : IntervalIntegrable (fun t => V t * G - ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) volume 0 T :=
      (hInt_V.mul_const G).sub hInt_dA
    refine h1.congr fun t ht => ?_
    rw [Set.uIoc_of_le hT.le] at ht
    exact (hIn_eq t ⟨ht.1.le, ht.2⟩).symm
  -- Step 5b: Time-averaging kills `F_A'(t)` by FTC + periodicity -> `timeAvg T I_n = timeAvg T V * G = timeAvg T V / R_n`!
  have hFA_zero : ∫ t in (0 : ℝ)..T, ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x) = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hFA_deriv hInt_dA, hFA_per, sub_self]
  have hIn_avg : timeAvg T I_n = timeAvg T V * G := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I_n t =
        ∫ t in (0 : ℝ)..T, (V t * G - ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      exact hIn_eq t ht
    rw [hcongr, intervalIntegral.integral_sub (hInt_V.mul_const G) hInt_dA,
        hFA_zero, sub_zero, intervalIntegral.integral_mul_const]
    ring
  have hCons_avg : timeAvg T I = timeAvg T I_s + timeAvg T I_n := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I t = ∫ t in (0 : ℝ)..T, (I_s t + I_n t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      exact hCharge t ht
    rw [hcongr, intervalIntegral.integral_add hInt_Is hInt_In]; ring
  -- Apply Step 4 (`tdgl_normal_current_floors`)!
  have ⟨hfl1, hfl2, hfl3⟩ := tdgl_normal_current_floors hCons_avg hIs_bd
  rw [hIn_avg] at hfl1 hfl2 hfl3
  have hV1 : R_n * (timeAvg T I - I_bound) ≤ timeAvg T V := by
    have := mul_le_mul_of_nonneg_left hfl1 hRn_pos.le
    have h1 : R_n * (timeAvg T V * G) = timeAvg T V := by
      dsimp only [R_n, G]; field_simp [show conductance D.Ω σ w.toWeakH1R ≠ 0 from hG_pos.ne']
    linarith
  have hV2 : R_n * max (|timeAvg T I| - I_bound) 0 ≤ |timeAvg T V| := by
    have := mul_le_mul_of_nonneg_left hfl2 hRn_pos.le
    have h1 : R_n * |timeAvg T V * G| = |timeAvg T V| := by
      rw [abs_mul, abs_of_pos hG_pos]
      dsimp only [R_n, G]; field_simp [show conductance D.Ω σ w.toWeakH1R ≠ 0 from hG_pos.ne']
    linarith
  -- Step 5c: Space-time Cauchy–Schwarz!
  have hI_in : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (E t x)) (volume.restrict D.Ω) := by
    intro t ht
    refine ((hI_wΦ t ht).neg.sub (hI_wdA t ht)).congr (ae_of_all _ fun x => ?_)
    dsimp only [E, Pi.neg_apply, Pi.sub_apply]
    have hvec : (fun i => -((Φ_el t).grad x i) - dA t x i) =
        fun i => (-1 : ℝ) * (Φ_el t).grad x i + (-1 : ℝ) * dA t x i := by ext i; ring
    rw [hvec, matInnerR_add_right, matInnerR_smul_right, matInnerR_smul_right]; ring
  have hCS := space_time_cauchy_schwarz hσ_pos hT hσ_ell w.grad E hI_ww hI_in hI_E hInt_In hInt_PJ
  rw [show (∫ x in D.Ω, matNormSqR (σ x) (w.grad x)) = G from rfl, hIn_avg] at hCS
  have hJ1 : (timeAvg T V) ^ 2 / R_n ≤ timeAvg T P_Joule := by
    have h1 : (timeAvg T V * G) ^ 2 = G * ((timeAvg T V) ^ 2 / R_n) := by
      dsimp only [R_n, G]; field_simp [hG_pos.ne']
    rw [h1] at hCS
    exact le_of_mul_le_mul_left hCS hG_pos
  have hJ2 : R_n * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
    have h1 : R_n * (timeAvg T V * G) ^ 2 = (timeAvg T V) ^ 2 / R_n := by
      dsimp only [R_n, G]; field_simp [hG_pos.ne']
    have h2 := mul_le_mul_of_nonneg_left hfl3 hRn_pos.le
    linarith
  exact ⟨hV1, hV2, hJ1, hJ2⟩

/-! ## 3. Theorem 6(b): Superconducting Banks Power-Dissipation & Galvanostatic Voltage Floors (`T6b`, `T6b'`) -/

/-- **Theorem 6(b) (`thm:tdgl` (b), eqs. (T6b)–(T6b'))**: For superconducting banks with static `A`
(`E(t) = -∇Φ_el(t)`), periodic free energy `F_GL(T) = F_GL(0)`, and energy balance
`(1/2) F_GL'(t) + P_relax(t) + P_Joule(t) = I(t) V(t)`:
1. `overline{I · V} = overline{P_relax} + overline{P_Joule}`
2. `overline{I · V} ≥ R_w * (max (|overline{I}| - I_bound) 0)²` (eq. (T6b))
3. Under constant galvanostatic drive `I(t) ≡ I₀ > 0`,
   `overline{V} ≥ R_w * (max (I₀ - I_bound) 0)² / I₀` (eq. (T6b'))! -/
theorem thm_tdgl_b {d : ℕ} {D : GLDomain d}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T : ℝ}
    (hσ_pos : 0 < σ_min) (hT : 0 < T)
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    (w : WeakH1LinfR D.Ω)
    (hGw_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (E : ℝ → Ed d → Fin d → ℝ)
    (I I_s V P_relax F_GL dF_GL : ℝ → ℝ) {I_bound : ℝ}
    (hI_in : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (E t x)) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (E t x)) (volume.restrict D.Ω))
    (hInt_In : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x)) volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)) volume 0 T)
    (hInt_I : IntervalIntegrable I volume 0 T)
    (hInt_Is : IntervalIntegrable I_s volume 0 T)
    (hInt_IV : IntervalIntegrable (fun t => I t * V t) volume 0 T)
    (hInt_Pr : IntervalIntegrable P_relax volume 0 T)
    (hInt_dF : IntervalIntegrable dF_GL volume 0 T)
    (hPr_nn : ∀ t ∈ Icc (0 : ℝ) T, 0 ≤ P_relax t)
    (hF_deriv : ∀ t ∈ Set.uIcc (0 : ℝ) T, HasDerivAt F_GL (dF_GL t) t)
    (hF_per : F_GL T = F_GL 0)
    -- Weak charge conservation `I(t) = I_s(t) + ∫_Ω ∇w · σ E(t)`
    (hCharge : ∀ t ∈ Icc (0 : ℝ) T, I t = I_s t + ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x))
    -- Free-energy dissipation balance from Step 6 (`(1/2) dF_GL + P_relax + P_Joule = I · V`)
    (hBalance : ∀ t ∈ Icc (0 : ℝ) T,
      (1 / 2 : ℝ) * dF_GL t + P_relax t + (∫ x in D.Ω, matNormSqR (σ x) (E t x)) = I t * V t)
    -- Time-averaged supercurrent ceiling from Steps 1–3 (`|overline{I_s}| ≤ I_bound`)
    (hIs_bd : |timeAvg T I_s| ≤ I_bound) :
    let R_w := (conductance D.Ω σ w.toWeakH1R)⁻¹
    let P_Joule := fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)
    (timeAvg T (fun t => I t * V t) = timeAvg T P_relax + timeAvg T P_Joule) ∧
    (R_w * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T (fun t => I t * V t)) ∧
    (∀ I₀ : ℝ, 0 < I₀ → (∀ t ∈ Icc (0 : ℝ) T, I t = I₀) → IntervalIntegrable V volume 0 T →
      R_w * (max (I₀ - I_bound) 0) ^ 2 / I₀ ≤ timeAvg T V) := by
  intro R_w P_Joule
  set G_w := conductance D.Ω σ w.toWeakH1R
  have hRw_pos : 0 < R_w := inv_pos.mpr hGw_pos
  -- Time-averaging kills `(1/2) dF_GL` by FTC + `F_GL(T) = F_GL(0)`!
  have hdF_zero : ∫ t in (0 : ℝ)..T, dF_GL t = 0 := by
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hF_deriv hInt_dF, hF_per, sub_self]
  have hBal_avg : timeAvg T (fun t => I t * V t) = timeAvg T P_relax + timeAvg T P_Joule := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I t * V t =
        ∫ t in (0 : ℝ)..T, ((1 / 2 : ℝ) * dF_GL t + P_relax t + P_Joule t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht
      exact (hBalance t ht).symm
    rw [hcongr, intervalIntegral.integral_add ((hInt_dF.const_mul (1 / 2)).add hInt_Pr) hInt_PJ,
        intervalIntegral.integral_add (hInt_dF.const_mul (1 / 2)) hInt_Pr,
        intervalIntegral.integral_const_mul, hdF_zero, mul_zero, zero_add]
    ring
  have hPr_avg_nn : 0 ≤ timeAvg T P_relax := by
    unfold timeAvg
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t ht => hPr_nn t ht)
  let I_n : ℝ → ℝ := fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x)
  have hCons_avg : timeAvg T I = timeAvg T I_s + timeAvg T I_n := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I t = ∫ t in (0 : ℝ)..T, (I_s t + I_n t) := by
      refine intervalIntegral.integral_congr fun t ht => ?_
      rw [Set.uIcc_of_le hT.le] at ht; exact hCharge t ht
    rw [hcongr, intervalIntegral.integral_add hInt_Is hInt_In]; ring
  have ⟨_, _, hfl3⟩ := tdgl_normal_current_floors hCons_avg hIs_bd
  have hCS := space_time_cauchy_schwarz hσ_pos hT hσ_ell w.grad E hI_ww hI_in hI_E hInt_In hInt_PJ
  rw [show (∫ x in D.Ω, matNormSqR (σ x) (w.grad x)) = G_w from rfl] at hCS
  have hPJ_ge : R_w * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
    have h1 : R_w * (timeAvg T I_n) ^ 2 ≤ timeAvg T P_Joule := by
      have hmul := mul_le_mul_of_nonneg_left hCS hRw_pos.le
      have hsimp : R_w * (G_w * timeAvg T P_Joule) = timeAvg T P_Joule := by
        dsimp only [R_w, G_w]; field_simp [show conductance D.Ω σ w.toWeakH1R ≠ 0 from hGw_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left hfl3 hRw_pos.le
    linarith
  have hT6b : R_w * (max (|timeAvg T I| - I_bound) 0) ^ 2 ≤ timeAvg T (fun t => I t * V t) := by
    linarith [hBal_avg, hPr_avg_nn, hPJ_ge]
  refine ⟨hBal_avg, hT6b, ?_⟩
  intro I₀ hI₀ hI_const hInt_V
  have hI_avg : timeAvg T I = I₀ := by
    unfold timeAvg
    have hc : ∫ t in (0 : ℝ)..T, I t = ∫ t in (0 : ℝ)..T, I₀ :=
      intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le hT.le] at ht; exact hI_const t ht
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero]
    field_simp [hT.ne']
  have hIV_eq : timeAvg T (fun t => I t * V t) = I₀ * timeAvg T V := by
    unfold timeAvg
    have hc : ∫ t in (0 : ℝ)..T, I t * V t = ∫ t in (0 : ℝ)..T, I₀ * V t :=
      intervalIntegral.integral_congr fun t ht => by rw [Set.uIcc_of_le hT.le] at ht; rw [hI_const t ht]
    rw [hc, intervalIntegral.integral_const_mul]; ring
  rw [hI_avg, abs_of_pos hI₀, hIV_eq] at hT6b
  rw [div_le_iff₀ hI₀]
  linarith

end SuperconductorCurrentLaw
