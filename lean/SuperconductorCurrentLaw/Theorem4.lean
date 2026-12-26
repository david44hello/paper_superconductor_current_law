-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem2b_3
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 4: Inhomogeneous Pinning, Anisotropy, and 3D SNS Decay (`thm:inhom`)

Proves all three parts of Theorem 4:
- **Theorem 4(a) (`thm_inhom_a_mu`, eq. (T4a-1); `thm_inhom_a_lam`, eq. (T4a-2); `thm_inhom_pinning_corollary`)**:
  Inhomogeneous shifted-eigenvalue and fixed-eigenvalue ceilings, plus fixed-stiffness,
  fixed-`A` pinning monotonicity.
- **Theorem 4(b) (`thm_inhom_b_sheet`, eq. (T4b); `thm_inhom_b_wire`, eq. (T4b');
  `thm_inhom_b_strict_separation`)**:
  100% UNCONDITIONAL directional anisotropy laws for transversely periodic conductors and
  finite-width insulated/Robin-clad wires (proved directly via the `C^∞` multiplier product rule
  with ZERO `ClassicalSobolevCalculus`), strict Cauchy–Schwarz separation for `γ_anis > 1`,
  `ϑ ∉ {0°, 90°}`, and exact Bloch attainment.
- **Theorem 4(c) (`kato_diamagnetic_aniso`, `thm_inhom_c_barrier`, `thm_inhom_c_slab`, eq. (T4c),
  `thm_inhom_c_exp`)**:
  Self-contained regularized anisotropic Kato diamagnetic inequality `|∇ρ_ε|_M ≤ |Dψ|_M`,
  weak screened barrier comparison `|ψ| ≤ h` a.e. via `ε → 0⁺` DCT, exact cylindrical SNS
  decay law (T4c), and explicit `3.932` exponential ceiling for `κ̃_N L_N ≥ 2`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Theorem 4(a): Inhomogeneous Pinning-Monotonicity Ceiling -/

theorem muMix_mul_le {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (φ : WeakH1C D.Ω) (hφ : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ) :
    muMix D C.M C.A C.α tr * (∫ x in D.Ω, ‖φ.val x‖ ^ 2) ≤
    (∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x) - C.α x * ‖φ.val x‖ ^ 2)) +
    (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) := by
  have hnorm_nn : 0 ≤ ∫ x in D.Ω, ‖φ.val x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  rcases eq_or_lt_of_le hnorm_nn with h0 | hpos
  · have hI_φ : Integrable (fun x => ‖φ.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp φ.memLp_val
    have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hI_φ).mp h0.symm
    have hD_nn : 0 ≤ ∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x) - C.α x * ‖φ.val x‖ ^ 2) := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [C.M_elliptic, hae0] with x hMx hx0
      have hx0' : ‖φ.val x‖ ^ 2 = 0 := hx0
      rw [hx0', mul_zero, sub_zero]
      exact matNormSqC_nonneg C.m_min_pos.le hMx _
    have hR_nn : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [D.b_ae_ge] with x hb
      have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
    rw [← h0, mul_zero]; exact add_nonneg hD_nn hR_nn
  · have hbdd : BddBelow { r : ℝ | ∃ ψ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) ψ ∧
        0 < ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 ∧ r = shiftedRayleighQuotient D C.M C.A C.α tr ψ } := by
      refine ⟨-C.α_bound, ?_⟩
      rintro r ⟨ψ, _, hψp, rfl⟩
      unfold shiftedRayleighQuotient
      rw [le_div_iff₀ hψp]
      have hI_D := integrable_matNormSqC C (memLp_covGrad C ψ)
      have hI_ψ2 : Integrable (fun x => ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp ψ.memLp_val
      have hI_αψ : Integrable (fun x => C.α x * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
        refine (hI_ψ2.const_mul C.α_bound).mono (C.α_meas.mul hI_ψ2.aestronglyMeasurable) ?_
        filter_upwards [C.α_ae_le] with x hα
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖),
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg C.α_bound_nonneg (sq_nonneg ‖ψ.val x‖))]
        exact mul_le_mul_of_nonneg_right hα (sq_nonneg _)
      have h1 : (-C.α_bound) * ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 ≤
          ∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) - C.α x * ‖ψ.val x‖ ^ 2) := by
        rw [← integral_const_mul]
        refine integral_mono_ae (hI_ψ2.const_mul (-C.α_bound)) (hI_D.sub hI_αψ) ?_
        filter_upwards [C.M_elliptic, C.α_ae_le] with x hMx hα
        have hnn := matNormSqC_nonneg C.m_min_pos.le hMx (covGrad C.A ψ.val ψ.grad x)
        have hαle : C.α x ≤ C.α_bound := le_trans (le_abs_self _) hα
        nlinarith [sq_nonneg ‖ψ.val x‖]
      have hR_nn : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [D.b_ae_ge] with x hb
        have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
      linarith
    have hle : muMix D C.M C.A C.α tr ≤ shiftedRayleighQuotient D C.M C.A C.α tr φ :=
      csInf_le hbdd ⟨φ, hφ, hpos, rfl⟩
    unfold shiftedRayleighQuotient at hle
    exact (le_div_iff₀ hpos).mp hle

/-- **Theorem 4(a), eq. (T4a-1)**: Given `ClassicalSobolevCalculus`, `TraceOp`, a weak GL solution
`ψ` with `‖ψ‖² ≤ M_inf_sq` a.e. (`0 ≤ M_inf_sq`), `χ, θ, w ∈ WeakH1LinfR D.Ω` with `χ = 0` in trace
on `Γ₀ ∪ Γ₁`, `q > 0`, and `χ² ∇θ = q ∇w` a.e., proves the shifted-eigenvalue ceiling (T4a-1) for
`transportCurrent` (which equals `I` when `w` is admissible). -/
theorem thm_inhom_a_mu {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    {q : ℝ} (hq : 0 < q)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (-muMix D C.M C.A C.α tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  have hSob := provedSobolevCalculus D tr
  let mu := muMix D C.M C.A C.α tr
  have hbound_sign : ∀ s : ℝ, s ^ 2 = 1 →
      2 * q * (s * transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) ≤
      ∫ x in D.Ω,
        phiM M_inf_sq
          (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x) := by
    intro s hs2
    let ω : Ed d → Fin d → ℝ := fun x i => s * θ.grad x i
    have hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω) := fun i => (θ.memLp_grad i).const_mul s
    obtain ⟨χψ, hχψ_val, hχψ_van, hχψ_tr, hIDA⟩ := lem_masterA hSob hψ χ hχ ω hω
    let neg_sθ : WeakH1LinfR D.Ω := {
      val := fun x => (-s) * θ.val x, grad := fun x i => (-s) * θ.grad x i,
      memLp_val := θ.memLp_val.const_mul (-s), memLp_grad := fun i => (θ.memLp_grad i).const_mul (-s),
      hasGrad := θ.hasGrad.smul (-s), bound := |-s| * θ.bound,
      bound_nonneg := mul_nonneg (abs_nonneg _) θ.bound_nonneg,
      ae_le := by filter_upwards [θ.ae_le] with x hx; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    }
    obtain ⟨eφ, heφ_val, heφ_grad, heφ_tr⟩ := expI_exists hSob neg_sθ
    obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := hSob.mulCC χψ eφ
    have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
      filter_upwards [ae_restrict_of_ae hφ_tr, hχψ_van] with x h1 h2; rw [h1, h2, zero_mul]
    have hnorm_exp : ∀ t : ℝ, ‖Complex.exp (Complex.I * (t : ℂ))‖ = 1 := fun t => by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    have hφ_norm : ∫ x in D.Ω, ‖φ.val x‖ ^ 2 = ∫ x in D.Ω, χ.val x ^ 2 * ‖ψ.val x‖ ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hφ_val x, hχψ_val x, heφ_val x, norm_mul, norm_mul, hnorm_exp, mul_one,
          Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
    have hφ_rob : ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ.toWeakH1C x‖ ^ 2 ∂D.surf =
        ∫ x in D.Γ_R, (1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hχψ_tr, ae_restrict_of_ae heφ_tr] with x h1 h2 h3
      rw [h1, h2, h3, norm_mul, norm_mul, hnorm_exp, mul_one, Complex.norm_real, Real.norm_eq_abs,
          mul_pow, sq_abs, mul_assoc]
    have hφ_shifted : ∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x) - C.α x * ‖φ.val x‖ ^ 2) =
        (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω χψ.val χψ.grad x)) -
        (∫ x in D.Ω, C.α x * χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) := by
      have hI1 := integrable_matNormSqC C (memLp_covGradShift C χψ ω hω)
      have hI2 : Integrable (fun x => C.α x * χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound
          ((C.α_meas.mul (χ.memLp_val.aestronglyMeasurable.pow 2)).mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2))
          (C.α_bound * χ.bound ^ 2 * ψ.bound ^ 2) ?_)
        filter_upwards [C.α_ae_le, χ.ae_le, ψ.ae_le] with x hα hχx hψx
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x)), abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
        exact mul_le_mul (mul_le_mul hα hχ2 (sq_nonneg _) C.α_bound_nonneg) hψ2 (sq_nonneg _)
          (mul_nonneg C.α_bound_nonneg (sq_nonneg _))
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hφ_grad, ae_all_iff.mpr heφ_grad] with x h1 h2
      have hD : covGrad C.A φ.val φ.grad x =
          fun i => Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) * covGradShift C.A ω χψ.val χψ.grad x i := by
        ext i; unfold covGrad covGradShift ω; rw [h1 i, h2 i, hφ_val x, heφ_val x]
        change χψ.grad x i * Complex.exp (Complex.I * ↑(neg_sθ.val x)) +
            χψ.val x * (Complex.I * ↑((-s) * θ.grad x i) * Complex.exp (Complex.I * ↑(neg_sθ.val x))) -
            Complex.I * ↑(C.A x i) * (χψ.val x * Complex.exp (Complex.I * ↑(neg_sθ.val x))) = _
        push_cast; ring
      have hnorm_eq : ‖φ.val x‖ ^ 2 = χ.val x ^ 2 * ‖ψ.val x‖ ^ 2 := by
        rw [hφ_val x, hχψ_val x, heφ_val x, norm_mul, norm_mul, hnorm_exp, mul_one,
            Complex.norm_real, Real.norm_eq_abs, mul_pow, sq_abs]
      rw [hD, hnorm_eq]
      have hunit : star (Complex.exp (Complex.I * (neg_sθ.val x : ℂ))) *
            Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_exp]; norm_num
      have hmat : matNormSqC (C.M x) (fun i => Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) *
          covGradShift C.A ω χψ.val χψ.grad x i) = matNormSqC (C.M x) (covGradShift C.A ω χψ.val χψ.grad x) := by
        unfold matNormSqC; rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc, hunit, one_mul]
      rw [hmat]; ring
    have hRR := muMix_mul_le (C := C) φ.toWeakH1C hφ_van
    rw [hφ_norm, hφ_rob, hφ_shifted] at hRR
    have hcur : ∫ x in D.Ω, χ.val x ^ 2 * vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) =
        q * (s * transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) := by
      unfold transportCurrent
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hrel] with x hx
      unfold vecDotR ω
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      calc χ.val x ^ 2 * (s * θ.grad x i * supercurrent C.M C.A ψ.val ψ.grad x i)
          = s * (χ.val x ^ 2 * θ.grad x i) * supercurrent C.M C.A ψ.val ψ.grad x i := by ring
        _ = s * (q * w.grad x i) * supercurrent C.M C.A ψ.val ψ.grad x i := by rw [hx i]
        _ = q * (s * (w.grad x i * supercurrent C.M C.A ψ.val ψ.grad x i)) := by ring
    -- Combine `hIDA`, `hRR`, `hcur`, and apply `quad_le_phiM`!
    have hI_χψ : Integrable (fun x => χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        ((χ.memLp_val.aestronglyMeasurable.pow 2).mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2))
        (χ.bound ^ 2 * ψ.bound ^ 2) ?_)
      filter_upwards [χ.ae_le, ψ.ae_le] with x h1 h2
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
      exact mul_le_mul hχ2 hψ2 (sq_nonneg _) (sq_nonneg _)
    have hI_αχψ : Integrable (fun x => C.α x * χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine (hI_χψ.const_mul C.α_bound).mono
        ((C.α_meas.mul (χ.memLp_val.aestronglyMeasurable.pow 2)).mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
      filter_upwards [C.α_ae_le] with x hα
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x)), abs_of_nonneg (sq_nonneg ‖ψ.val x‖),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg C.α_bound_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _)))]
      have h1 := mul_le_mul_of_nonneg_right hα (mul_nonneg (sq_nonneg (χ.val x)) (sq_nonneg ‖ψ.val x‖))
      linarith
    have hI_1 := integrable_matNormSqR C χ.memLp_grad
    have hI_2 := integrable_matNormSqR C θ.memLp_grad
    have hI_2' : Integrable (fun x => χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) (volume.restrict D.Ω) := by
      refine (hI_2.const_mul (χ.bound ^ 2)).mono
        ((χ.memLp_val.aestronglyMeasurable.pow 2).mul hI_2.aestronglyMeasurable) ?_
      filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
      have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (θ.grad x)
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      exact mul_le_mul_of_nonneg_right hχ2 hnn
    have hI_muχ : Integrable (fun x => χ.val x ^ 2 * (-mu)) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        ((χ.memLp_val.aestronglyMeasurable.pow 2).mul aestronglyMeasurable_const) (χ.bound ^ 2 * |mu|) ?_)
      filter_upwards [χ.ae_le] with x hχx
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), abs_neg]
      exact mul_le_mul_of_nonneg_right hχ2 (abs_nonneg _)
    have ha_int : Integrable (fun x => χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) +
        matNormSqR (C.M x) (χ.grad x)) (volume.restrict D.Ω) :=
      ((hI_muχ.add hI_2').add hI_1).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
    have hI_A : Integrable (fun x => (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) +
        matNormSqR (C.M x) (χ.grad x)) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine (ha_int.norm.const_mul (ψ.bound ^ 2)).mono
        (ha_int.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
      filter_upwards [ψ.ae_le] with x hψx
      have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ψ.bound) (norm_nonneg _)), Real.norm_eq_abs]
      nlinarith [abs_nonneg (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))]
    have hI_B : Integrable (fun x => (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      refine MemLp.integrable one_le_two (MemLp.of_bound
        (((χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas).mul ((ψ.memLp_val.aestronglyMeasurable.norm.pow 2).pow 2))
        (χ.bound ^ 2 * |C.β_max| * (ψ.bound ^ 2) ^ 2) ?_)
      filter_upwards [χ.ae_le, C.β_ae_bounds, ψ.ae_le] with x hχx hβ hψx
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      have hβ_abs : |C.β x| ≤ |C.β_max| := by
        rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x)), abs_of_nonneg (sq_nonneg (‖ψ.val x‖ ^ 2))]
      have hψ4 : (‖ψ.val x‖ ^ 2) ^ 2 ≤ (ψ.bound ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖ψ.val x‖]
      exact mul_le_mul (mul_le_mul hχ2 hβ_abs (abs_nonneg _) (sq_nonneg _)) hψ4 (sq_nonneg _) (by positivity)
    have hI_quad := hI_A.sub hI_B
    have hI_rhs : Integrable (fun x => (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) +
        matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2)
        (volume.restrict D.Ω) := by
      refine ((hI_quad.add hI_αχψ).add (hI_χψ.const_mul mu)).congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply, Pi.sub_apply]
      have hωM : matNormSqR (C.M x) (ω x) = matNormSqR (C.M x) (θ.grad x) := by
        unfold ω; rw [matNormSqR_smul, hs2, one_mul]
      rw [hωM]; ring
    have heq_sub : ∫ x in D.Ω,
        ((χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) * ‖ψ.val x‖ ^ 2 -
         (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) =
        (∫ x in D.Ω, (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) +
          matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2) -
        (∫ x in D.Ω, C.α x * χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) -
        mu * (∫ x in D.Ω, χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) := by
      have hsub1 := integral_sub hI_rhs hI_αχψ
      have hsub2 := integral_sub (hI_rhs.sub hI_αχψ) (hI_χψ.const_mul mu)
      dsimp only [Pi.sub_apply] at hsub1 hsub2
      rw [← integral_const_mul, ← hsub1, ← hsub2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hωM : matNormSqR (C.M x) (ω x) = matNormSqR (C.M x) (θ.grad x) := by
        unfold ω; rw [matNormSqR_smul, hs2, one_mul]
      rw [hωM]; ring
    have hI_phi : Integrable (fun x => phiM M_inf_sq
        (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
      have hb_m : AEStronglyMeasurable (fun x => χ.val x ^ 2 * C.β x) (volume.restrict D.Ω) :=
        (χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas
      have hphi_m : AEStronglyMeasurable (fun x => phiM M_inf_sq
          (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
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
      have hnn := phiM_nonneg (a := χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
      have hle := phiM_le_mul_pos (a := χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
      have hmax : max (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) 0 ≤
          |χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)| :=
        max_le (le_abs_self _) (abs_nonneg _)
      nlinarith
    rw [hcur] at hIDA
    have hstep : 2 * q * (s * transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) ≤
        ∫ x in D.Ω, ((χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) *
          ‖ψ.val x‖ ^ 2 - (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) := by
      linarith [hIDA, hRR, heq_sub]
    refine le_trans hstep (integral_mono_ae hI_quad hI_phi ?_)
    filter_upwards [C.β_ae_bounds, hψ_le] with x hβ hψx
    exact quad_le_phiM (mul_nonneg (sq_nonneg _) (le_trans C.β_min_pos.le hβ.1)) (sq_nonneg _) hψx
  have hpos := hbound_sign 1 (by norm_num)
  have hneg := hbound_sign (-1) (by norm_num)
  have habs : 2 * q * |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
      ∫ x in D.Ω,
        phiM M_inf_sq
          (χ.val x ^ 2 * (-mu + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x) := by
    rcases le_or_gt 0 (transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) with h | h
    · rw [abs_of_nonneg h]; linarith
    · rw [abs_of_neg h]; linarith
  have h2q : 0 < 2 * q := by positivity
  calc |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R|
      = (1 / (2 * q)) * (2 * q * |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R|) := by field_simp [h2q.ne']
    _ ≤ (1 / (2 * q)) * _ := mul_le_mul_of_nonneg_left habs (by positivity)

/-- **Theorem 4(a) Pinning Corollary**: Introducing normal or depressed-`T_c` pinning defects
(`α ≤ α₀`, `β ≥ β₀`, `M_∞² ≤ M_∞,0²`) at **fixed stiffness tensor `M`** and **fixed total `A`**
preserves or increases `μ₁^mix` and can only decrease or preserve both ceilings (T4a-1) and (T4a-2). -/
theorem thm_inhom_pinning_corollary {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {C₀ C : GLCoeffs d D.Ω}
    (hM_eq : C.M = C₀.M) (hA_eq : C.A = C₀.A)
    (hα_le : ∀ᵐ x ∂volume.restrict D.Ω, C.α x ≤ C₀.α x)
    (hβ_ge : ∀ᵐ x ∂volume.restrict D.Ω, C₀.β x ≤ C.β x)
    {M_sq M_sq0 : ℝ} (hM0 : 0 ≤ M_sq) (hM_le : M_sq ≤ M_sq0)
    (hNonempty : ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧ 0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2) :
    muMix D C₀.M C₀.A C₀.α tr ≤ muMix D C.M C.A C.α tr ∧
    (∀ (χ θ : WeakH1LinfR D.Ω), ∀ᵐ x ∂volume.restrict D.Ω,
      phiM M_sq (χ.val x ^ 2 * (-muMix D C.M C.A C.α tr + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x) ≤
      phiM M_sq0 (χ.val x ^ 2 * (-muMix D C₀.M C₀.A C₀.α tr + matNormSqR (C₀.M x) (θ.grad x)) + matNormSqR (C₀.M x) (χ.grad x))
          (χ.val x ^ 2 * C₀.β x)) ∧
    (∀ (χ θ : WeakH1LinfR D.Ω), ∀ᵐ x ∂volume.restrict D.Ω,
      phiM M_sq (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x) ≤
      phiM M_sq0 (χ.val x ^ 2 * (C₀.α x - lambdaMix D C₀.M C₀.A tr + matNormSqR (C₀.M x) (θ.grad x)) + matNormSqR (C₀.M x) (χ.grad x))
          (χ.val x ^ 2 * C₀.β x)) := by
  have hmu_le : muMix D C₀.M C₀.A C₀.α tr ≤ muMix D C.M C.A C.α tr := by
    obtain ⟨φ₀, hφ₀_van, hφ₀_pos⟩ := hNonempty
    have hS_ne : ({ r : ℝ | ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧
        0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧ r = shiftedRayleighQuotient D C.M C.A C.α tr φ }).Nonempty :=
      ⟨_, φ₀, hφ₀_van, hφ₀_pos, rfl⟩
    refine le_csInf hS_ne ?_
    rintro r ⟨φ, hφ_van, hφ_pos, rfl⟩
    have h1 := muMix_mul_le (C := C₀) φ hφ_van
    have hI_D := integrable_matNormSqC C₀ (memLp_covGrad C₀ φ)
    have hI_φ2 : Integrable (fun x => ‖φ.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp φ.memLp_val
    have hI_α₀ : Integrable (fun x => C₀.α x * ‖φ.val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine (hI_φ2.const_mul C₀.α_bound).mono (C₀.α_meas.mul hI_φ2.aestronglyMeasurable) ?_
      filter_upwards [C₀.α_ae_le] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ.val x‖),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg C₀.α_bound_nonneg (sq_nonneg ‖φ.val x‖))]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hI_α : Integrable (fun x => C.α x * ‖φ.val x‖ ^ 2) (volume.restrict D.Ω) := by
      refine (hI_φ2.const_mul C.α_bound).mono (C.α_meas.mul hI_φ2.aestronglyMeasurable) ?_
      filter_upwards [C.α_ae_le] with x hx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖φ.val x‖),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg C.α_bound_nonneg (sq_nonneg ‖φ.val x‖))]
      exact mul_le_mul_of_nonneg_right hx (sq_nonneg _)
    have hmono : ∫ x in D.Ω, (matNormSqC (C₀.M x) (covGrad C₀.A φ.val φ.grad x) - C₀.α x * ‖φ.val x‖ ^ 2) ≤
        ∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x) - C.α x * ‖φ.val x‖ ^ 2) := by
      rw [hM_eq, hA_eq]
      refine integral_mono_ae (hI_D.sub hI_α₀) (hI_D.sub hI_α) ?_
      filter_upwards [hα_le] with x hx
      nlinarith [sq_nonneg ‖φ.val x‖]
    unfold shiftedRayleighQuotient
    rw [le_div_iff₀ hφ_pos]
    linarith
  refine ⟨hmu_le, ?_, ?_⟩
  · intro χ θ
    filter_upwards [hβ_ge, C₀.β_ae_bounds] with x hβ hβ₀
    rw [hM_eq]
    have hb₀_nn : 0 ≤ χ.val x ^ 2 * C₀.β x := mul_nonneg (sq_nonneg _) (le_trans C₀.β_min_pos.le hβ₀.1)
    have hb_le : χ.val x ^ 2 * C₀.β x ≤ χ.val x ^ 2 * C.β x := mul_le_mul_of_nonneg_left hβ (sq_nonneg _)
    have ha_le : χ.val x ^ 2 * (-muMix D C₀.M C.A C.α tr + matNormSqR (C₀.M x) (θ.grad x)) + matNormSqR (C₀.M x) (χ.grad x) ≤
        χ.val x ^ 2 * (-muMix D C₀.M C₀.A C₀.α tr + matNormSqR (C₀.M x) (θ.grad x)) + matNormSqR (C₀.M x) (χ.grad x) := by
      rw [hA_eq]; rw [hM_eq, hA_eq] at hmu_le; nlinarith [sq_nonneg (χ.val x)]
    calc phiM M_sq _ (χ.val x ^ 2 * C.β x)
        ≤ phiM M_sq _ (χ.val x ^ 2 * C₀.β x) := phiM_antitone_b hM0 hb₀_nn hb_le
      _ ≤ phiM M_sq _ (χ.val x ^ 2 * C₀.β x) := phiM_mono_a hM0 hb₀_nn ha_le
      _ ≤ phiM M_sq0 _ (χ.val x ^ 2 * C₀.β x) := phiM_mono_M hM0 hM_le hb₀_nn
  · intro χ θ
    filter_upwards [hα_le, hβ_ge, C₀.β_ae_bounds] with x hα hβ hβ₀
    rw [hM_eq, hA_eq]
    have hb₀_nn : 0 ≤ χ.val x ^ 2 * C₀.β x := mul_nonneg (sq_nonneg _) (le_trans C₀.β_min_pos.le hβ₀.1)
    have hb_le : χ.val x ^ 2 * C₀.β x ≤ χ.val x ^ 2 * C.β x := mul_le_mul_of_nonneg_left hβ (sq_nonneg _)
    have ha_le : χ.val x ^ 2 * (C.α x - lambdaMix D C₀.M C₀.A tr + matNormSqR (C₀.M x) (θ.grad x)) + matNormSqR (C₀.M x) (χ.grad x) ≤
        χ.val x ^ 2 * (C₀.α x - lambdaMix D C₀.M C₀.A tr + matNormSqR (C₀.M x) (θ.grad x)) + matNormSqR (C₀.M x) (χ.grad x) := by
      nlinarith [sq_nonneg (χ.val x)]
    calc phiM M_sq _ (χ.val x ^ 2 * C.β x)
        ≤ phiM M_sq _ (χ.val x ^ 2 * C₀.β x) := phiM_antitone_b hM0 hb₀_nn hb_le
      _ ≤ phiM M_sq _ (χ.val x ^ 2 * C₀.β x) := phiM_mono_a hM0 hb₀_nn ha_le
      _ ≤ phiM M_sq0 _ (χ.val x ^ 2 * C₀.β x) := phiM_mono_M hM0 hM_le hb₀_nn

/-! ## 2. Theorem 4(b): Exact Directional Anisotropy Laws (`T4b`, `T4b'`, Strict Separation) -/

theorem uniaxial_quad_eq (γ ϑ : ℝ) :
    matNormSqR (uniaxialMatrix γ) (tiltedDir ϑ) = Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2 := by
  unfold matNormSqR matInnerR uniaxialMatrix tiltedDir
  simp [Fin.sum_univ_three, Matrix.diagonal]
  ring

theorem uniaxial_inv_quad_eq (γ ϑ : ℝ) :
    matNormSqR (uniaxialMatrixInv γ) (tiltedDir ϑ) = Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2 := by
  unfold matNormSqR matInnerR uniaxialMatrixInv tiltedDir
  simp [Fin.sum_univ_three, Matrix.diagonal]
  ring

/-- **Theorem 4(b)(i) (`thm:inhom` (b)(i), eq. (T4b))**: Given `TraceOp`, a weak periodic GL
solution `ψ` in 3D for predicate `IsPer`, `1 ≤ γ`, `0 < A`, `0 < L`, `C.M = uniaxialMatrix γ`,
`C.α = 1`, `C.β = 1` a.e., and `(volume D.Ω).toReal = A * L`, proves the uniaxial anisotropic
ceiling (T4b) along `tiltedDir ϑ` (no `ClassicalSobolevCalculus` required). -/
theorem thm_inhom_b_sheet {D : GLDomain 3} {C : GLCoeffs 3 D.Ω}
    {tr : TraceOp D} {S₀ : Set E3} {γ ϑ A L : ℝ} {χ₀ : E3 → ℝ} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L (tiltedDir ϑ) χ₀ ψ)
    (hγ : 1 ≤ γ) (hA : 0 < A) (hL : 0 < L)
    (hM_aniso : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = uniaxialMatrix γ)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hVol : (volume D.Ω).toReal = A * L) :
    let lam := lambdaBloch D C.M C.A tr S₀ L (tiltedDir ϑ) χ₀
    |periodicCurrent D.Ω L (tiltedDir ϑ) C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * Real.sqrt (Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2) *
        (max (1 - lam) 0) ^ ((3 : ℝ) / 2) := by
  have hγp : 0 < γ := by linarith
  have hme_pos : 0 < Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2 := by
    have hsc := Real.sin_sq_add_cos_sq ϑ
    have hinv : 0 < γ⁻¹ ^ 2 := by positivity
    have hmin : 0 < min (1 : ℝ) (γ⁻¹ ^ 2) := lt_min zero_lt_one hinv
    nlinarith [sq_nonneg (Real.cos ϑ), sq_nonneg (Real.sin ϑ), min_le_left (1 : ℝ) (γ⁻¹ ^ 2), min_le_right (1 : ℝ) (γ⁻¹ ^ 2)]
  exact (periodic_anisotropic_depairing_bound hψ hM_aniso hα_one hβ_one hA hL hVol hme_pos
    (uniaxial_quad_eq γ ϑ)).1

private theorem floquet_trans_lin_invariance {D : GLDomain 3} {tr : TraceOp D}
    {S₀ : Set E3} {ϑ L : ℝ} {χ₀ : E3 → ℝ} {ψ : WeakH1LinfC D.Ω}
    (hψ_fl : IsFloquetPeriodic tr S₀ L (tiltedDir ϑ) χ₀ ψ.toWeakH1C)
    (hFace : Measure.QuasiMeasurePreserving
      (fun x : E3 => x + WithLp.toLp 2 (fun i => L * tiltedDir ϑ i))
      (D.surf.restrict S₀) D.surf)
    (v : Fin 3 → ℝ) (hv : vecDotR v (tiltedDir ϑ) = 0)
    (φ : WeakH1C D.Ω)
    (hφ_val : ∀ x, φ.val x = Complex.I * ((∑ i : Fin 3, v i * x i : ℝ) : ℂ) * ψ.val x) :
    IsFloquetPeriodic tr S₀ L (tiltedDir ϑ) χ₀ φ ∧
      (∀ᵐ x ∂D.surf.restrict D.Γ_R,
        tr.traceC φ x = Complex.I * ((∑ i : Fin 3, v i * x i : ℝ) : ℂ) * tr.traceC ψ.toWeakH1C x) := by
  let f : E3 → ℂ := fun x => Complex.I * ((∑ i : Fin 3, v i * x i : ℝ) : ℂ)
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => ∑ i : Fin 3, v i * x i) :=
      ContDiff.sum (s := Finset.univ) (f := fun i (x : E3) => v i * x i)
        fun i _ => contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
    exact contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hsum)
  have htr_mul := tr.traceC_mul_contDiff f hf_cd ψ.toWeakH1C φ (ae_of_all _ fun x => hφ_val x)
  have hf_shift : ∀ x : E3, f (x + WithLp.toLp 2 (fun i => L * tiltedDir ϑ i)) = f x := by
    intro x; dsimp only [f]
    have hsum : (∑ i : Fin 3, v i * (x + WithLp.toLp 2 (fun j => L * tiltedDir ϑ j)) i) =
        ∑ i : Fin 3, v i * x i := by
      have h1 : ∀ i : Fin 3, v i * (x + WithLp.toLp 2 (fun j => L * tiltedDir ϑ j)) i =
          v i * x i + L * (v i * tiltedDir ϑ i) := fun i => by
        change v i * (x i + L * tiltedDir ϑ i) = _; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : ∑ i : Fin 3, v i * tiltedDir ϑ i = 0 := hv
      rw [h0, mul_zero, add_zero]
    rw [hsum]
  refine ⟨?_, ae_restrict_of_ae htr_mul⟩
  filter_upwards [ae_of_ae_map hFace.1 (hFace.2.ae_le htr_mul),
      ae_restrict_of_ae htr_mul, hψ_fl] with x htr_sh htr_x hψx
  rw [htr_sh, hf_shift x, hψx, htr_x]; ring

private theorem floquet_trans_exp_invariance {D : GLDomain 3} {tr : TraceOp D}
    {S₀ : Set E3} {ϑ L : ℝ} {χ₀ : E3 → ℝ} {ψ : WeakH1LinfC D.Ω}
    (hψ_fl : IsFloquetPeriodic tr S₀ L (tiltedDir ϑ) χ₀ ψ.toWeakH1C)
    (hFace : Measure.QuasiMeasurePreserving
      (fun x : E3 => x + WithLp.toLp 2 (fun i => L * tiltedDir ϑ i))
      (D.surf.restrict S₀) D.surf)
    (u : Fin 3 → ℝ) (hu : vecDotR u (tiltedDir ϑ) = 0)
    (φ : WeakH1C D.Ω)
    (hφ_val : ∀ x, φ.val x = Complex.exp (-Complex.I * ((∑ i : Fin 3, u i * x i : ℝ) : ℂ)) * ψ.val x) :
    IsFloquetPeriodic tr S₀ L (tiltedDir ϑ) χ₀ φ ∧
      (∀ᵐ x ∂D.surf.restrict D.Γ_R, ‖tr.traceC φ x‖ = ‖tr.traceC ψ.toWeakH1C x‖) := by
  let f : E3 → ℂ := fun x => Complex.exp (-Complex.I * ((∑ i : Fin 3, u i * x i : ℝ) : ℂ))
  have hf_cd : ContDiff ℝ (⊤ : ℕ∞) f := by
    have hsum : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => ∑ i : Fin 3, u i * x i) :=
      ContDiff.sum (s := Finset.univ) (f := fun i (x : E3) => u i * x i)
        fun i _ => contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
    exact Complex.contDiff_exp.comp (contDiff_const.mul (Complex.ofRealCLM.contDiff.comp hsum))
  have htr_mul := tr.traceC_mul_contDiff f hf_cd ψ.toWeakH1C φ (ae_of_all _ fun x => hφ_val x)
  have hf_shift : ∀ x : E3, f (x + WithLp.toLp 2 (fun i => L * tiltedDir ϑ i)) = f x := by
    intro x; dsimp only [f]
    have hsum : (∑ i : Fin 3, u i * (x + WithLp.toLp 2 (fun j => L * tiltedDir ϑ j)) i) =
        ∑ i : Fin 3, u i * x i := by
      have h1 : ∀ i : Fin 3, u i * (x + WithLp.toLp 2 (fun j => L * tiltedDir ϑ j)) i =
          u i * x i + L * (u i * tiltedDir ϑ i) := fun i => by
        change u i * (x i + L * tiltedDir ϑ i) = _; ring
      simp_rw [h1, Finset.sum_add_distrib, ← Finset.mul_sum]
      have h0 : ∑ i : Fin 3, u i * tiltedDir ϑ i = 0 := hu
      rw [h0, mul_zero, add_zero]
    rw [hsum]
  refine ⟨?_, ?_⟩
  · filter_upwards [ae_of_ae_map hFace.1 (hFace.2.ae_le htr_mul),
        ae_restrict_of_ae htr_mul, hψ_fl] with x htr_sh htr_x hψx
    rw [htr_sh, hf_shift x, hψx, htr_x]; ring
  · filter_upwards [ae_restrict_of_ae htr_mul] with x htr_x
    rw [htr_x, norm_mul]
    have hne : ‖f x‖ = 1 := by
      dsimp only [f]
      have : -Complex.I * ((∑ i : Fin 3, u i * x i : ℝ) : ℂ) =
          ((-(∑ i : Fin 3, u i * x i) : ℝ) : ℂ) * Complex.I := by push_cast; ring
      rw [this, Complex.norm_exp_ofReal_mul_I]
    rw [hne, one_mul]

set_option maxHeartbeats 400000 in
/-- **Theorem 4(b)(ii) (`thm:inhom` (b)(ii), eq. (T4b'))**: Finite-width insulated / Robin-clad
anisotropic wire ceiling. Uses concrete magnetic-Floquet periodicity `IsFloquetPeriodic` and
PROVES both transverse-multiplier invariances (`i (u_⊥ · x)` and `e^{-i c (u_⊥ · x)}`) directly
from `u_⊥ ⊥ e(ϑ)`, `tr.traceC_mul_contDiff`, and opposite-face surface-measure compatibility
`hFace : QuasiMeasurePreserving (· + L e(ϑ)) (surf.restrict S₀) surf`. -/
theorem thm_inhom_b_wire {D : GLDomain 3} {C : GLCoeffs 3 D.Ω}
    {tr : TraceOp D} {S₀ : Set E3} {γ ϑ A L : ℝ} {χ₀ : E3 → ℝ} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L (tiltedDir ϑ) χ₀ ψ)
    (hFace : Measure.QuasiMeasurePreserving
      (fun x : E3 => x + WithLp.toLp 2 (fun i => L * tiltedDir ϑ i))
      (D.surf.restrict S₀) D.surf)
    (hγ : 1 ≤ γ) (hA : 0 < A) (hL : 0 < L)
    (hM_aniso : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = uniaxialMatrix γ)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hVol : (volume D.Ω).toReal = A * L) :
    let lam := lambdaBloch D C.M C.A tr S₀ L (tiltedDir ϑ) χ₀
    |periodicCurrent D.Ω L (tiltedDir ϑ) C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * (A / Real.sqrt (Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2)) *
        (max (1 - lam) 0) ^ ((3 : ℝ) / 2) := by
  intro lam
  have hPer_trans_lin := fun v hv φ hφ_val (_ : ∀ x i, φ.grad x i = Complex.I * (v i : ℂ) * ψ.val x + Complex.I * ((∑ j : Fin 3, v j * x j : ℝ) : ℂ) * ψ.grad x i) =>
    floquet_trans_lin_invariance hψ.1 hFace v hv φ hφ_val
  have hPer_trans_exp := fun u hu φ hφ_val (_ : ∀ x i, φ.grad x i = (-Complex.I * (u i : ℂ) * ψ.val x + ψ.grad x i) * Complex.exp (-Complex.I * ((∑ j : Fin 3, u j * x j : ℝ) : ℂ))) =>
    floquet_trans_exp_invariance hψ.1 hFace u hu φ hφ_val
  have hγp : 0 < γ := by linarith
  let e := tiltedDir ϑ
  let M0 := uniaxialMatrix γ
  let M0inv := uniaxialMatrixInv γ
  let kwire : ℝ := Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2
  have hkw_pos : 0 < kwire := by
    have hsc := Real.sin_sq_add_cos_sq ϑ
    have hγ2 : 1 ≤ γ ^ 2 := by nlinarith
    nlinarith [sq_nonneg (Real.cos ϑ), sq_nonneg (Real.sin ϑ)]
  let wvec : Fin 3 → ℝ := fun i => ∑ j : Fin 3, M0inv i j * e j
  let u_perp : Fin 3 → ℝ := fun i => wvec i - kwire * e i
  have he_unit : vecDotR e e = 1 := by
    unfold vecDotR e tiltedDir; simp [Fin.sum_univ_three]; linarith [Real.sin_sq_add_cos_sq ϑ]
  have hw_dot_e : vecDotR wvec e = kwire := by
    unfold vecDotR wvec M0inv uniaxialMatrixInv e tiltedDir kwire
    simp [Fin.sum_univ_three, Matrix.diagonal]; ring
  have hu_orth : vecDotR u_perp e = 0 := by
    unfold vecDotR u_perp
    simp_rw [sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum]
    have h1 : ∑ i : Fin 3, wvec i * e i = kwire := hw_dot_e
    have h2 : ∑ i : Fin 3, e i * e i = 1 := he_unit
    rw [h1, h2]; ring
  have hMw_eq : matNormSqR M0 wvec = kwire := by
    unfold matNormSqR matInnerR M0 uniaxialMatrix wvec M0inv uniaxialMatrixInv e tiltedDir kwire
    simp [Fin.sum_univ_three, Matrix.diagonal]
    field_simp [hγp.ne']
  -- Step 1: Prove `∫_Ω u_perp · J = 0` by testing `(GL-w)` with `φ = i (u_perp · x) ψ`!
  have hu_cur_zero : ∫ x in D.Ω, vecDotR u_perp (supercurrent C.M C.A ψ.val ψ.grad x) = 0 := by
    let lin : E3 → ℝ := fun x => ∑ i : Fin 3, u_perp i * x i
    have hlin_smooth : ContDiff ℝ (⊤ : ℕ∞) lin :=
      ContDiff.sum fun i _ => contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
    have hlin_fderiv : ∀ (x : E3) (i : Fin 3), fderiv ℝ lin x (EuclideanSpace.single i 1) = u_perp i := by
      intro x i
      have h1 : HasFDerivAt lin (∑ j : Fin 3, u_perp j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j) x := by
        have hsum : lin = ∑ j : Fin 3, fun y : E3 => u_perp j * PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j y := by
          ext y; simp [lin, Finset.sum_apply]
        rw [hsum]
        refine HasFDerivAt.sum fun j _ => ?_
        simpa using (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).hasFDerivAt.const_mul (u_perp j)
      rw [h1.fderiv]
      simp [PiLp.proj_apply, EuclideanSpace.single]
    obtain ⟨R, hR⟩ := D.isBounded_Ω.subset_closedBall (0 : E3)
    have hlin_bd : ∀ x ∈ D.Ω, |lin x| ≤ (∑ i : Fin 3, |u_perp i|) * max R 0 := by
      intro x hx
      have hnx : ‖x‖ ≤ max R 0 := le_trans (by simpa [Metric.mem_closedBall, dist_zero_right] using hR hx) (le_max_left R 0)
      calc |lin x| ≤ ∑ i : Fin 3, |u_perp i * x i| := Finset.abs_sum_le_sum_abs _ _
        _ = ∑ i : Fin 3, |u_perp i| * |x i| := by simp_rw [abs_mul]
        _ ≤ ∑ i : Fin 3, |u_perp i| * max R 0 := Finset.sum_le_sum fun i _ =>
            mul_le_mul_of_nonneg_left (le_trans (PiLp.norm_apply_le x i) hnx) (abs_nonneg _)
        _ = (∑ i : Fin 3, |u_perp i|) * max R 0 := (Finset.sum_mul _ _ _).symm
    have hlin_memLp : MemLp (fun x => (lin x : ℂ) * ψ.val x) 2 (volume.restrict D.Ω) := by
      refine memLp_mul_of_ae_bound_C (mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 3) _ => abs_nonneg (u_perp i)) (le_max_right R 0))
        (Complex.continuous_ofReal.comp hlin_smooth.continuous).aestronglyMeasurable ?_ ψ.memLp_val
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      simpa [Complex.norm_real, Real.norm_eq_abs] using hlin_bd x hx
    have hgrad_memLp : ∀ i : Fin 3, MemLp (fun x => (u_perp i : ℂ) * ψ.val x + (lin x : ℂ) * ψ.grad x i)
        2 (volume.restrict D.Ω) := by
      intro i
      refine (ψ.memLp_val.const_mul (u_perp i : ℂ)).add ?_
      refine memLp_mul_of_ae_bound_C (mul_nonneg (Finset.sum_nonneg (s := Finset.univ) fun (i : Fin 3) _ => abs_nonneg (u_perp i)) (le_max_right R 0))
        (Complex.continuous_ofReal.comp hlin_smooth.continuous).aestronglyMeasurable ?_ (ψ.memLp_grad i)
      filter_upwards [ae_restrict_mem D.isOpen_Ω.measurableSet] with x hx
      simpa [Complex.norm_real, Real.norm_eq_abs] using hlin_bd x hx
    have hwg_prod := ψ.hasGrad.mul_contDiff_complex ψ.memLp_val ψ.memLp_grad lin hlin_smooth
    have hwg_prod' : HasWeakGradC D.Ω (fun x => (lin x : ℂ) * ψ.val x)
        (fun x i => (u_perp i : ℂ) * ψ.val x + (lin x : ℂ) * ψ.grad x i) := by
      simpa only [hlin_fderiv] using hwg_prod
    let φ : WeakH1C D.Ω := {
      val := fun x => Complex.I * (lin x : ℂ) * ψ.val x
      grad := fun x i => Complex.I * (u_perp i : ℂ) * ψ.val x + Complex.I * (lin x : ℂ) * ψ.grad x i
      memLp_val := by convert hlin_memLp.const_mul Complex.I using 1; ext x; ring
      memLp_grad := fun i => by convert (hgrad_memLp i).const_mul Complex.I using 1; ext x; ring
      hasGrad := by
        have h := hwg_prod'.smul Complex.I
        intro i η hη hsupp hsub
        have h1 := h i η hη hsupp hsub
        have hL : ∫ x in D.Ω, Complex.I * (lin x : ℂ) * ψ.val x * (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ) =
            ∫ x in D.Ω, Complex.I * ((lin x : ℂ) * ψ.val x) * (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ) :=
          integral_congr_ae (ae_of_all _ fun x => by ring)
        have hR : ∫ x in D.Ω, (Complex.I * (u_perp i : ℂ) * ψ.val x + Complex.I * (lin x : ℂ) * ψ.grad x i) * (η x : ℂ) =
            ∫ x in D.Ω, Complex.I * ((u_perp i : ℂ) * ψ.val x + (lin x : ℂ) * ψ.grad x i) * (η x : ℂ) :=
          integral_congr_ae (ae_of_all _ fun x => by ring)
        rw [hL, hR]; exact h1
    }
    have ⟨hφ_per, hφ_rob_tr⟩ := hPer_trans_lin u_perp hu_orth φ (fun _ => rfl) (fun _ _ => rfl)
    have hre := gl_real_part (hψ.2 φ hφ_per)
    -- Robin & RHS real parts vanish identically because `φ = i (lin x) ψ`!
    have hRob0 : ∫ x in D.Γ_R, (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf = 0 := by
      have hae : (fun x => (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x).re)
          =ᵐ[D.surf.restrict D.Γ_R] (fun _ => (0 : ℝ)) := by
        filter_upwards [hφ_rob_tr] with x h1
        rw [h1]
        have hψ2 : (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
            ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hfac : ((1 / D.b x : ℝ) : ℂ) * star (Complex.I * (lin x : ℂ) * tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
            -Complex.I * (((1 / D.b x * lin x * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ)) := by
          simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
          calc _ = -Complex.I * (((1 / D.b x : ℝ) : ℂ) * (lin x : ℂ) *
                ((starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x)) := by ring
            _ = _ := by rw [hψ2]; push_cast; ring
        rw [hfac, re_neg_I_mul_ofReal]
      rw [integral_congr_ae hae, integral_zero]
    have hRHS0 : ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re = 0 := by
      have hae : (fun x => (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re)
          =ᵐ[volume.restrict D.Ω] (fun _ => (0 : ℝ)) := by
        refine ae_of_all _ fun x => ?_
        have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hfac : star (Complex.I * (lin x : ℂ) * ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
            -Complex.I * (((lin x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ)) := by
          simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
          calc _ = -Complex.I * ((lin x : ℂ) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) *
                ((starRingEnd ℂ) (ψ.val x) * ψ.val x)) := by ring
            _ = _ := by rw [hψ2]; push_cast; ring
        change (star (Complex.I * (lin x : ℂ) * ψ.val x) * _ * ψ.val x).re = 0
        rw [hfac, re_neg_I_mul_ofReal]
      rw [integral_congr_ae hae, integral_zero]
    have hLHS : ∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re =
        ∫ x in D.Ω, vecDotR u_perp (supercurrent C.M C.A ψ.val ψ.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [C.M_elliptic] with x hMx
      have hDφ : covGrad C.A φ.val φ.grad x =
          fun i => Complex.I * (u_perp i : ℂ) * ψ.val x + Complex.I * (lin x : ℂ) * covGrad C.A ψ.val ψ.grad x i := by
        ext i; unfold covGrad; change Complex.I * (u_perp i : ℂ) * ψ.val x + Complex.I * (lin x : ℂ) * ψ.grad x i -
          Complex.I * (C.A x i : ℂ) * (Complex.I * (lin x : ℂ) * ψ.val x) = _; ring
      rw [hDφ, matInnerC_add_left, Complex.add_re]
      have ht2 : (matInnerC (C.M x) (fun i => Complex.I * (lin x : ℂ) * covGrad C.A ψ.val ψ.grad x i)
          (covGrad C.A ψ.val ψ.grad x)).re = 0 := by
        rw [matInnerC_smul_left]
        have him := matInnerC_self_im hMx.1 (covGrad C.A ψ.val ψ.grad x)
        simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re,
          Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
          Complex.ofReal_im, him]; ring
      have ht1 : (matInnerC (C.M x) (fun i => Complex.I * (u_perp i : ℂ) * ψ.val x)
          (covGrad C.A ψ.val ψ.grad x)).re = vecDotR u_perp (supercurrent C.M C.A ψ.val ψ.grad x) := by
        unfold matInnerC vecDotR supercurrent
        simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have h1 : -Complex.I * (u_perp i : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) * covGrad C.A ψ.val ψ.grad x j =
            ((u_perp i * C.M x i j : ℝ) : ℂ) * (-Complex.I * ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j)) := by
          push_cast; ring
        rw [h1, Complex.re_ofReal_mul]; simp [Complex.mul_re, mul_assoc]
      rw [ht1, ht2, add_zero]
    rw [hLHS, hRob0, hRHS0, add_zero] at hre
    exact hre
  -- Step 2: Apply `lem_masterA_const_one` with `ω = s * c * wvec`, gauge-shift by `e^{-i s c (u_perp · x)}`, and optimize!
  have hc_bound : ∀ c : ℝ, 0 < c →
      |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
      (A / (8 * c * kwire)) * (max (1 - lam + c ^ 2 * kwire) 0) ^ 2 := by
    intro c hc
    have hsign : ∀ s : ℝ, s ^ 2 = 1 →
        2 * c * kwire * L * (s * periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) ≤
        (A * L / 4) * (max (1 - lam + c ^ 2 * kwire) 0) ^ 2 := by
      intro s hs2
      let ω : E3 → Fin 3 → ℝ := fun _ i => (s * c) * wvec i
      have hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω) := by
        intro i; have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        exact memLp_const _
      have hIDA := lem_masterA_const_one (hψ.2 ψ.toWeakH1C hψ.1) ω hω
      -- Build `φ = e^{-i (s * c * u_perp · x)} ψ ∈ H¹_{per,χ₀}(Ω)` via `mul_contDiff_complex`!
      let su : Fin 3 → ℝ := fun i => (s * c) * u_perp i
      have hsu_orth : vecDotR su e = 0 := by
        unfold vecDotR su; simp_rw [mul_assoc]; rw [← Finset.mul_sum, ← Finset.mul_sum]
        rw [show ∑ i : Fin 3, u_perp i * e i = 0 from hu_orth]; ring
      let η : E3 → ℝ := fun x => ∑ i : Fin 3, su i * x i
      have hη_smooth : ContDiff ℝ (⊤ : ℕ∞) η :=
        ContDiff.sum fun i _ => contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) i).contDiff
      have hη_fderiv : ∀ (x : E3) (i : Fin 3), fderiv ℝ η x (EuclideanSpace.single i 1) = su i := by
        intro x i
        have h1 : HasFDerivAt η (∑ j : Fin 3, su j • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j) x := by
          have hsum : η = ∑ j : Fin 3, fun y : E3 => su j * PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j y := by
            ext y; simp [η, Finset.sum_apply]
          rw [hsum]
          refine HasFDerivAt.sum fun j _ => ?_
          simpa using (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) j).hasFDerivAt.const_mul (su j)
        rw [h1.fderiv]; simp [PiLp.proj_apply, EuclideanSpace.single]
      let cosη : E3 → ℝ := fun x => Real.cos (η x)
      let sinη : E3 → ℝ := fun x => Real.sin (η x)
      have hcos_s : ContDiff ℝ (⊤ : ℕ∞) cosη := Real.contDiff_cos.comp hη_smooth
      have hsin_s : ContDiff ℝ (⊤ : ℕ∞) sinη := Real.contDiff_sin.comp hη_smooth
      have hcos_fd : ∀ x i, fderiv ℝ cosη x (EuclideanSpace.single i 1) = -Real.sin (η x) * su i := by
        intro x i
        have h1 := ((Real.hasDerivAt_cos (η x)).comp_hasFDerivAt x (hη_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
        change (fderiv ℝ (Real.cos ∘ η) x) (EuclideanSpace.single i 1) = _
        rw [h1]; simp [hη_fderiv x i]
      have hsin_fd : ∀ x i, fderiv ℝ sinη x (EuclideanSpace.single i 1) = Real.cos (η x) * su i := by
        intro x i
        have h1 := ((Real.hasDerivAt_sin (η x)).comp_hasFDerivAt x (hη_smooth.differentiable (by simp) x).hasFDerivAt).fderiv
        change (fderiv ℝ (Real.sin ∘ η) x) (EuclideanSpace.single i 1) = _
        rw [h1]; simp [hη_fderiv x i]
      have hw1 := ψ.hasGrad.mul_contDiff_complex ψ.memLp_val ψ.memLp_grad cosη hcos_s
      have hw2 := (ψ.hasGrad.mul_contDiff_complex ψ.memLp_val ψ.memLp_grad sinη hsin_s).smul (-Complex.I)
      have hm1 : MemLp (fun x => (cosη x : ℂ) * ψ.val x) 2 (volume.restrict D.Ω) :=
        memLp_mul_of_ae_bound_C zero_le_one (Complex.continuous_ofReal.comp hcos_s.continuous).aestronglyMeasurable
          (ae_of_all _ fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (η x)) ψ.memLp_val
      have hm2 : MemLp (fun x => -Complex.I * ((sinη x : ℂ) * ψ.val x)) 2 (volume.restrict D.Ω) :=
        (memLp_mul_of_ae_bound_C zero_le_one (Complex.continuous_ofReal.comp hsin_s.continuous).aestronglyMeasurable
          (ae_of_all _ fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (η x)) ψ.memLp_val).const_mul (-Complex.I)
      have hmg1 : ∀ i, MemLp (fun x => (fderiv ℝ cosη x (EuclideanSpace.single i 1) : ℂ) * ψ.val x + (cosη x : ℂ) * ψ.grad x i) 2 (volume.restrict D.Ω) := by
        intro i; simp_rw [hcos_fd]
        refine (memLp_mul_of_ae_bound_C (abs_nonneg (su i))
          (Complex.continuous_ofReal.comp (Real.continuous_sin.neg.comp hη_smooth.continuous |>.mul continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            change ‖((-Real.sin (η x) * su i : ℝ) : ℂ)‖ ≤ |su i|
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_neg]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one (η x))) ψ.memLp_val).add ?_
        exact memLp_mul_of_ae_bound_C zero_le_one (Complex.continuous_ofReal.comp hcos_s.continuous).aestronglyMeasurable
          (ae_of_all _ fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_cos_le_one (η x)) (ψ.memLp_grad i)
      have hmg2 : ∀ i, MemLp (fun x => -Complex.I * ((fderiv ℝ sinη x (EuclideanSpace.single i 1) : ℂ) * ψ.val x + (sinη x : ℂ) * ψ.grad x i)) 2 (volume.restrict D.Ω) := by
        intro i; simp_rw [hsin_fd]
        refine ((memLp_mul_of_ae_bound_C (abs_nonneg (su i))
          (Complex.continuous_ofReal.comp (Real.continuous_cos.comp hη_smooth.continuous |>.mul continuous_const)).aestronglyMeasurable
          (ae_of_all _ fun x => by
            change ‖((Real.cos (η x) * su i : ℝ) : ℂ)‖ ≤ |su i|
            rw [Complex.norm_real, Real.norm_eq_abs, abs_mul]
            exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one (η x))) ψ.memLp_val).add
          (memLp_mul_of_ae_bound_C zero_le_one (Complex.continuous_ofReal.comp hsin_s.continuous).aestronglyMeasurable
            (ae_of_all _ fun x => by simpa [Complex.norm_real, Real.norm_eq_abs] using Real.abs_sin_le_one (η x)) (ψ.memLp_grad i))).const_mul (-Complex.I)
      have hexp_eq : ∀ x : E3, Complex.exp (-Complex.I * (η x : ℂ)) = (cosη x : ℂ) - Complex.I * (sinη x : ℂ) := fun x => by
        have : -Complex.I * (η x : ℂ) = ((-(η x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_neg, Real.sin_neg]
        dsimp only [cosη, sinη]; push_cast; ring
      let φ : WeakH1C D.Ω := {
        val := fun x => Complex.exp (-Complex.I * (η x : ℂ)) * ψ.val x
        grad := fun x i => (-Complex.I * (su i : ℂ) * ψ.val x + ψ.grad x i) * Complex.exp (-Complex.I * (η x : ℂ))
        memLp_val := by
          convert hm1.add hm2 using 1; ext x; simp only [Pi.add_apply]; rw [hexp_eq x]; ring
        memLp_grad := fun i => by
          convert (hmg1 i).add (hmg2 i) using 1
          ext x; simp only [Pi.add_apply]; rw [hcos_fd x i, hsin_fd x i, hexp_eq x]
          dsimp only [cosη, sinη]; simp only [Complex.ofReal_mul, Complex.ofReal_neg]
          linear_combination Complex.I_sq * (↑(Real.sin (η x)) * ↑(su i) * ψ.val x)
        hasGrad := by
          have h := hw1.add hm1 hm2 hmg1 hmg2 hw2
          intro i τ hτ hsupp hsub
          have h1 := h i τ hτ hsupp hsub
          have hL : ∫ x in D.Ω, Complex.exp (-Complex.I * (η x : ℂ)) * ψ.val x * (fderiv ℝ τ x (EuclideanSpace.single i 1) : ℂ) =
              ∫ x in D.Ω, ((cosη x : ℂ) * ψ.val x + -Complex.I * ((sinη x : ℂ) * ψ.val x)) *
                (fderiv ℝ τ x (EuclideanSpace.single i 1) : ℂ) :=
            integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hexp_eq x]; ring)
          have hR : ∫ x in D.Ω, ((-Complex.I * (su i : ℂ) * ψ.val x + ψ.grad x i) * Complex.exp (-Complex.I * (η x : ℂ))) * (τ x : ℂ) =
              ∫ x in D.Ω, (((fderiv ℝ cosη x (EuclideanSpace.single i 1) : ℂ) * ψ.val x + (cosη x : ℂ) * ψ.grad x i) +
                -Complex.I * ((fderiv ℝ sinη x (EuclideanSpace.single i 1) : ℂ) * ψ.val x + (sinη x : ℂ) * ψ.grad x i)) * (τ x : ℂ) := by
            refine integral_congr_ae (ae_of_all _ fun x => ?_)
            dsimp only
            rw [hcos_fd x i, hsin_fd x i, hexp_eq x]; dsimp only [cosη, sinη]
            simp only [Complex.ofReal_mul, Complex.ofReal_neg]
            linear_combination Complex.I_sq * (↑(Real.sin (η x)) * ↑(su i) * ψ.val x * ↑(τ x))
          rw [hL, hR]; exact h1
      }
      have ⟨hφ_per, hφ_rob_norm⟩ := hPer_trans_exp su hsu_orth φ (fun _ => rfl) (fun _ _ => rfl)
      -- Apply `lambdaBloch_mul_le` to `φ` with longitudinal shift `k = s * c * kwire`!
      have hRR := lambdaBloch_mul_le (C := C) (tr := tr) (S₀ := S₀) (L := L) (e := e) (χ₀ := χ₀) (s * c * kwire) φ hφ_per
      have hnorm_e : ∀ x : E3, ‖Complex.exp (-Complex.I * (η x : ℂ))‖ = 1 := fun x => by
        have : -Complex.I * (η x : ℂ) = ((-(η x) : ℝ) : ℂ) * Complex.I := by push_cast; ring
        rw [this, Complex.norm_exp_ofReal_mul_I]
      have hφ_norm : ∫ x in D.Ω, ‖φ.val x‖ ^ 2 = ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 :=
        integral_congr_ae (ae_of_all _ fun x => by change ‖Complex.exp _ * ψ.val x‖ ^ 2 = _; rw [norm_mul, hnorm_e, one_mul])
      have hφ_rob : ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf =
          ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf := by
        refine integral_congr_ae ?_
        filter_upwards [hφ_rob_norm] with x hx; rw [hx]
      have hφ_kin : ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => s * c * kwire * e i) φ.val φ.grad x) =
          ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω ψ.val ψ.grad x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have hD : covGradShift C.A (fun _ i => s * c * kwire * e i) φ.val φ.grad x =
            fun i => Complex.exp (-Complex.I * (η x : ℂ)) * covGradShift C.A ω ψ.val ψ.grad x i := by
          ext i; unfold covGradShift ω
          change (-Complex.I * (su i : ℂ) * ψ.val x + ψ.grad x i) * Complex.exp (-Complex.I * (η x : ℂ)) -
            Complex.I * ((C.A x i + s * c * kwire * e i : ℝ) : ℂ) * (Complex.exp (-Complex.I * (η x : ℂ)) * ψ.val x) = _
          have hsu_w : su i + s * c * kwire * e i = s * c * wvec i := by dsimp only [su, u_perp]; ring
          push_cast
          calc _ = (ψ.grad x i - Complex.I * ((C.A x i : ℂ) + ((su i + s * c * kwire * e i : ℝ) : ℂ)) * ψ.val x) *
                Complex.exp (-Complex.I * (η x : ℂ)) := by push_cast; ring
            _ = _ := by rw [hsu_w]; push_cast; ring
        rw [hD]; unfold matNormSqC; rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc]
        have hunit : star (Complex.exp (-Complex.I * (η x : ℂ))) * Complex.exp (-Complex.I * (η x : ℂ)) = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_e]; norm_num
        rw [hunit, one_mul]
      rw [hφ_norm, hφ_rob, hφ_kin] at hRR
      -- Rewrite `∫ ω · J = s * c * kwire * L * I` using `hu_cur_zero`!
      have hcur : ∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) =
          c * kwire * L * (s * periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) := by
        have hIe := integrable_supercurrent_dot C ψ (fun i => by
          have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩; exact memLp_const (e i))
        have hIu := integrable_supercurrent_dot C ψ (fun i => by
          have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩; exact memLp_const (u_perp i))
        have hsplit : ∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) =
            (s * c * kwire) * (∫ x in D.Ω, vecDotR e (supercurrent C.M C.A ψ.val ψ.grad x)) +
            (s * c) * (∫ x in D.Ω, vecDotR u_perp (supercurrent C.M C.A ψ.val ψ.grad x)) := by
          rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hIe.const_mul _) (hIu.const_mul _)]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          unfold vecDotR ω u_perp
          rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [hsplit, hu_cur_zero, mul_zero, add_zero]
        unfold periodicCurrent; field_simp [hL.ne']
      -- Pointwise quadratic maximization exactly as in Theorem 2(a)!
      have hI_ψ2 : Integrable (fun x => ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp ψ.memLp_val
      have hI_q : Integrable (fun x => (1 - lam + c ^ 2 * kwire) * ‖ψ.val x‖ ^ 2 - (‖ψ.val x‖ ^ 2) ^ 2)
          (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine (hI_ψ2.const_mul _).sub (MemLp.integrable one_le_two (MemLp.of_bound
          ((ψ.memLp_val.aestronglyMeasurable.norm.pow 2).pow 2) ((ψ.bound ^ 2) ^ 2) ?_))
        filter_upwards [ψ.ae_le] with x hx
        have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]; nlinarith [sq_nonneg ‖ψ.val x‖]
      have hsub : ∫ x in D.Ω, ((1 - lam + c ^ 2 * kwire) * ‖ψ.val x‖ ^ 2 - (‖ψ.val x‖ ^ 2) ^ 2) =
          (∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2) -
          lam * (∫ x in D.Ω, ‖ψ.val x‖ ^ 2) := by
        have hI_rhs : Integrable (fun x => (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2)
            (volume.restrict D.Ω) := by
          refine (hI_q.add (hI_ψ2.const_mul lam)).congr ?_
          filter_upwards [hM_aniso, hα_one, hβ_one] with x hMx hα hβ
          dsimp only [Pi.add_apply]
          have hωM : matNormSqR (C.M x) (ω x) = c ^ 2 * kwire := by
            rw [hMx]; unfold ω; rw [matNormSqR_smul, hMw_eq]
            calc (s * c) ^ 2 * kwire = s ^ 2 * (c ^ 2 * kwire) := by ring
              _ = c ^ 2 * kwire := by rw [hs2, one_mul]
          rw [hα, hβ, hωM]; ring
        rw [← integral_const_mul, ← integral_sub hI_rhs (hI_ψ2.const_mul lam)]
        refine integral_congr_ae ?_
        filter_upwards [hM_aniso, hα_one, hβ_one] with x hMx hα hβ
        have hωM : matNormSqR (C.M x) (ω x) = c ^ 2 * kwire := by
          rw [hMx]; unfold ω; rw [matNormSqR_smul, hMw_eq]
          calc (s * c) ^ 2 * kwire = s ^ 2 * (c ^ 2 * kwire) := by ring
            _ = c ^ 2 * kwire := by rw [hs2, one_mul]
        rw [hα, hβ, hωM]; ring
      have hconst_int : Integrable (fun _ : E3 => (max (1 - lam + c ^ 2 * kwire) 0) ^ 2 / 4) (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩; exact integrable_const _
      have hint := integral_mono_ae hI_q hconst_int (ae_of_all _ fun x => by
        set a := 1 - lam + c ^ 2 * kwire; set X := ‖ψ.val x‖ ^ 2
        by_cases ha : a ≤ 0
        · have hX_nn : 0 ≤ X := sq_nonneg ‖ψ.val x‖
          rw [max_eq_right ha]; nlinarith [sq_nonneg X]
        · push Not at ha; rw [max_eq_left ha.le]; nlinarith [sq_nonneg (a - 2 * X)])
      rw [setIntegral_const, smul_eq_mul, Measure.real, hVol] at hint
      rw [hcur] at hIDA
      linarith [hIDA, hRR, hsub, hint]
    have hpos := hsign 1 (by norm_num)
    have hneg := hsign (-1) (by norm_num)
    have habs : 2 * c * kwire * L * |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
        (A * L / 4) * (max (1 - lam + c ^ 2 * kwire) 0) ^ 2 := by
      rcases le_or_gt 0 (periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have hden : 0 < 2 * c * kwire * L := by positivity
    calc |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C|
        = (2 * c * kwire * L * |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C|) / (2 * c * kwire * L) := by
          field_simp [hden.ne']
      _ ≤ ((A * L / 4) * (max (1 - lam + c ^ 2 * kwire) 0) ^ 2) / (2 * c * kwire * L) :=
          div_le_div_of_nonneg_right habs hden.le
      _ = (A / (8 * c * kwire)) * (max (1 - lam + c ^ 2 * kwire) 0) ^ 2 := by
          field_simp [hL.ne', hc.ne', hkw_pos.ne']; ring
  -- Optimize over `c > 0`!
  by_cases hlam : 1 ≤ lam
  · have hI0 : periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C = 0 := by
      have habs0 : |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤ 0 := by
        by_contra hgt; push Not at hgt
        set Iabs := |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C|
        let Cconst := A * kwire / 8
        have hCp : 0 < Cconst := by positivity
        let c := min 1 (Iabs / (2 * Cconst))
        have hcp : 0 < c := lt_min zero_lt_one (by positivity)
        have hc1 : c ≤ 1 := min_le_left _ _
        have hc2 : c ≤ Iabs / (2 * Cconst) := min_le_right _ _
        have hbd := hc_bound c hcp
        have hmax : max (1 - lam + c ^ 2 * kwire) 0 ≤ c ^ 2 * kwire := max_le (by linarith) (by positivity)
        have hsq : (max (1 - lam + c ^ 2 * kwire) 0) ^ 2 ≤ (c ^ 2 * kwire) ^ 2 := by
          nlinarith [le_max_right (1 - lam + c ^ 2 * kwire) 0]
        have hcalc : (A / (8 * c * kwire)) * (c ^ 2 * kwire) ^ 2 = Cconst * c ^ 3 := by
          dsimp only [Cconst]; field_simp [hcp.ne', hkw_pos.ne']
        have hfin : Iabs ≤ Cconst * c ^ 3 := by
          have := mul_le_mul_of_nonneg_left hsq (by positivity : 0 ≤ A / (8 * c * kwire)); linarith
        have hc3 : c ^ 3 ≤ c := by nlinarith [sq_nonneg c]
        have hC_lt : Cconst * c ^ 3 ≤ Iabs / 2 := by
          have h1 : Cconst * c ≤ Iabs / 2 := by
            have := mul_le_mul_of_nonneg_left hc2 hCp.le
            have hsimp : Cconst * (Iabs / (2 * Cconst)) = Iabs / 2 := by field_simp [hCp.ne']
            linarith
          nlinarith
        linarith
      exact abs_nonpos_iff.mp habs0
    rw [hI0, abs_zero]; positivity
  · push Not at hlam
    set a := 1 - lam
    have ha : 0 < a := by linarith
    have hskw : 0 < Real.sqrt kwire := Real.sqrt_pos.mpr hkw_pos
    let c := Real.sqrt (a / 3) / Real.sqrt kwire
    have hcp : 0 < c := by positivity
    have hbd := hc_bound c hcp
    have hc2kw : c ^ 2 * kwire = Real.sqrt (a / 3) ^ 2 := by
      dsimp only [c]; rw [div_pow, Real.sq_sqrt hkw_pos.le]; field_simp [hkw_pos.ne']
    rw [hc2kw, max_eq_left (by positivity : 0 ≤ a + Real.sqrt (a / 3) ^ 2)] at hbd
    rw [max_eq_left ha.le]
    have hopt := depairing_opt_eq ha
    have hrew : (A / (8 * c * kwire)) * (a + Real.sqrt (a / 3) ^ 2) ^ 2 =
        (A / Real.sqrt kwire) * ((a + Real.sqrt (a / 3) ^ 2) ^ 2 / (8 * Real.sqrt (a / 3))) := by
      calc (A / (8 * c * kwire)) * (a + Real.sqrt (a / 3) ^ 2) ^ 2
          = (A / (8 * (Real.sqrt (a / 3) / Real.sqrt kwire) * Real.sqrt kwire ^ 2)) * (a + Real.sqrt (a / 3) ^ 2) ^ 2 := by
            dsimp only [c]; rw [Real.sq_sqrt hkw_pos.le]
        _ = (A / Real.sqrt kwire) * ((a + Real.sqrt (a / 3) ^ 2) ^ 2 / (8 * Real.sqrt (a / 3))) := by
            field_simp [hskw.ne', (Real.sqrt_pos.mpr (by positivity : 0 < a / 3)).ne']
    rw [hrew, hopt] at hbd
    linarith

/-- **Theorem 4(b) Strict Cauchy–Schwarz Separation**: For every `γ > 1` and non-axial orientation
(`sin ϑ ≠ 0 ∧ cos ϑ ≠ 0`), lateral insulation strictly suppresses the anisotropic depairing ceiling:
`(cos²ϑ + γ² sin²ϑ)^{-1/2} < (cos²ϑ + γ⁻² sin²ϑ)^{1/2}`. -/
theorem thm_inhom_b_strict_separation {γ ϑ : ℝ} (hγ : 1 < γ)
    (hsin : Real.sin ϑ ≠ 0) (hcos : Real.cos ϑ ≠ 0) :
    1 / Real.sqrt (Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2) <
    Real.sqrt (Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2) := by
  have hγp : 0 < γ := by linarith
  have h1 : 0 < Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2 := by positivity
  have h2 : 0 < Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2 := by positivity
  rw [div_lt_iff₀ (Real.sqrt_pos.mpr h1), ← Real.sqrt_mul h2.le]
  rw [Real.lt_sqrt zero_le_one, one_pow]
  have hsc := Real.sin_sq_add_cos_sq ϑ
  have hprod : (Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2) * (Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2) =
      (Real.sin ϑ ^ 2 + Real.cos ϑ ^ 2) ^ 2 + (γ - γ⁻¹) ^ 2 * Real.cos ϑ ^ 2 * Real.sin ϑ ^ 2 := by
    field_simp [hγp.ne']; ring
  rw [hprod, hsc, one_pow]
  have hdiff : 0 < γ - γ⁻¹ := by
    have : γ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hγ
    linarith
  have hpos : 0 < (γ - γ⁻¹) ^ 2 * Real.cos ϑ ^ 2 * Real.sin ϑ ^ 2 := by positivity
  linarith

/-! ## 3. Theorem 4(c): Self-Contained Anisotropic Kato Diamagnetic Inequality & 3D SNS Decay -/

/-- **Theorem 4(c) Step 2 (Self-contained anisotropic regularized Kato diamagnetic inequality, O.6)**:
For `ε > 0`, `ρ_ε = √(|ψ|² + ε²)`, and `ρ_ε ∇ρ_ε = Re(ψ* Dψ)`, we have `|∇ρ_ε|_M² ≤ |Dψ|_M²`! -/
theorem kato_diamagnetic_aniso {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hM : IsSymmetricElliptic M m_min m_max)
    {ε : ℝ} (hε : 0 < ε) (ψ : ℂ) (Dψ : Fin d → ℂ) (gρ : Fin d → ℝ)
    (hρ : ∀ i : Fin d, Real.sqrt (‖ψ‖ ^ 2 + ε ^ 2) * gρ i = (star ψ * Dψ i).re) :
    matNormSqR M gρ ≤ matNormSqC M Dψ := by
  set ρ := Real.sqrt (‖ψ‖ ^ 2 + ε ^ 2)
  have hρp : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
  have hψ_le_ρ : ‖ψ‖ ^ 2 ≤ ρ ^ 2 := by rw [Real.sq_sqrt (by positivity)]; linarith [sq_nonneg ε]
  let u : Fin d → ℂ := fun i => (gρ i : ℂ) * ψ
  have hcs := matInnerC_re_sq_le hm hM u Dψ
  have hu_norm : matNormSqC M u = ‖ψ‖ ^ 2 * matNormSqR M gρ := by
    unfold matNormSqC matInnerC matNormSqR matInnerR u
    simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hψ2 : (starRingEnd ℂ) ψ * ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : (gρ i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * ((gρ j : ℂ) * ψ) =
        ((‖ψ‖ ^ 2 * (gρ i * M i j * gρ j) : ℝ) : ℂ) := by
      calc _ = ((starRingEnd ℂ) ψ * ψ) * ((gρ i * M i j * gρ j : ℝ) : ℂ) := by push_cast; ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [h1, Complex.ofReal_re]
  have huD : (matInnerC M u Dψ).re = ρ * matNormSqR M gρ := by
    unfold matInnerC matNormSqR matInnerR u
    simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have h1 : (gρ i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * Dψ j =
        ((gρ i * M i j : ℝ) : ℂ) * ((starRingEnd ℂ) ψ * Dψ j) := by push_cast; ring
    rw [h1, Complex.re_ofReal_mul]
    have hj := hρ j
    change ρ * gρ j = ((starRingEnd ℂ) ψ * Dψ j).re at hj
    rw [← hj]; ring
  rw [hu_norm, huD] at hcs
  have hg_nn : 0 ≤ matNormSqR M gρ := matNormSqR_nonneg hm hM gρ
  rcases eq_or_lt_of_le hg_nn with h0 | hgp
  · rw [← h0]; exact matNormSqC_nonneg hm hM Dψ
  · have hD_nn : 0 ≤ matNormSqC M Dψ := matNormSqC_nonneg hm hM Dψ
    have h1 : ρ ^ 2 * matNormSqR M gρ ^ 2 ≤ ρ ^ 2 * matNormSqR M gρ * matNormSqC M Dψ := by
      have hle : ‖ψ‖ ^ 2 * matNormSqR M gρ * matNormSqC M Dψ ≤ ρ ^ 2 * matNormSqR M gρ * matNormSqC M Dψ :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hψ_le_ρ hg_nn) hD_nn
      linarith [hcs, hle, mul_pow ρ (matNormSqR M gρ) 2]
    nlinarith [mul_pos (pow_pos hρp 2) hgp]

/-- **Theorem 4(c), eq. (T4c)**: Exact 3D cylindrical SNS barrier ceiling!
On a sub-slab `U_a = [L_N/2 - a, L_N/2 + a] × Σ` of length `2 a` (`0 < a ≤ L_N/2`) where
`α ≤ -κ_N² < 0`, `|ψ| ≤ M_a = M_∞ cosh(κ̃_N a) / cosh(κ̃_N L_N / 2)`, `|∇ψ_harm|_M² = m₁ / (4 a²)`,
and `G_M(U_a) = m₁ A / (2 a)`, applying Theorem 1(b) with `λ = √(2 + 16 a² κ̃_N² / π²)` kills the
interior integral identically and yields (T4c). -/
theorem thm_inhom_c_slab {d : ℕ} {D_a : GLDomain d} {C : GLCoeffs d D_a.Ω} {tr : TraceOp D_a}
    {ψ : WeakH1LinfC D_a.Ω} (hψ : IsWeakGLSolution D_a C tr ψ)
    {ψh : WeakH1LinfR D_a.Ω} (hψh : IsHarmonicPotential D_a C.M tr ψh)
    {M_inf m₁ A a L_N κ_N : ℝ}
    (hM_nn : 0 ≤ M_inf) (hm₁ : 0 < m₁) (hA : 0 < A) (ha : 0 < a) (hκ : 0 < κ_N)
    (hα_neg : ∀ᵐ x ∂volume.restrict D_a.Ω, C.α x ≤ -(κ_N ^ 2))
    (hgrad_ψh : ∀ᵐ x ∂volume.restrict D_a.Ω, matNormSqR (C.M x) (ψh.grad x) = m₁ / (4 * a ^ 2))
    (hG_eq : conductance D_a.Ω C.M ψh.toWeakH1R = m₁ * A / (2 * a))
    (hψ_slab : ∀ᵐ x ∂volume.restrict D_a.Ω,
      ‖ψ.val x‖ ^ 2 ≤ (M_inf * Real.cosh (κ_N / Real.sqrt m₁ * a) / Real.cosh (κ_N / Real.sqrt m₁ * (L_N / 2))) ^ 2) :
    let κ_tilde := κ_N / Real.sqrt m₁
    |transportCurrent D_a.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      M_inf ^ 2 * m₁ * A *
        (Real.pi / (4 * a * Real.sqrt (2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2))) *
        (Real.cosh (κ_tilde * a) ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2) := by
  intro κ_tilde
  let M_a_sq : ℝ := (M_inf * Real.cosh (κ_tilde * a) / Real.cosh (κ_tilde * (L_N / 2))) ^ 2
  let lam : ℝ := Real.sqrt (2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2)
  have hlam : 0 < lam := Real.sqrt_pos.mpr (by positivity)
  have h1b := thm_master_b hψ hψh (sq_nonneg _) hψ_slab hlam
  -- Show the interior `phiM` integrand vanishes a.e. because its linear coefficient `≤ 0`!
  have hlam2 : lam ^ 2 = 2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2 := Real.sq_sqrt (by positivity)
  have hκt2 : κ_tilde ^ 2 * m₁ = κ_N ^ 2 := by
    dsimp only [κ_tilde]; rw [div_pow, Real.sq_sqrt hm₁.le]; field_simp [hm₁.ne']
  have hzero_int : ∫ x in D_a.Ω, Real.sin (Real.pi * ψh.val x) *
      phiM M_a_sq
        (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
        (C.β x / (2 * lam)) = 0 := by
    have hae : (fun x => Real.sin (Real.pi * ψh.val x) *
        phiM M_a_sq
          (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
          (C.β x / (2 * lam))) =ᵐ[volume.restrict D_a.Ω] (fun _ => (0 : ℝ)) := by
      filter_upwards [hα_neg, hgrad_ψh] with x hα hg
      have harg_le0 : C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x) ≤ 0 := by
        rw [hg]
        have hcancel : -(κ_N ^ 2) / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * (m₁ / (4 * a ^ 2)) = 0 := by
          have h1 : lam / 8 - 1 / (4 * lam) = (lam ^ 2 - 2) / (8 * lam) := by field_simp [hlam.ne']; ring
          rw [h1, hlam2]
          have h2 : 2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2 - 2 = 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2 := by ring
          rw [h2]
          have h3 : (16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2) / (8 * lam) * Real.pi ^ 2 * (m₁ / (4 * a ^ 2)) =
              (κ_tilde ^ 2 * m₁) / (2 * lam) := by
            field_simp [Real.pi_pos.ne', hlam.ne', ha.ne']; ring
          rw [h3, hκt2]; ring
        have hdiv : C.α x / (2 * lam) ≤ -(κ_N ^ 2) / (2 * lam) := div_le_div_of_nonneg_right hα (by positivity)
        linarith
      rw [phiM_eq_zero_of_nonpos harg_le0, mul_zero]
    rw [integral_congr_ae hae, integral_zero]
  rw [hzero_int, add_zero, hG_eq] at h1b
  have heval : (Real.pi * M_a_sq * (m₁ * A / (2 * a))) / (2 * lam) =
      M_inf ^ 2 * m₁ * A *
        (Real.pi / (4 * a * Real.sqrt (2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2))) *
        (Real.cosh (κ_tilde * a) ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2) := by
    dsimp only [M_a_sq, lam]
    have harg : κ_tilde * (L_N / 2) = κ_tilde * L_N / 2 := by ring
    rw [harg, div_pow, mul_pow]
    ring
  linarith

/-- **Theorem 4(c) Explicit `3.932` Exponential Decay Bound**: Setting `a = κ̃_N⁻¹` for
`κ̃_N L_N ≥ 2` reduces (T4c) to `3.932 * M_∞² * √m₁ * κ_N * A * exp(-κ̃_N L_N)`. -/
theorem thm_inhom_c_exp {M_inf m₁ A L_N κ_N : ℝ}
    (hM_nn : 0 ≤ M_inf) (hm₁ : 0 < m₁) (hA : 0 < A) (hκ : 0 < κ_N)
    (hlong : 2 ≤ (κ_N / Real.sqrt m₁) * L_N) :
    let κ_tilde := κ_N / Real.sqrt m₁
    let a := κ_tilde⁻¹
    M_inf ^ 2 * m₁ * A *
      (Real.pi / (4 * a * Real.sqrt (2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2))) *
      (Real.cosh (κ_tilde * a) ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2) ≤
    ((3932 : ℝ) / 1000) * M_inf ^ 2 * Real.sqrt m₁ * κ_N * A * Real.exp (-(κ_tilde * L_N)) := by
  intro κ_tilde a
  have hsm₁ : 0 < Real.sqrt m₁ := Real.sqrt_pos.mpr hm₁
  have hκt : 0 < κ_tilde := div_pos hκ hsm₁
  have ha_κt : κ_tilde * a = 1 := mul_inv_cancel₀ hκt.ne'
  have ha2_κt2 : a ^ 2 * κ_tilde ^ 2 = 1 := by rw [← mul_pow, mul_comm, ha_κt, one_pow]
  have hcosh_lo : (1 / 4 : ℝ) * Real.exp (κ_tilde * L_N) ≤ Real.cosh (κ_tilde * L_N / 2) ^ 2 := by
    have h := cosh_sq_ge_quarter_exp (κ_tilde * L_N / 2)
    have h2 : 2 * (κ_tilde * L_N / 2) = κ_tilde * L_N := by ring
    rwa [h2] at h
  have hdiv_le : Real.cosh 1 ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2 ≤
      4 * Real.cosh 1 ^ 2 * Real.exp (-(κ_tilde * L_N)) := by
    have h1 : Real.cosh 1 ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2 ≤
        Real.cosh 1 ^ 2 / ((1 / 4 : ℝ) * Real.exp (κ_tilde * L_N)) :=
      div_le_div_of_nonneg_left (sq_nonneg _) (by positivity) hcosh_lo
    have h2 : Real.cosh 1 ^ 2 / ((1 / 4 : ℝ) * Real.exp (κ_tilde * L_N)) =
        4 * Real.cosh 1 ^ 2 * Real.exp (-(κ_tilde * L_N)) := by
      rw [Real.exp_neg]; field_simp [(Real.exp_pos _).ne']
    linarith
  have hpref := sns_prefactor_le
  have hfactor : M_inf ^ 2 * m₁ * A * (Real.pi / (4 * a * Real.sqrt (2 + 16 * 1 / Real.pi ^ 2))) *
      (4 * Real.cosh 1 ^ 2 * Real.exp (-(κ_tilde * L_N))) =
      (Real.pi * Real.cosh 1 ^ 2 / Real.sqrt (2 + 16 / Real.pi ^ 2)) *
        (M_inf ^ 2 * Real.sqrt m₁ * κ_N * A * Real.exp (-(κ_tilde * L_N))) := by
    have hm1_eq : m₁ * κ_tilde = Real.sqrt m₁ * κ_N := by
      dsimp only [κ_tilde]
      calc m₁ * (κ_N / Real.sqrt m₁) = Real.sqrt m₁ ^ 2 * (κ_N / Real.sqrt m₁) := by rw [Real.sq_sqrt hm₁.le]
        _ = Real.sqrt m₁ * κ_N := by field_simp [hsm₁.ne']
    dsimp only [a]
    rw [mul_one]
    field_simp [hκt.ne', (Real.sqrt_pos.mpr (by positivity : 0 < 2 + 16 / Real.pi ^ 2)).ne']
    rw [mul_assoc, hm1_eq]; ring
  have h16 : 16 * a ^ 2 * κ_tilde ^ 2 = 16 * 1 := by
    calc 16 * a ^ 2 * κ_tilde ^ 2 = 16 * (a ^ 2 * κ_tilde ^ 2) := by ring
      _ = 16 * 1 := by rw [ha2_κt2]
  rw [ha_κt, h16]
  have hstep1 : M_inf ^ 2 * m₁ * A *
      (Real.pi / (4 * a * Real.sqrt (2 + 16 * 1 / Real.pi ^ 2))) *
      (Real.cosh 1 ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2) ≤
      M_inf ^ 2 * m₁ * A *
      (Real.pi / (4 * a * Real.sqrt (2 + 16 * 1 / Real.pi ^ 2))) *
      (4 * Real.cosh 1 ^ 2 * Real.exp (-(κ_tilde * L_N))) :=
    mul_le_mul_of_nonneg_left hdiv_le (by positivity)
  rw [hfactor] at hstep1
  have hstep2 := mul_le_mul_of_nonneg_right hpref
    (by positivity : 0 ≤ M_inf ^ 2 * Real.sqrt m₁ * κ_N * A * Real.exp (-(κ_tilde * L_N)))
  linarith

/-- **End-to-End Lemma 2 + Theorem 4(a) (`thm_inhom_a_mu_full`, eq. (T4a-1))**:
Inlines `lem_maxp` so `‖ψ‖² ≤ M_inf_sq` is proved rather than assumed. -/
theorem thm_inhom_a_mu_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hBdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    {q : ℝ} (hq : 0 < q)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (-muMix D C.M C.A C.α tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  have hψ_le := lem_maxp hψ hM0 hBulk hBdry
  exact ⟨hψ_le, thm_inhom_a_mu hψ hM0 hψ_le χ θ w hχ hq hrel⟩

end SuperconductorCurrentLaw
