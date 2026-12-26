-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.LemmaB
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1: Universal 3D Depairing–Josephson Master Law (`thm:master`)

Proves:
- **Theorem 1(a) (`thm_master_a`, eq. (T1a))**: Gauge-Shift Ceiling for any admissible pair `(χ, θ, w)`.
- **Theorem 1(b) (`thm_master_b`, eq. (T1b); `thm_master_b_paramfree`, eq. (T1b'))**:
  Complementary Harmonic `η`-Modulus Ceiling and the parameter-free `λ = √2` corner-safe bound
  (`π / (2√2) ≤ 1.111`, `1 / (8√2) ≤ 0.0884`).
- **Theorem 1(c) (`thm_master_c`, eq. (T1c); `thm_master_c_uniform_bridge`)**:
  Exact Short-Bridge Aslamazov–Larkin Law via the weak torsion function `τ` and its `1.000000`
  short-bridge reduction on uniform bridges.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## Helper: Rayleigh–Ritz Lower Bound from `lambdaMix` -/

theorem lambdaMix_mul_le {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (φ : WeakH1C D.Ω) (hφ : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ) :
    lambdaMix D C.M C.A tr * (∫ x in D.Ω, ‖φ.val x‖ ^ 2) ≤
    (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x)) +
    (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) := by
  have hnorm_nn : 0 ≤ ∫ x in D.Ω, ‖φ.val x‖ ^ 2 :=
    integral_nonneg fun x => sq_nonneg _
  have hD_nn : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [C.M_elliptic] with x hMx
    exact matNormSqC_nonneg C.m_min_pos.le hMx _
  have hR_nn : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.b_ae_ge] with x hb
    have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb
    positivity
  rcases eq_or_lt_of_le hnorm_nn with h0 | hpos
  · rw [← h0, mul_zero]; exact add_nonneg hD_nn hR_nn
  · have hbdd : BddBelow { r : ℝ | ∃ ψ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) ψ ∧
        0 < ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 ∧ r = rayleighQuotient D C.M C.A tr ψ } := by
      refine ⟨0, ?_⟩
      rintro r ⟨ψ, _, hψp, rfl⟩
      unfold rayleighQuotient
      have h1 : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [C.M_elliptic] with x hMx
        exact matNormSqC_nonneg C.m_min_pos.le hMx _
      have h2 : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [D.b_ae_ge] with x hb
        have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb
        positivity
      exact div_nonneg (add_nonneg h1 h2) hψp.le
    have hle : lambdaMix D C.M C.A tr ≤ rayleighQuotient D C.M C.A tr φ :=
      csInf_le hbdd ⟨φ, hφ, hpos, rfl⟩
    unfold rayleighQuotient at hle
    exact (le_div_iff₀ hpos).mp hle

/-! ## Theorem 1(a): Gauge-Shift Ceiling (`T1a`) -/

/-- **Theorem 1(a) (`thm:master`, eq. (T1a))**: For every weak steady GL solution `ψ` with
`|ψ|² ≤ M_∞²` a.e. and every admissible `(χ, θ, w)` with `χ² ∇θ = q ∇w` a.e. (`q > 0`),
`|I| ≤ (1 / (2 q)) ∫_Ω Φ_{M_∞²}(χ² (α - λ₁^mix + |∇θ|_M²) + |∇χ|_M², χ² β) dV`. -/
theorem thm_master_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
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
        (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  have hSob := provedSobolevCalculus D tr
  let lam := lambdaMix D C.M C.A tr
  -- Prove both signed bounds `± 2 q I ≤ ∫ Φ_{M_∞²}(...)` uniformly via `s : ℝ` with `s = ±1`.
  have hbound_sign : ∀ s : ℝ, s ^ 2 = 1 →
      2 * q * (s * transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) ≤
      ∫ x in D.Ω,
        phiM M_inf_sq
          (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x) := by
    intro s hs2
    let ω : Ed d → Fin d → ℝ := fun x i => s * θ.grad x i
    have hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω) := fun i =>
      (θ.memLp_grad i).const_mul s
    obtain ⟨χψ, hχψ_val, hχψ_van, hχψ_tr, hIDA⟩ := lem_masterA hSob hψ χ hχ ω hω
    -- Build `φ = χψ * exp(-i s θ) ∈ V₀`.
    let neg_sθ : WeakH1LinfR D.Ω := {
      val := fun x => (-s) * θ.val x
      grad := fun x i => (-s) * θ.grad x i
      memLp_val := θ.memLp_val.const_mul (-s)
      memLp_grad := fun i => (θ.memLp_grad i).const_mul (-s)
      hasGrad := θ.hasGrad.smul (-s)
      bound := |-s| * θ.bound
      bound_nonneg := mul_nonneg (abs_nonneg _) θ.bound_nonneg
      ae_le := by
        filter_upwards [θ.ae_le] with x hx
        rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
    }
    obtain ⟨eφ, heφ_val, heφ_grad, heφ_tr⟩ := expI_exists hSob neg_sθ
    obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := hSob.mulCC χψ eφ
    have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
      filter_upwards [ae_restrict_of_ae hφ_tr, hχψ_van] with x h1 h2
      rw [h1, h2, zero_mul]
    -- Show `‖φ‖² = χ² |ψ|²`, `‖traceC φ‖² = (traceR χ)² ‖traceC ψ‖²`, and `|D φ|_M² = |D_ω(χψ)|_M²`.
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
    have hφ_kin : ∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A φ.val φ.grad x) =
        ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω χψ.val χψ.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hφ_grad, ae_all_iff.mpr heφ_grad] with x h1 h2
      have hD : covGrad C.A φ.val φ.grad x =
          fun i => Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) * covGradShift C.A ω χψ.val χψ.grad x i := by
        ext i
        unfold covGrad covGradShift ω
        rw [h1 i, h2 i, hφ_val x, heφ_val x]
        change χψ.grad x i * Complex.exp (Complex.I * ↑(neg_sθ.val x)) +
            χψ.val x * (Complex.I * ↑((-s) * θ.grad x i) * Complex.exp (Complex.I * ↑(neg_sθ.val x))) -
            Complex.I * ↑(C.A x i) * (χψ.val x * Complex.exp (Complex.I * ↑(neg_sθ.val x))) = _
        push_cast; ring
      rw [hD]
      unfold matNormSqC
      rw [matInnerC_smul_left, matInnerC_smul_right]
      have hunit : star (Complex.exp (Complex.I * (neg_sθ.val x : ℂ))) *
            Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) = 1 := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_exp]
        norm_num
      rw [← mul_assoc, hunit, one_mul]
    -- Apply Rayleigh–Ritz lower bound for `lam = lambdaMix`
    have hRR := lambdaMix_mul_le (C := C) φ.toWeakH1C hφ_van
    rw [hφ_norm, hφ_rob, hφ_kin] at hRR
    -- Rewrite `∫ χ² ω · J = q * s * I`
    have hcur : ∫ x in D.Ω, χ.val x ^ 2 * vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) =
        q * (s * transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) := by
      unfold transportCurrent
      rw [← integral_const_mul, ← integral_const_mul]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hrel] with x hx
      unfold vecDotR ω
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      have hi := hx i
      calc χ.val x ^ 2 * (s * θ.grad x i * supercurrent C.M C.A ψ.val ψ.grad x i)
          = s * (χ.val x ^ 2 * θ.grad x i) * supercurrent C.M C.A ψ.val ψ.grad x i := by ring
        _ = s * (q * w.grad x i) * supercurrent C.M C.A ψ.val ψ.grad x i := by rw [hi]
        _ = q * (s * (w.grad x i * supercurrent C.M C.A ψ.val ψ.grad x i)) := by ring
    -- Combine `hIDA`, `hRR`, and `hcur`:
    have hquad_int : 2 * q * (s * transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) ≤
        ∫ x in D.Ω,
          ((χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) * ‖ψ.val x‖ ^ 2 -
           (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) := by
      have hI_χψ : Integrable (fun x => χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
        haveI : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two ?_
        refine MemLp.of_bound
          ((χ.memLp_val.aestronglyMeasurable.pow 2).mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2))
          (χ.bound ^ 2 * ψ.bound ^ 2) ?_
        filter_upwards [χ.ae_le, ψ.ae_le] with x h1 h2
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) (sq_nonneg _))]
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
        exact mul_le_mul hχ2 hψ2 (sq_nonneg _) (sq_nonneg _)
      have hI_rhs : Integrable (fun x => (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) +
          matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2)
          (volume.restrict D.Ω) := by
        have h1 := integrable_matNormSqR C χ.memLp_grad
        have h2 := integrable_matNormSqR C hω
        have h3 : Integrable (fun x => (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2)) * ‖ψ.val x‖ ^ 2)
            (volume.restrict D.Ω) := by
          haveI : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
          refine MemLp.integrable one_le_two (MemLp.of_bound ?_
            (χ.bound ^ 2 * (C.α_bound + |C.β_max| * ψ.bound ^ 2) * ψ.bound ^ 2) ?_)
          · exact ((χ.memLp_val.aestronglyMeasurable.pow 2).mul
              (C.α_meas.sub (C.β_meas.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)))).mul
              (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)
          · filter_upwards [χ.ae_le, C.α_ae_le, C.β_ae_bounds, ψ.ae_le] with x hχx hα hβ hψx
            have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
            have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
            have hβ_abs : |C.β x| ≤ |C.β_max| := by
              rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
            have hab : |C.α x - C.β x * ‖ψ.val x‖ ^ 2| ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 := by
              calc |C.α x - C.β x * ‖ψ.val x‖ ^ 2|
                  ≤ |C.α x| + |C.β x * ‖ψ.val x‖ ^ 2| := abs_sub _ _
                _ = |C.α x| + |C.β x| * ‖ψ.val x‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
                _ ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 :=
                    add_le_add hα (mul_le_mul hβ_abs hψ2 (sq_nonneg _) (abs_nonneg _))
            rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x)), abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
            exact mul_le_mul (mul_le_mul hχ2 hab (abs_nonneg _) (sq_nonneg _)) hψ2 (sq_nonneg _)
              (mul_nonneg (sq_nonneg _) (add_nonneg C.α_bound_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _))))
        have h4 : Integrable (fun x => (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) *
            ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
          have h2' : Integrable (fun x => χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) (volume.restrict D.Ω) := by
            refine (h2.const_mul (χ.bound ^ 2)).mono
              ((χ.memLp_val.aestronglyMeasurable.pow 2).mul h2.aestronglyMeasurable) ?_
            filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
            have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ω x)
            have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
            rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
                Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
            exact mul_le_mul_of_nonneg_right hχ2 hnn
          have hsum := h1.add h2'
          refine (hsum.const_mul (ψ.bound ^ 2)).mono
            (hsum.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
          filter_upwards [C.M_elliptic, ψ.ae_le] with x hMx hψx
          have hnn := add_nonneg (matNormSqR_nonneg C.m_min_pos.le hMx (χ.grad x))
            (mul_nonneg (sq_nonneg (χ.val x)) (matNormSqR_nonneg C.m_min_pos.le hMx (ω x)))
          have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
          dsimp only [Pi.add_apply]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ψ.bound) hnn)]
          nlinarith
        refine (h3.add h4).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
      have heq_sub : ∫ x in D.Ω,
          ((χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) * ‖ψ.val x‖ ^ 2 -
           (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) =
          (∫ x in D.Ω, (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) +
            matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2) -
          lam * (∫ x in D.Ω, χ.val x ^ 2 * ‖ψ.val x‖ ^ 2) := by
        rw [← integral_const_mul, ← integral_sub hI_rhs (hI_χψ.const_mul lam)]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        have hωM : matNormSqR (C.M x) (ω x) = matNormSqR (C.M x) (θ.grad x) := by
          unfold ω; rw [matNormSqR_smul, hs2, one_mul]
        rw [hωM]; ring
      rw [hcur] at hIDA
      linarith [hIDA, hRR, heq_sub]
    -- Pointwise maximize by `phiM` and integrate!
    have hI_phi : Integrable (fun x =>
        phiM M_inf_sq
          (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
      -- Dominated by `max(a, 0) * M_inf_sq` which is integrable!
      have h1 := integrable_matNormSqR C χ.memLp_grad
      have h2 := integrable_matNormSqR C θ.memLp_grad
      have h2' : Integrable (fun x => χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) (volume.restrict D.Ω) := by
        refine (h2.const_mul (χ.bound ^ 2)).mono
          ((χ.memLp_val.aestronglyMeasurable.pow 2).mul h2.aestronglyMeasurable) ?_
        filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
        have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (θ.grad x)
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        exact mul_le_mul_of_nonneg_right hχ2 hnn
      have h3 : Integrable (fun x => χ.val x ^ 2 * (C.α x - lam)) (volume.restrict D.Ω) := by
        haveI : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound
          ((χ.memLp_val.aestronglyMeasurable.pow 2).mul (C.α_meas.sub aestronglyMeasurable_const))
          (χ.bound ^ 2 * (C.α_bound + |lam|)) ?_)
        filter_upwards [χ.ae_le, C.α_ae_le] with x hχx hα
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        have hαl : |C.α x - lam| ≤ C.α_bound + |lam| :=
          le_trans (abs_sub _ _) (add_le_add hα le_rfl)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x))]
        exact mul_le_mul hχ2 hαl (abs_nonneg _) (sq_nonneg _)
      have ha_int : Integrable (fun x =>
          χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) (volume.restrict D.Ω) := by
        refine ((h3.add h2').add h1).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
      have hb_meas : AEStronglyMeasurable (fun x => χ.val x ^ 2 * C.β x) (volume.restrict D.Ω) :=
        (χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas
      have hphi_meas : AEStronglyMeasurable (fun x =>
          phiM M_inf_sq
            (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
              matNormSqR (C.M x) (χ.grad x))
            (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
        -- `phiM` is piecewise rational in `(a, b)`, hence measurable!
        unfold phiM
        let fa := ha_int.aestronglyMeasurable.mk _
        let fb := hb_meas.mk _
        have hfa : _ =ᵐ[volume.restrict D.Ω] fa := ha_int.aestronglyMeasurable.ae_eq_mk
        have hfb : _ =ᵐ[volume.restrict D.Ω] fb := hb_meas.ae_eq_mk
        have hm_fa : Measurable fa := ha_int.aestronglyMeasurable.measurable_mk
        have hm_fb : Measurable fb := hb_meas.measurable_mk
        have hm : Measurable (fun x => if fa x ≤ 0 then (0 : ℝ)
            else if fa x ≤ 2 * fb x * M_inf_sq then fa x ^ 2 / (4 * fb x)
            else fa x * M_inf_sq - fb x * M_inf_sq ^ 2) := by
          refine Measurable.ite (measurableSet_le hm_fa measurable_const) measurable_const ?_
          refine Measurable.ite (measurableSet_le hm_fa ((measurable_const.mul hm_fb).mul measurable_const))
            ((hm_fa.pow_const 2).div (measurable_const.mul hm_fb))
            ((hm_fa.mul measurable_const).sub (hm_fb.mul measurable_const))
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [hfa, hfb] with x h1 h2
        rw [h1, h2]
      refine (ha_int.norm.const_mul M_inf_sq).mono hphi_meas ?_
      filter_upwards [C.β_ae_bounds] with x hβ
      have hb_nn : 0 ≤ χ.val x ^ 2 * C.β x := mul_nonneg (sq_nonneg _) (le_trans C.β_min_pos.le hβ.1)
      have hnn := phiM_nonneg (a := χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
      have hle := phiM_le_mul_pos (a := χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
      rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
      have hmax : max (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) 0 ≤ |χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)| := max_le (le_abs_self _) (abs_nonneg _)
      nlinarith
    have hI_quad : Integrable (fun x =>
        (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) * ‖ψ.val x‖ ^ 2 -
        (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
      have h1 := integrable_matNormSqR C χ.memLp_grad
      have h2 := integrable_matNormSqR C θ.memLp_grad
      have h2' : Integrable (fun x => χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) (volume.restrict D.Ω) := by
        refine (h2.const_mul (χ.bound ^ 2)).mono
          ((χ.memLp_val.aestronglyMeasurable.pow 2).mul h2.aestronglyMeasurable) ?_
        filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
        have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (θ.grad x)
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        exact mul_le_mul_of_nonneg_right hχ2 hnn
      have h3 : Integrable (fun x => χ.val x ^ 2 * (C.α x - lam)) (volume.restrict D.Ω) := by
        haveI : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound
          ((χ.memLp_val.aestronglyMeasurable.pow 2).mul (C.α_meas.sub aestronglyMeasurable_const))
          (χ.bound ^ 2 * (C.α_bound + |lam|)) ?_)
        filter_upwards [χ.ae_le, C.α_ae_le] with x hχx hα
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        have hαl : |C.α x - lam| ≤ C.α_bound + |lam| :=
          le_trans (abs_sub _ _) (add_le_add hα le_rfl)
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x))]
        exact mul_le_mul hχ2 hαl (abs_nonneg _) (sq_nonneg _)
      have ha_int : Integrable (fun x =>
          χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) (volume.restrict D.Ω) :=
        ((h3.add h2').add h1).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
      have hA : Integrable (fun x =>
          (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
        refine (ha_int.norm.const_mul (ψ.bound ^ 2)).mono
          (ha_int.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
        filter_upwards [ψ.ae_le] with x hψx
        have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖),
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ψ.bound) (norm_nonneg _)), Real.norm_eq_abs]
        nlinarith [abs_nonneg (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))]
      have hB : Integrable (fun x => (χ.val x ^ 2 * C.β x) * (‖ψ.val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound
          (((χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas).mul
            ((ψ.memLp_val.aestronglyMeasurable.norm.pow 2).pow 2))
          (χ.bound ^ 2 * |C.β_max| * (ψ.bound ^ 2) ^ 2) ?_)
        filter_upwards [χ.ae_le, C.β_ae_bounds, ψ.ae_le] with x hχx hβ hψx
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
        have hβ_abs : |C.β x| ≤ |C.β_max| := by
          rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x)), abs_of_nonneg (sq_nonneg (‖ψ.val x‖ ^ 2))]
        have hψ4 : (‖ψ.val x‖ ^ 2) ^ 2 ≤ (ψ.bound ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖ψ.val x‖]
        exact mul_le_mul (mul_le_mul hχ2 hβ_abs (abs_nonneg _) (sq_nonneg _)) hψ4 (sq_nonneg _) (by positivity)
      exact hA.sub hB
    refine le_trans hquad_int (integral_mono_ae hI_quad hI_phi ?_)
    filter_upwards [C.β_ae_bounds, hψ_le] with x hβ hψx
    exact quad_le_phiM (mul_nonneg (sq_nonneg _) (le_trans C.β_min_pos.le hβ.1)) (sq_nonneg _) hψx
  -- Combine `s = 1` and `s = -1` and divide by `2 q > 0`.
  have hpos := hbound_sign 1 (by norm_num)
  have hneg := hbound_sign (-1) (by norm_num)
  have habs : 2 * q * |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
      ∫ x in D.Ω,
        phiM M_inf_sq
          (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x) := by
    rcases le_or_gt 0 (transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R) with hI | hI
    · rw [abs_of_nonneg hI]; linarith
    · rw [abs_of_neg hI]; linarith
  have h2q : 0 < 2 * q := by positivity
  calc |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R|
      = (1 / (2 * q)) * (2 * q * |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R|) := by
        field_simp [h2q.ne']
    _ ≤ (1 / (2 * q)) * _ := mul_le_mul_of_nonneg_left habs (by positivity)

/-! ## Theorem 1(b): Complementary Harmonic `η`-Modulus Ceiling (`T1b` and `T1b'`) -/

/-- **Theorem 1(b) (`thm:master`, eq. (T1b))**: For every `λ > 0`,
`|I| ≤ (π M_∞² G_M) / (2 λ) + ∫_Ω sin(π ψh) Φ_{M_∞²}(α/(2λ) + (λ/8 - 1/(4λ)) π² |∇ψh|_M², β/(2λ)) dV`. -/
theorem thm_master_b {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    {lam : ℝ} (hlam : 0 < lam) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
    (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * lam) +
    ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
      phiM M_inf_sq
        (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
        (C.β x / (2 * lam)) := by
  have hSob := provedSobolevCalculus D tr
  -- Step 1: Apply Lemma 4 with `f(s) = sin(π s)`.
  let f : ℝ → ℝ := fun s => Real.sin (Real.pi * s)
  let f' : ℝ → ℝ := fun s => Real.pi * Real.cos (Real.pi * s)
  let f'' : ℝ → ℝ := fun s => -(Real.pi ^ 2 * Real.sin (Real.pi * s))
  have hf_deriv : ∀ s ∈ Icc (-ψh.bound) ψh.bound, HasDerivAt f (f' s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    exact ((Real.hasDerivAt_sin (Real.pi * s)).comp s h1).congr_deriv (by dsimp only [f']; ring)
  have hf'_deriv : ∀ s ∈ Icc (-ψh.bound) ψh.bound, HasDerivAt f' (f'' s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    exact (((Real.hasDerivAt_cos (Real.pi * s)).comp s h1).const_mul Real.pi).congr_deriv
      (by dsimp only [f'']; ring)
  have hf''_cont : ContinuousOn f'' (Icc (-ψh.bound) ψh.bound) := by
    exact ((continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).neg).continuousOn
  have hIDB := lem_masterB hSob hψ hψh hM0 hψ_le f f' f''
    (by simp [f]) (by simp [f]) (by simp [f']; positivity) (by simp [f']; linarith [Real.pi_pos])
    hf_deriv hf'_deriv hf''_cont
  -- Drop the nonnegative Robin term in `hIDB` (since `0 ≤ sin(π ψh)` a.e. on `Γ_R`? Wait: we keep it if `f(traceR ψh) ≥ 0` or check!).
  -- Note: `sin(π s) ≥ 0` for `s ∈ [0, 1]`, and `traceR ψh ∈ [0, 1]` a.e. on `Γ_R`!
  -- Actually even simpler: on `Γ_R`, we don't even know `traceR ψh ∈ [0, 1]` from `IsHarmonicPotential` alone unless we use `posPart` trace!
  -- WAIT: Let's prove `0 ≤ traceR ψh ≤ 1` a.e. on `∂Ω` from `0 ≤ ψh ≤ 1` a.e. on `Ω` via `hSob.posPart`!
  -- Since `ψh = max ψh 0` a.e., `traceR ψh = max (traceR ψh) 0 ≥ 0`, and similarly `1 - ψh ≥ 0` gives `traceR ψh ≤ 1`!
  -- Let's prove that cleanly right here (3 lines!):
  have htr_rng : ∀ᵐ x ∂D.surf, 0 ≤ tr.traceR ψh.toWeakH1R x ∧ tr.traceR ψh.toWeakH1R x ≤ 1 := by
    obtain ⟨p, hp_val, _, hp_tr⟩ := hSob.posPart ψh.toWeakH1R
    have hp_eq : ∀ᵐ x ∂volume.restrict D.Ω, p.val x = ψh.val x := by
      filter_upwards [hψh.2.1] with x hx; rw [hp_val x, max_eq_left hx.1]
    have htr_p : ∀ᵐ x ∂D.surf, tr.traceR p x = tr.traceR ψh.toWeakH1R x := by
      have h1 := tr.traceR_smul 1 ψh.toWeakH1R p (by filter_upwards [hp_eq] with x hx; rw [one_mul, hx])
      filter_upwards [h1] with x hx; rw [hx, one_mul]
    let c1 : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top 1
    let oneSub : WeakH1LinfR D.Ω := c1.sub ψh
    obtain ⟨q, hq_val, _, hq_tr⟩ := hSob.posPart oneSub.toWeakH1R
    have hq_eq : ∀ᵐ x ∂volume.restrict D.Ω, q.val x = oneSub.val x := by
      filter_upwards [hψh.2.1] with x hx; rw [hq_val x]; exact max_eq_left (by change 0 ≤ 1 - ψh.val x; linarith)
    have htr_q : ∀ᵐ x ∂D.surf, tr.traceR q x = tr.traceR oneSub.toWeakH1R x := by
      have h1 := tr.traceR_smul 1 oneSub.toWeakH1R q (by filter_upwards [hq_eq] with x hx; rw [one_mul, hx])
      filter_upwards [h1] with x hx; rw [hx, one_mul]
    have htr_c1 := tr.traceR_const 1 c1.toWeakH1R (ae_of_all _ fun _ => rfl)
    have htr_os : ∀ᵐ x ∂D.surf, tr.traceR oneSub.toWeakH1R x = 1 - tr.traceR ψh.toWeakH1R x := by
      have hadd := tr.traceR_add oneSub.toWeakH1R ψh.toWeakH1R c1.toWeakH1R
        (ae_of_all _ fun x => by change (1 : ℝ) = (1 - ψh.val x) + ψh.val x; ring)
      filter_upwards [hadd, htr_c1] with x h1 h2; linarith
    filter_upwards [hp_tr, htr_p, hq_tr, htr_q, htr_os] with x h1 h2 h3 h4 h5
    constructor
    · have : tr.traceR ψh.toWeakH1R x = max (tr.traceR ψh.toWeakH1R x) 0 := by linarith
      rw [this]; exact le_max_right _ _
    · have : 1 - tr.traceR ψh.toWeakH1R x = max (1 - tr.traceR ψh.toWeakH1R x) 0 :=
        calc 1 - tr.traceR ψh.toWeakH1R x = tr.traceR oneSub.toWeakH1R x := h5.symm
          _ = tr.traceR q x := h4.symm
          _ = max (tr.traceR oneSub.toWeakH1R x) 0 := h3
          _ = max (1 - tr.traceR ψh.toWeakH1R x) 0 := by rw [h5]
      have hnn : 0 ≤ 1 - tr.traceR ψh.toWeakH1R x := by rw [this]; exact le_max_right _ _
      linarith
  have hRob_nn : 0 ≤ ∫ x in D.Γ_R,
      (1 / D.b x) * f (tr.traceR ψh.toWeakH1R x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.b_ae_ge, ae_restrict_of_ae htr_rng] with x hb hr
    have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb
    have hsin : 0 ≤ Real.sin (Real.pi * tr.traceR ψh.toWeakH1R x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1)
        (by nlinarith [Real.pi_pos])
    exact mul_nonneg (mul_nonneg (one_div_nonneg.mpr hbp.le) hsin) (sq_nonneg _)
  -- Simplify `hIDB` without Robin term (eq. 13).
  have hEq13 : ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) ≤
      (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) -
      (Real.pi ^ 2 / 2) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) +
      Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R := by
    have hf'sum : (f' 0 + |f' 1|) / 2 = Real.pi := by
      simp only [f', mul_zero, Real.cos_zero, mul_one, Real.cos_pi, mul_neg, abs_neg,
        abs_of_pos Real.pi_pos]; ring
    have hf''_int : ∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2 =
        -(Real.pi ^ 2 * ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_neg]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [f'']; ring)
    rw [hf'sum, hf''_int] at hIDB
    linarith [hIDB, hRob_nn]
  -- Step 2: `w = (1 - cos(π ψh)) / 2` is admissible, so `I = ∫ ∇w · J` by Lemma 1.
  let g : ℝ → ℝ := fun s => (1 - Real.cos (Real.pi * s)) / 2
  let g' : ℝ → ℝ := fun s => (Real.pi / 2) * Real.sin (Real.pi * s)
  have hg_deriv : ∀ s ∈ Icc (-ψh.bound) ψh.bound, HasDerivAt g (g' s) s := by
    intro s _
    have h1 : HasDerivAt (fun t : ℝ => Real.pi * t) Real.pi s := by
      simpa using (hasDerivAt_id s).const_mul Real.pi
    have h2 : HasDerivAt g ((0 - -Real.sin (Real.pi * s) * Real.pi) / 2) s :=
      ((hasDerivAt_const s (1 : ℝ)).sub ((Real.hasDerivAt_cos (Real.pi * s)).comp s h1)).div_const 2
    exact h2.congr_deriv (by dsimp only [g']; ring)
  have hg'_cont : ContinuousOn g' (Icc (-ψh.bound) ψh.bound) :=
    (continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))).continuousOn
  obtain ⟨w, hw_val, hw_grad, hw_tr⟩ := hSob.compC1 ψh g g' hg_deriv hg'_cont
  have hw_adm : IsAdmissiblePotential tr w := by
    constructor
    · filter_upwards [ae_restrict_of_ae hw_tr, hψh.1.1] with x h1 h2; rw [h1, h2]; simp [g]
    · filter_upwards [ae_restrict_of_ae hw_tr, hψh.1.2] with x h1 h2; rw [h1, h2]; simp [g]
  have hI_eq : transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R =
      transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R :=
    lem_cons_invariance hSob hψ ψh w hψh.1 hw_adm
  -- Step 3: Pointwise Cauchy–Schwarz + Young inequality with `lam > 0`.
  have hpt : ∀ᵐ x ∂volume.restrict D.Ω,
      |vecDotR (w.grad x) (supercurrent C.M C.A ψ.val ψ.grad x)| ≤
      (1 / (2 * lam)) * (Real.sin (Real.pi * ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) +
      (lam * Real.pi ^ 2 / 8) * (Real.sin (Real.pi * ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) := by
    filter_upwards [C.M_elliptic, hψh.2.1, ae_all_iff.mpr hw_grad] with x hMx hr hwg
    have hsin : 0 ≤ Real.sin (Real.pi * ψh.val x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1) (by nlinarith [Real.pi_pos])
    have hcs := vecDot_supercurrent_sq_le C.m_min_pos.le hMx (w.grad x) (ψ.val x) (covGrad C.A ψ.val ψ.grad x)
    have hwg_vec : w.grad x = fun i => ((Real.pi / 2) * Real.sin (Real.pi * ψh.val x)) * ψh.grad x i :=
      funext fun i => hwg i
    have hnw : matNormSqR (C.M x) (w.grad x) =
        (Real.pi ^ 2 / 4) * Real.sin (Real.pi * ψh.val x) ^ 2 * matNormSqR (C.M x) (ψh.grad x) := by
      rw [hwg_vec, matNormSqR_smul]; ring
    rw [hnw] at hcs
    let A := (1 / (2 * lam)) * (Real.sin (Real.pi * ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x))
    let B := (lam * Real.pi ^ 2 / 8) * (Real.sin (Real.pi * ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2)
    have hA_nn : 0 ≤ A := mul_nonneg (by positivity) (mul_nonneg hsin (matNormSqC_nonneg C.m_min_pos.le hMx _))
    have hB_nn : 0 ≤ B := mul_nonneg (by positivity)
      (mul_nonneg (mul_nonneg hsin (matNormSqR_nonneg C.m_min_pos.le hMx _)) (sq_nonneg _))
    have h4AB : 4 * A * B =
        ‖ψ.val x‖ ^ 2 * ((Real.pi ^ 2 / 4) * Real.sin (Real.pi * ψh.val x) ^ 2 * matNormSqR (C.M x) (ψh.grad x)) *
          matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) := by
      dsimp only [A, B]; field_simp [hlam.ne']; ring
    have hsq : (vecDotR (w.grad x) (supercurrent C.M C.A ψ.val ψ.grad x)) ^ 2 ≤ (A + B) ^ 2 := by
      unfold vecDotR supercurrent
      nlinarith [hcs, h4AB, sq_nonneg (A - B)]
    exact abs_le_of_sq_le_sq hsq (add_nonneg hA_nn hB_nn)
  -- Step 4: Integrate Step 3, substitute `hEq13`, and apply `quad_le_phiM` pointwise!
  have hI_sinD : Integrable (fun x => Real.sin (Real.pi * ψh.val x) *
      matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) (volume.restrict D.Ω) := by
    have hD := integrable_matNormSqC C (memLp_covGrad C ψ.toWeakH1C)
    refine (hD.const_mul 1).mono
      ((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        ψh.memLp_val.aestronglyMeasurable |>.mul hD.aestronglyMeasurable) ?_
    filter_upwards [C.M_elliptic] with x hMx
    have hnn := matNormSqC_nonneg C.m_min_pos.le hMx (covGrad C.A ψ.val ψ.grad x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn, one_mul, Real.norm_eq_abs, abs_of_nonneg hnn]
    exact mul_le_of_le_one_left hnn (Real.abs_sin_le_one _)
  have hI_sinG : Integrable (fun x => Real.sin (Real.pi * ψh.val x) *
      matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
    have hG := integrable_matNormSqR C ψh.memLp_grad
    refine (hG.const_mul (ψ.bound ^ 2)).mono
      ((((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        ψh.memLp_val.aestronglyMeasurable).mul hG.aestronglyMeasurable).mul
        (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards [C.M_elliptic, ψ.ae_le] with x hMx hψx
    have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
    have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hnn, abs_of_nonneg (sq_nonneg ‖ψ.val x‖),
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ψ.bound) hnn)]
    have h1 : |Real.sin (Real.pi * ψh.val x)| * matNormSqR (C.M x) (ψh.grad x) ≤ matNormSqR (C.M x) (ψh.grad x) :=
      mul_le_of_le_one_left hnn (Real.abs_sin_le_one _)
    nlinarith
  have hI_sinRHS : Integrable (fun x => Real.sin (Real.pi * ψh.val x) *
      (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
    have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_
      ((C.α_bound + |C.β_max| * ψ.bound ^ 2) * ψ.bound ^ 2) ?_)
    · exact (((Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        ψh.memLp_val.aestronglyMeasurable).mul
        (C.α_meas.sub (C.β_meas.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)))).mul
        (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)
    · filter_upwards [C.α_ae_le, C.β_ae_bounds, ψ.ae_le] with x hα hβ hψx
      have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      have hβ_abs : |C.β x| ≤ |C.β_max| := by
        rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
      have hab : |C.α x - C.β x * ‖ψ.val x‖ ^ 2| ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 := by
        calc |C.α x - C.β x * ‖ψ.val x‖ ^ 2|
            ≤ |C.α x| + |C.β x * ‖ψ.val x‖ ^ 2| := abs_sub _ _
          _ = |C.α x| + |C.β x| * ‖ψ.val x‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
          _ ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 :=
              add_le_add hα (mul_le_mul hβ_abs hψ2 (sq_nonneg _) (abs_nonneg _))
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
      have h1 : |Real.sin (Real.pi * ψh.val x)| * |C.α x - C.β x * ‖ψ.val x‖ ^ 2| ≤
          C.α_bound + |C.β_max| * ψ.bound ^ 2 :=
        le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) hab
      exact mul_le_mul h1 hψ2 (sq_nonneg _) (add_nonneg C.α_bound_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hIw_int : Integrable (fun x => vecDotR (w.grad x) (supercurrent C.M C.A ψ.val ψ.grad x))
      (volume.restrict D.Ω) := integrable_supercurrent_dot C ψ w.memLp_grad
  have hAbs_le : |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (1 / (2 * lam)) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
        matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) +
      (lam * Real.pi ^ 2 / 8) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
        matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) := by
    rw [hI_eq]
    unfold transportCurrent
    calc |∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A ψ.val ψ.grad x)|
        ≤ ∫ x in D.Ω, |vecDotR (w.grad x) (supercurrent C.M C.A ψ.val ψ.grad x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in D.Ω, ((1 / (2 * lam)) * (Real.sin (Real.pi * ψh.val x) *
            matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) +
            (lam * Real.pi ^ 2 / 8) * (Real.sin (Real.pi * ψh.val x) *
            matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2)) :=
          integral_mono_ae hIw_int.norm ((hI_sinD.const_mul _).add (hI_sinG.const_mul _)) hpt
      _ = _ := by
          rw [integral_add (hI_sinD.const_mul _) (hI_sinG.const_mul _),
              integral_const_mul, integral_const_mul]
  -- Combine `hAbs_le` with `hEq13` scaled by `1 / (2 * lam)`.
  have hStep4 : |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * lam) +
      ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
        ((C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) *
          ‖ψ.val x‖ ^ 2 - (C.β x / (2 * lam)) * (‖ψ.val x‖ ^ 2) ^ 2) := by
    have hEq13_s := mul_le_mul_of_nonneg_left hEq13 (one_div_nonneg.mpr (by positivity : (0 : ℝ) ≤ 2 * lam))
    have hcomb : (1 / (2 * lam)) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) +
        (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) =
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          ((C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) *
            ‖ψ.val x‖ ^ 2 - (C.β x / (2 * lam)) * (‖ψ.val x‖ ^ 2) ^ 2) := by
      rw [← integral_const_mul, ← integral_const_mul,
          ← integral_add (hI_sinRHS.const_mul _) (hI_sinG.const_mul _)]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    have hEq13_arith : (1 / (2 * lam)) *
        ((∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) -
         (Real.pi ^ 2 / 2) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) +
         Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) +
        (lam * Real.pi ^ 2 / 8) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) =
        (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * lam) +
        ((1 / (2 * lam)) * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) +
         (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * (∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2)) := by
      field_simp [hlam.ne']; ring
    linarith [hAbs_le, hEq13_s, hEq13_arith, hcomb]
  -- Apply `quad_le_phiM` pointwise inside the integral!
  have hI_quad : Integrable (fun x => Real.sin (Real.pi * ψh.val x) *
      ((C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) *
        ‖ψ.val x‖ ^ 2 - (C.β x / (2 * lam)) * (‖ψ.val x‖ ^ 2) ^ 2)) (volume.restrict D.Ω) := by
    refine ((hI_sinRHS.const_mul (1 / (2 * lam))).add
      (hI_sinG.const_mul ((lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2))).congr
      (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
  have hI_phi : Integrable (fun x => Real.sin (Real.pi * ψh.val x) *
      phiM M_inf_sq
        (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
        (C.β x / (2 * lam))) (volume.restrict D.Ω) := by
    have hG := integrable_matNormSqR C ψh.memLp_grad
    have ha_int : Integrable (fun x => C.α x / (2 * lam) +
        (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) (volume.restrict D.Ω) := by
      haveI : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      have hα_int : Integrable (fun x => C.α x / (2 * lam)) (volume.restrict D.Ω) := by
        refine MemLp.integrable one_le_two (MemLp.of_bound
          ((continuous_id.div_const (2 * lam)).comp_aestronglyMeasurable C.α_meas) (C.α_bound / (2 * lam)) ?_)
        filter_upwards [C.α_ae_le] with x hx
        rw [Real.norm_eq_abs, abs_div, abs_of_pos (by positivity : 0 < 2 * lam)]
        exact div_le_div_of_nonneg_right hx (by positivity)
      exact hα_int.add (hG.const_mul _)
    have hb_meas : AEStronglyMeasurable (fun x => C.β x / (2 * lam)) (volume.restrict D.Ω) :=
      (continuous_id.div_const (2 * lam)).comp_aestronglyMeasurable C.β_meas
    have hphi_meas : AEStronglyMeasurable (fun x => phiM M_inf_sq
        (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
        (C.β x / (2 * lam))) (volume.restrict D.Ω) := by
      unfold phiM
      let fa := ha_int.aestronglyMeasurable.mk _
      let fb := hb_meas.mk _
      have hfa := ha_int.aestronglyMeasurable.ae_eq_mk
      have hfb := hb_meas.ae_eq_mk
      have hm_fa := ha_int.aestronglyMeasurable.measurable_mk
      have hm_fb := hb_meas.measurable_mk
      have hm : Measurable (fun x => if fa x ≤ 0 then (0 : ℝ)
          else if fa x ≤ 2 * fb x * M_inf_sq then fa x ^ 2 / (4 * fb x)
          else fa x * M_inf_sq - fb x * M_inf_sq ^ 2) :=
        Measurable.ite (measurableSet_le hm_fa measurable_const) measurable_const
          (Measurable.ite (measurableSet_le hm_fa ((measurable_const.mul hm_fb).mul measurable_const))
            ((hm_fa.pow_const 2).div (measurable_const.mul hm_fb))
            ((hm_fa.mul measurable_const).sub (hm_fb.mul measurable_const)))
      refine hm.aestronglyMeasurable.congr ?_
      filter_upwards [hfa, hfb] with x h1 h2; rw [h1, h2]
    have hsin_meas : AEStronglyMeasurable (fun x => Real.sin (Real.pi * ψh.val x)) (volume.restrict D.Ω) :=
      (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
        ψh.memLp_val.aestronglyMeasurable
    refine (ha_int.norm.const_mul M_inf_sq).mono (hsin_meas.mul hphi_meas) ?_
    filter_upwards [C.β_ae_bounds] with x hβ
    have hb_nn : 0 ≤ C.β x / (2 * lam) := div_nonneg (le_trans C.β_min_pos.le hβ.1) (by positivity)
    have hnn := phiM_nonneg (a := C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) hM0 hb_nn
    have hle := phiM_le_mul_pos (a := C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) hM0 hb_nn
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
    have h1 : |Real.sin (Real.pi * ψh.val x)| * phiM M_inf_sq _ _ ≤ phiM M_inf_sq _ _ :=
      mul_le_of_le_one_left hnn (Real.abs_sin_le_one _)
    have h2 : max (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) 0 ≤
        |C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)| :=
      max_le (le_abs_self _) (abs_nonneg _)
    nlinarith
  have hMono : ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
      ((C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x)) *
        ‖ψ.val x‖ ^ 2 - (C.β x / (2 * lam)) * (‖ψ.val x‖ ^ 2) ^ 2) ≤
      ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
        phiM M_inf_sq
          (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
          (C.β x / (2 * lam)) := by
    refine integral_mono_ae hI_quad hI_phi ?_
    filter_upwards [hψh.2.1, C.β_ae_bounds, hψ_le] with x hr hβ hψx
    have hsin : 0 ≤ Real.sin (Real.pi * ψh.val x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1) (by nlinarith [Real.pi_pos])
    have hb_nn : 0 ≤ C.β x / (2 * lam) := div_nonneg (le_trans C.β_min_pos.le hβ.1) (by positivity)
    exact mul_le_mul_of_nonneg_left (quad_le_phiM hb_nn (sq_nonneg _) hψx) hsin
  linarith

/-- **Theorem 1(b') (`thm:master`, eq. (T1b'))**: Setting `λ = √2` eliminates `|∇ψh|_M²`
identically and yields the parameter-free corner-safe closed-form 3D bound (both exact and
with explicit numerical constants `1.111` and `0.0884`). -/
theorem thm_master_b_paramfree {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (Real.pi / (2 * Real.sqrt 2)) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      (1 / (8 * Real.sqrt 2)) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ((1111 : ℝ) / 1000) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      ((884 : ℝ) / 10000) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
  have hs2 : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hcancel : Real.sqrt 2 / 8 - 1 / (4 * Real.sqrt 2) = 0 := by
    field_simp [hs2.ne']
    nlinarith [hsq2]
  have h1b := thm_master_b hψ hψh hM0 hψ_le hs2
  simp only [hcancel, zero_mul, add_zero] at h1b
  -- Integrability of `sin(π ψh) * (α_+² / β)`
  have hI_rhs : Integrable (fun x => Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x))
      (volume.restrict D.Ω) := by
    haveI : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (C.α_bound ^ 2 / C.β_min) ?_)
    · have hsin : AEStronglyMeasurable (fun x => Real.sin (Real.pi * ψh.val x)) (volume.restrict D.Ω) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          ψh.memLp_val.aestronglyMeasurable
      have hnum : AEStronglyMeasurable (fun x => (max (C.α x) 0) ^ 2) (volume.restrict D.Ω) :=
        (C.α_meas.sup (aestronglyMeasurable_const (b := (0 : ℝ)))).pow 2
      have hden : AEStronglyMeasurable (fun x => (1 : ℝ) / C.β x) (volume.restrict D.Ω) :=
        ((measurable_const.div measurable_id).comp_aemeasurable C.β_meas.aemeasurable).aestronglyMeasurable
      have hdiv : AEStronglyMeasurable (fun x => (max (C.α x) 0) ^ 2 / C.β x) (volume.restrict D.Ω) :=
        (hnum.mul hden).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; ring)
      exact hsin.mul hdiv
    · filter_upwards [C.α_ae_le, C.β_ae_bounds] with x hα hβ
      have hbp : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβ.1
      have hmax : max (C.α x) 0 ≤ C.α_bound := max_le (le_trans (le_abs_self _) hα) C.α_bound_nonneg
      have hsq : (max (C.α x) 0) ^ 2 ≤ C.α_bound ^ 2 := by nlinarith [le_max_right (C.α x) 0]
      have hq_nn : 0 ≤ (max (C.α x) 0) ^ 2 / C.β x := div_nonneg (sq_nonneg _) hbp.le
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hq_nn]
      calc |Real.sin (Real.pi * ψh.val x)| * ((max (C.α x) 0) ^ 2 / C.β x)
          ≤ (max (C.α x) 0) ^ 2 / C.β x := mul_le_of_le_one_left hq_nn (Real.abs_sin_le_one _)
        _ ≤ C.α_bound ^ 2 / C.β_min := div_le_div₀ (sq_nonneg _) hsq C.β_min_pos hβ.1
  have hI_lhs : Integrable (fun x => Real.sin (Real.pi * ψh.val x) *
      phiM M_inf_sq (C.α x / (2 * Real.sqrt 2)) (C.β x / (2 * Real.sqrt 2))) (volume.restrict D.Ω) := by
    refine (hI_rhs.const_mul (1 / (8 * Real.sqrt 2))).mono ?_ ?_
    · have hsin : AEStronglyMeasurable (fun x => Real.sin (Real.pi * ψh.val x)) (volume.restrict D.Ω) :=
        (Real.continuous_sin.comp (continuous_const.mul continuous_id)).comp_aestronglyMeasurable
          ψh.memLp_val.aestronglyMeasurable
      have ha_m : AEStronglyMeasurable (fun x => C.α x / (2 * Real.sqrt 2)) (volume.restrict D.Ω) :=
        (continuous_id.div_const (2 * Real.sqrt 2)).comp_aestronglyMeasurable C.α_meas
      have hb_m : AEStronglyMeasurable (fun x => C.β x / (2 * Real.sqrt 2)) (volume.restrict D.Ω) :=
        (continuous_id.div_const (2 * Real.sqrt 2)).comp_aestronglyMeasurable C.β_meas
      let fa := ha_m.mk _
      let fb := hb_m.mk _
      have hm : Measurable (fun x => if fa x ≤ 0 then (0 : ℝ)
          else if fa x ≤ 2 * fb x * M_inf_sq then fa x ^ 2 / (4 * fb x)
          else fa x * M_inf_sq - fb x * M_inf_sq ^ 2) :=
        Measurable.ite (measurableSet_le ha_m.measurable_mk measurable_const) measurable_const
          (Measurable.ite (measurableSet_le ha_m.measurable_mk ((measurable_const.mul hb_m.measurable_mk).mul measurable_const))
            ((ha_m.measurable_mk.pow_const 2).div (measurable_const.mul hb_m.measurable_mk))
            ((ha_m.measurable_mk.mul measurable_const).sub (hb_m.measurable_mk.mul measurable_const)))
      have hphi_m : AEStronglyMeasurable (fun x => phiM M_inf_sq (C.α x / (2 * Real.sqrt 2)) (C.β x / (2 * Real.sqrt 2)))
          (volume.restrict D.Ω) := by
        unfold phiM
        refine hm.aestronglyMeasurable.congr ?_
        filter_upwards [ha_m.ae_eq_mk, hb_m.ae_eq_mk] with x h1 h2
        simp only [fa, fb, ← h1, ← h2]
      exact hsin.mul hphi_m
    · filter_upwards [hψh.2.1, C.β_ae_bounds] with x hr hβ
      have hsin : 0 ≤ Real.sin (Real.pi * ψh.val x) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1) (by nlinarith [Real.pi_pos])
      have hbp : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβ.1
      have hbd : 0 < C.β x / (2 * Real.sqrt 2) := div_pos hbp (by positivity)
      have hphi_le := phiM_le_sq_div (M := M_inf_sq) (a := C.α x / (2 * Real.sqrt 2)) hbd
      have hsimp : (max (C.α x / (2 * Real.sqrt 2)) 0) ^ 2 / (4 * (C.β x / (2 * Real.sqrt 2))) =
          (1 / (8 * Real.sqrt 2)) * ((max (C.α x) 0) ^ 2 / C.β x) := by
        have hmax_div : max (C.α x / (2 * Real.sqrt 2)) 0 = max (C.α x) 0 / (2 * Real.sqrt 2) := by
          rcases le_or_gt (C.α x) 0 with h | h
          · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h (by positivity)), zero_div]
          · rw [max_eq_left h.le, max_eq_left (div_nonneg h.le (by positivity))]
        rw [hmax_div]; field_simp [hs2.ne', hbp.ne']; ring
      rw [hsimp] at hphi_le
      have hphi_nn := phiM_nonneg (a := C.α x / (2 * Real.sqrt 2)) hM0 hbd.le
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hsin hphi_nn),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (by positivity) (mul_nonneg hsin (div_nonneg (sq_nonneg _) hbp.le)))]
      nlinarith
  have hInt_le : ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
      phiM M_inf_sq (C.α x / (2 * Real.sqrt 2)) (C.β x / (2 * Real.sqrt 2)) ≤
      (1 / (8 * Real.sqrt 2)) * ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
    rw [← integral_const_mul]
    refine integral_mono_ae hI_lhs (hI_rhs.const_mul _) ?_
    filter_upwards [hψh.2.1, C.β_ae_bounds] with x hr hβ
    have hsin : 0 ≤ Real.sin (Real.pi * ψh.val x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1) (by nlinarith [Real.pi_pos])
    have hbp : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβ.1
    have hbd : 0 < C.β x / (2 * Real.sqrt 2) := div_pos hbp (by positivity)
    have hphi_le := phiM_le_sq_div (M := M_inf_sq) (a := C.α x / (2 * Real.sqrt 2)) hbd
    have hmax_div : max (C.α x / (2 * Real.sqrt 2)) 0 = max (C.α x) 0 / (2 * Real.sqrt 2) := by
      rcases le_or_gt (C.α x) 0 with h | h
      · rw [max_eq_right h, max_eq_right (div_nonpos_of_nonpos_of_nonneg h (by positivity)), zero_div]
      · rw [max_eq_left h.le, max_eq_left (div_nonneg h.le (by positivity))]
    rw [hmax_div] at hphi_le
    have hsimp : (max (C.α x) 0 / (2 * Real.sqrt 2)) ^ 2 / (4 * (C.β x / (2 * Real.sqrt 2))) =
        (1 / (8 * Real.sqrt 2)) * ((max (C.α x) 0) ^ 2 / C.β x) := by
      field_simp [hs2.ne', hbp.ne']; ring
    rw [hsimp] at hphi_le
    nlinarith
  have hexact : |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (Real.pi / (2 * Real.sqrt 2)) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      (1 / (8 * Real.sqrt 2)) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
    have hfirst : (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * Real.sqrt 2) =
        (Real.pi / (2 * Real.sqrt 2)) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R := by ring
    linarith
  have hG_nn : 0 ≤ conductance D.Ω C.M ψh.toWeakH1R := by
    unfold conductance
    refine integral_nonneg_of_ae ?_
    filter_upwards [C.M_elliptic] with x hMx
    exact matNormSqR_nonneg C.m_min_pos.le hMx _
  have hInt_nn : 0 ≤ ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [hψh.2.1, C.β_ae_bounds] with x hr hβ
    have hsin : 0 ≤ Real.sin (Real.pi * ψh.val x) :=
      Real.sin_nonneg_of_nonneg_of_le_pi (mul_nonneg Real.pi_pos.le hr.1) (by nlinarith [Real.pi_pos])
    have hbp : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβ.1
    exact mul_nonneg hsin (div_nonneg (sq_nonneg _) hbp.le)
  refine ⟨hexact, ?_⟩
  have hnum1 := mul_le_mul_of_nonneg_right pi_div_two_sqrt_two_le (mul_nonneg hM0 hG_nn)
  have hnum2 := mul_le_mul_of_nonneg_right one_div_eight_sqrt_two_le hInt_nn
  linarith

/-- **End-to-End Lemma 2 + Theorem 1(b)/(b') + Theorem 3(a) (`thm_master_b_full`)**:
Given ONLY a weak GL solution `ψ`, a weak `M`-harmonic normal-state potential `ψh`, and
`M_inf_sq ≥ 0` bounding `α / β` in bulk (`hBulk`) and `|ψ|²` on contacts `Γ₀ ∪ Γ₁` (`hBdry`),
with ZERO bulk Sobolev axioms (`ClassicalSobolevCalculus` proved via `SobolevBridge`) and
ZERO `C²` regularity or assumed bulk `L^∞` bound `hψ_le`:
1. Proves the weak Stampacchia maximum principle `‖ψ(x)‖² ≤ M_inf_sq` a.e. (Lemma 2);
2. Proves the corner-safe 1-parameter harmonic-foliation ceiling `(T1b)` for all `λ > 0`;
3. Proves the parameter-free corner-safe ceiling `(T1b')` with exact constants `π/(2√2)`,
   `1/(8√2)` and explicit upper bounds `1.111`, `0.0884` (Theorem 1(b') & Theorem 3(a)). -/
theorem thm_master_b_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hBdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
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
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ((1111 : ℝ) / 1000) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      ((884 : ℝ) / 10000) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
  have hψ_le := lem_maxp hψ hM0 hBulk hBdry
  have hpf := thm_master_b_paramfree hψ hψh hM0 hψ_le
  exact ⟨hψ_le, fun lam hlam => thm_master_b hψ hψh hM0 hψ_le hlam, hpf.1, hpf.2⟩

/-- **End-to-End Lemma 2 + Theorem 1(a) (`thm_master_a_full`, eq. (T1a))**:
Inlines `lem_maxp` so `‖ψ‖² ≤ M_inf_sq` is proved rather than assumed. -/
theorem thm_master_a_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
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
        (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  have hψ_le := lem_maxp hψ hM0 hBulk hBdry
  exact ⟨hψ_le, thm_master_a hψ hM0 hψ_le χ θ w hχ hq hrel⟩

end SuperconductorCurrentLaw
