-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.CalcDerived
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Fundamental Weak Lemmas (Section 3: Lemmas 1–4)

Proves all four foundational weak `H¹ ∩ L^∞` lemmas of the paper:
- **Lemma 1 (`lem_cons_zero`, `lem_cons_invariance`)**: Weak Supercurrent Conservation and Flux Invariance.
- **Lemma 2 (`lem_maxp`)**: Weak Stampacchia Maximum Principle for `|ψ|`.
- **Lemma 3 (`lem_masterA`, `lem_masterA_periodic`, `lem_masterA_closed`)**: Master Identity A —
  Exact 3D Anisotropic Gauge-Shift Identity (including unconditional `χ ≡ 1` variants for periodic
  channels and closed rings).
- **Lemma 4 (`lem_masterB`)**: Master Identity B — Weak Harmonic-Foliated `η`-Modulus Inequality
  via the `δ`-cutoff and Lebesgue Dominated Convergence Theorem (no `C²` corner regularity required).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## Helper: Real-Part Extraction from `(GL-w)` -/

theorem integrable_rhs_GL {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (φ : WeakH1C D.Ω) (ψ : WeakH1LinfC D.Ω) :
    Integrable (fun x => star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x)
      (volume.restrict D.Ω) := by
  have hbd : ∀ᵐ x ∂volume.restrict D.Ω,
      ‖((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x‖ ≤
        (C.α_bound + |C.β_max| * ψ.bound ^ 2) * ψ.bound := by
    filter_upwards [C.α_ae_le, C.β_ae_bounds, ψ.ae_le] with x hα hβ hψ
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |C.α x - C.β x * ‖ψ.val x‖ ^ 2| ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 := by
      calc |C.α x - C.β x * ‖ψ.val x‖ ^ 2|
          ≤ |C.α x| + |C.β x * ‖ψ.val x‖ ^ 2| := abs_sub _ _
        _ = |C.α x| + |C.β x| * ‖ψ.val x‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
        _ ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 := by
            have hβ_abs : |C.β x| ≤ |C.β_max| := by
              rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]
              exact le_trans hβ.2 (le_abs_self _)
            have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
            exact add_le_add hα (mul_le_mul hβ_abs hψ2 (sq_nonneg _) (abs_nonneg _))
    exact mul_le_mul h1 hψ (norm_nonneg _) (add_nonneg C.α_bound_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
  have hmeas : AEStronglyMeasurable
      (fun x => ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x) (volume.restrict D.Ω) := by
    have h1 : AEStronglyMeasurable (fun x => C.α x - C.β x * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) :=
      C.α_meas.sub (C.β_meas.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2))
    exact (Complex.continuous_ofReal.comp_aestronglyMeasurable h1).mul ψ.memLp_val.aestronglyMeasurable
  have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  have hR : MemLp (fun x => ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x) 2 (volume.restrict D.Ω) :=
    MemLp.of_bound hmeas _ hbd
  have hL : MemLp (fun x => star (φ.val x)) 2 (volume.restrict D.Ω) := memLp_conj φ.memLp_val
  have hprod : Integrable (fun x => star (φ.val x) * (((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x))
      (volume.restrict D.Ω) := hL.integrable_mul hR
  refine hprod.congr (ae_of_all _ fun x => by ring)

theorem gl_real_part {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} {φ : WeakH1C D.Ω}
    (heq :
      (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)) +
      (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x ∂D.surf) =
      ∫ x in D.Ω, star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x) :
    (∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re) +
    (∫ x in D.Γ_R, (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf) =
    ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re := by
  have h1 := congrArg Complex.re heq
  rw [Complex.add_re] at h1
  have hI1 := integrable_matInnerC C (memLp_covGrad C φ) (memLp_covGrad C ψ.toWeakH1C)
  have hI2 := integrable_robin_C D tr φ ψ.toWeakH1C
  have hI3 := integrable_rhs_GL D C φ ψ
  rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI1,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI2,
      ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI3] at h1
  exact h1

/-! ## Lemma 1: Weak Supercurrent Conservation and Flux Invariance (`lem:cons`) -/

/-- **Lemma 1(1) (`lem:cons`)**: For every weak steady GL solution `ψ` and every real test function
`ζ ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` vanishing in trace on `Γ₀ ∪ Γ₁`, `∫_Ω ∇ζ · J dV = 0`. -/
theorem lem_cons_zero {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr) {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakGLSolution D C tr ψ)
    (ζ : WeakH1LinfR D.Ω) (hζ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) ζ.toWeakH1R) :
    ∫ x in D.Ω, vecDotR (ζ.grad x) (supercurrent C.M C.A ψ.val ψ.grad x) = 0 := by
  obtain ⟨ζψ, hval, hgrad, htr⟩ := mulRC_exists hSob ζ ψ
  let φ : WeakH1LinfC D.Ω := ζψ.smulC Complex.I
  have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
    have htrI := tr.traceC_smul Complex.I ζψ.toWeakH1C φ.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htrI' := ae_restrict_of_ae htrI (s := D.Γ₀ ∪ D.Γ₁)
    have htr' := ae_restrict_of_ae htr (s := D.Γ₀ ∪ D.Γ₁)
    filter_upwards [htrI', htr', hζ] with x h1 h2 h3
    rw [h1, h2, h3]; simp
  have hre := gl_real_part (hψ φ.toWeakH1C hφ_van)
  -- Show the Robin and RHS real parts vanish a.e.
  have hRob0 : ∫ x in D.Γ_R,
      (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf = 0 := by
    have htrI := ae_restrict_of_ae (tr.traceC_smul Complex.I ζψ.toWeakH1C φ.toWeakH1C (ae_of_all _ fun _ => rfl))
      (s := D.Γ_R)
    have htr' := ae_restrict_of_ae htr (s := D.Γ_R)
    have hae : (fun x => (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re)
        =ᵐ[D.surf.restrict D.Γ_R] (fun _ => (0 : ℝ)) := by
      filter_upwards [htrI, htr'] with x h1 h2
      rw [h1, h2]
      have hψ2 : star (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
          ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hfac : ((1 / D.b x : ℝ) : ℂ) * star (Complex.I * ((tr.traceR ζ.toWeakH1R x : ℂ) * tr.traceC ψ.toWeakH1C x)) *
            tr.traceC ψ.toWeakH1C x =
          -Complex.I * (((1 / D.b x * tr.traceR ζ.toWeakH1R x * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
        calc ((1 / D.b x : ℝ) : ℂ) * (-Complex.I * ((tr.traceR ζ.toWeakH1R x : ℂ) * (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x))) *
              tr.traceC ψ.toWeakH1C x
            = -Complex.I * (((1 / D.b x : ℝ) : ℂ) * (tr.traceR ζ.toWeakH1R x : ℂ) *
                ((starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x)) := by ring
          _ = -Complex.I * (((1 / D.b x * tr.traceR ζ.toWeakH1R x * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ)) := by
                rw [show (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
                    ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) from hψ2]
                push_cast; ring
      rw [hfac, re_neg_I_mul_ofReal]
    rw [integral_congr_ae hae, integral_zero]
  have hRHS0 : ∫ x in D.Ω,
      (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re = 0 := by
    have hae : (fun x => (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re)
        =ᵐ[volume.restrict D.Ω] (fun _ => (0 : ℝ)) := by
      refine ae_of_all _ fun x => ?_
      change (star (Complex.I * ζψ.val x) * _ * ψ.val x).re = 0
      rw [hval x]
      have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hfac : star (Complex.I * ((ζ.val x : ℂ) * ψ.val x)) *
            ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
          -Complex.I * (((ζ.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ)) := by
        simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
        calc -Complex.I * ((ζ.val x : ℂ) * (starRingEnd ℂ) (ψ.val x)) *
              ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
            = -Complex.I * ((ζ.val x : ℂ) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) *
                ((starRingEnd ℂ) (ψ.val x) * ψ.val x)) := by ring
          _ = -Complex.I * (((ζ.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ)) := by
                rw [hψ2]; push_cast; ring
      rw [hfac, re_neg_I_mul_ofReal]
    rw [integral_congr_ae hae, integral_zero]
  -- Simplify the LHS volume integrand a.e.
  have hLHS : ∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re =
      ∫ x in D.Ω, vecDotR (ζ.grad x) (supercurrent C.M C.A ψ.val ψ.grad x) := by
    have hgrad_all : ∀ᵐ x ∂volume.restrict D.Ω, ∀ i : Fin d,
        ζψ.grad x i = (ζ.grad x i : ℂ) * ψ.val x + (ζ.val x : ℂ) * ψ.grad x i :=
      ae_all_iff.mpr hgrad
    refine integral_congr_ae ?_
    filter_upwards [C.M_elliptic, hgrad_all] with x hMx hgx
    have hDφ : covGrad C.A φ.val φ.grad x =
        fun i => Complex.I * (ζ.grad x i : ℂ) * ψ.val x + Complex.I * (ζ.val x : ℂ) * covGrad C.A ψ.val ψ.grad x i := by
      ext i
      unfold covGrad
      change Complex.I * ζψ.grad x i - Complex.I * (C.A x i : ℂ) * (Complex.I * ζψ.val x) = _
      rw [hgx i, hval x]; ring
    rw [hDφ, matInnerC_add_left, Complex.add_re]
    have hterm2 : (matInnerC (C.M x) (fun i => Complex.I * (ζ.val x : ℂ) * covGrad C.A ψ.val ψ.grad x i)
        (covGrad C.A ψ.val ψ.grad x)).re = 0 := by
      rw [matInnerC_smul_left]
      have him := matInnerC_self_im hMx.1 (covGrad C.A ψ.val ψ.grad x)
      simp only [Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal, Complex.mul_re,
        Complex.neg_re, Complex.neg_im, Complex.I_re, Complex.I_im, Complex.ofReal_re,
        Complex.ofReal_im, him]
      ring
    have hterm1 : (matInnerC (C.M x) (fun i => Complex.I * (ζ.grad x i : ℂ) * ψ.val x)
        (covGrad C.A ψ.val ψ.grad x)).re =
        vecDotR (ζ.grad x) (supercurrent C.M C.A ψ.val ψ.grad x) := by
      unfold matInnerC vecDotR supercurrent
      simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : -Complex.I * (ζ.grad x i : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) *
            covGrad C.A ψ.val ψ.grad x j =
          ((ζ.grad x i * C.M x i j : ℝ) : ℂ) *
            (-Complex.I * ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j)) := by
        push_cast; ring
      rw [h1, Complex.re_ofReal_mul]
      simp [Complex.mul_re, mul_assoc]
    rw [hterm1, hterm2, add_zero]
  rw [hLHS, hRob0, hRHS0, add_zero] at hre
  exact hre

/-- **Lemma 1(2) (`lem:cons`)**: The weak transport supercurrent `I = ∫_Ω ∇w · J dV` is identical
for every admissible potential `w ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` with `w|_{Γ₀} = 0`, `w|_{Γ₁} = 1`. -/
theorem lem_cons_invariance {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr) {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakGLSolution D C tr ψ)
    (w₁ w₂ : WeakH1LinfR D.Ω)
    (hw₁ : IsAdmissiblePotential tr w₁) (hw₂ : IsAdmissiblePotential tr w₂) :
    transportCurrent D.Ω C.M C.A ψ.toWeakH1C w₁.toWeakH1R =
    transportCurrent D.Ω C.M C.A ψ.toWeakH1C w₂.toWeakH1R := by
  let ζ : WeakH1LinfR D.Ω := w₁.sub w₂
  have hζ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) ζ.toWeakH1R := by
    have htr_sub : ∀ᵐ x ∂D.surf, tr.traceR ζ.toWeakH1R x =
        tr.traceR w₁.toWeakH1R x - tr.traceR w₂.toWeakH1R x := by
      have hadd := tr.traceR_add ζ.toWeakH1R w₂.toWeakH1R w₁.toWeakH1R
        (ae_of_all _ fun x => by change w₁.val x = (w₁.val x - w₂.val x) + w₂.val x; ring)
      filter_upwards [hadd] with x hx
      linarith
    have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceR ζ.toWeakH1R x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_sub, hw₁.1, hw₂.1] with x h1 h2 h3
      linarith
    have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceR ζ.toWeakH1R x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_sub, hw₁.2, hw₂.2] with x h1 h2 h3
      linarith
    exact ae_restrict_union h0 h1
  have hzero := lem_cons_zero hSob hψ ζ hζ_van
  have hI1 := integrable_supercurrent_dot C ψ w₁.memLp_grad
  have hI2 := integrable_supercurrent_dot C ψ w₂.memLp_grad
  have hdiff : ∫ x in D.Ω, vecDotR (ζ.grad x) (supercurrent C.M C.A ψ.val ψ.grad x) =
      transportCurrent D.Ω C.M C.A ψ.toWeakH1C w₁.toWeakH1R -
      transportCurrent D.Ω C.M C.A ψ.toWeakH1C w₂.toWeakH1R := by
    unfold transportCurrent
    rw [← integral_sub hI1 hI2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold vecDotR
    change ∑ i, (w₁.grad x i - w₂.grad x i) * supercurrent C.M C.A ψ.val ψ.grad x i = _
    simp_rw [sub_mul, Finset.sum_sub_distrib]
  linarith

/-! ## Lemma 2: Weak Stampacchia Maximum Principle for `|ψ|` (`lem:maxp`) -/

/-- **Lemma 2 (`lem:maxp`)**: Every weak steady GL solution `ψ ∈ H¹(Ω; ℂ) ∩ L^∞(Ω; ℂ)` satisfies
`|ψ(x)|² ≤ M_∞²` a.e. in `Ω`, where `M_∞² ≥ max(0, ess sup_Ω α/β, ess sup_{Γ₀∪Γ₁} |ψ|²)`. -/
theorem lem_maxp {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hM_bulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hM_bdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq) :
    ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq := by
  have hSob := provedSobolevCalculus D tr
  obtain ⟨ns, hns_val, hns_grad, hns_tr⟩ := normSq_exists hSob ψ
  let cM : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top M_inf_sq
  let diff : WeakH1LinfR D.Ω := ns.sub cM
  obtain ⟨v, hv_val, hv_grad, hv_tr⟩ := posPartLinf_exists hSob diff
  obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := mulRC_exists hSob v ψ
  -- Show `v` and `φ = v ψ` vanish in trace on `Γ₀ ∪ Γ₁`.
  have htr_diff : ∀ᵐ x ∂D.surf, tr.traceR diff.toWeakH1R x = ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 - M_inf_sq := by
    have hadd := tr.traceR_add diff.toWeakH1R cM.toWeakH1R ns.toWeakH1R
      (ae_of_all _ fun x => by change ns.val x = (ns.val x - M_inf_sq) + M_inf_sq; ring)
    have hc := tr.traceR_const M_inf_sq cM.toWeakH1R (ae_of_all _ fun _ => rfl)
    filter_upwards [hadd, hc, hns_tr] with x h1 h2 h3
    linarith
  have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
    filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hv_tr,
      ae_restrict_of_ae htr_diff, hM_bdry] with x h1 h2 h3 h4
    rw [h1, h2, h3, max_eq_right (by linarith : ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 - M_inf_sq ≤ 0)]
    simp
  have hre := gl_real_part (hψ φ.toWeakH1C hφ_van)
  -- LHS volume integral ≥ 0
  have hLHS_nn : 0 ≤ ∫ x in D.Ω,
      (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re := by
    refine integral_nonneg_of_ae ?_
    have hφg := ae_all_iff.mpr hφ_grad
    have hvg := ae_all_iff.mpr hv_grad
    have hnsg := ae_all_iff.mpr hns_grad
    filter_upwards [C.M_elliptic, hφg, hvg, hnsg] with x hMx h1 h2 h3
    have hDφ : covGrad C.A φ.val φ.grad x =
        fun i => (v.val x : ℂ) * covGrad C.A ψ.val ψ.grad x i + (v.grad x i : ℂ) * ψ.val x := by
      ext i; unfold covGrad; rw [h1 i, hφ_val x]; ring
    rw [hDφ, matInnerC_add_left, Complex.add_re]
    have ht1 : 0 ≤ (matInnerC (C.M x) (fun i => (v.val x : ℂ) * covGrad C.A ψ.val ψ.grad x i)
        (covGrad C.A ψ.val ψ.grad x)).re := by
      rw [matInnerC_smul_left]
      have : (star (v.val x : ℂ) * matInnerC (C.M x) (covGrad C.A ψ.val ψ.grad x)
          (covGrad C.A ψ.val ψ.grad x)).re = v.val x * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) := by
        rw [Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl
      rw [this]
      have hv_nn : 0 ≤ v.val x := by rw [hv_val x]; exact le_max_right _ _
      exact mul_nonneg hv_nn (matNormSqC_nonneg C.m_min_pos.le hMx _)
    have ht2 : 0 ≤ (matInnerC (C.M x) (fun i => (v.grad x i : ℂ) * ψ.val x)
        (covGrad C.A ψ.val ψ.grad x)).re := by
      have heq : (matInnerC (C.M x) (fun i => (v.grad x i : ℂ) * ψ.val x)
          (covGrad C.A ψ.val ψ.grad x)).re =
          (1 / 2 : ℝ) * matInnerR (C.M x) (v.grad x) (ns.grad x) := by
        unfold matInnerC matInnerR
        simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hre_eq := re_star_grad_eq_re_star_covGrad (A := C.A) (ψ.val x) (ψ.grad x) x j
        have hnsj : ns.grad x j = 2 * ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j).re := by
          rw [h3 j]; exact congrArg (2 * ·) hre_eq
        have hterm : ((v.grad x i : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) *
              covGrad C.A ψ.val ψ.grad x j).re =
            v.grad x i * C.M x i j * ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j).re := by
          have : (v.grad x i : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) *
                covGrad C.A ψ.val ψ.grad x j =
              ((v.grad x i * C.M x i j : ℝ) : ℂ) *
                ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul]
        rw [hterm, hnsj]; ring
      rw [heq]
      by_cases hpos : 0 < diff.val x
      · have hvg_eq : v.grad x = ns.grad x := by
          ext i
          rw [h2 i, if_pos hpos]
          change ns.grad x i - 0 = ns.grad x i
          ring
        rw [hvg_eq]
        exact mul_nonneg (by positivity) (matNormSqR_nonneg C.m_min_pos.le hMx _)
      · have hvg_zero : v.grad x = 0 := by
          ext i; rw [h2 i, if_neg hpos]; rfl
        rw [hvg_zero]
        unfold matInnerR; simp
    exact add_nonneg ht1 ht2
  -- Robin integral ≥ 0
  have hRob_nn : 0 ≤ ∫ x in D.Γ_R,
      (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.b_ae_ge, ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hv_tr] with x hb h1 h2
    rw [h1]
    have hψ2 : (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
        ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfac : ((1 / D.b x : ℝ) : ℂ) * star ((tr.traceR v.toWeakH1R x : ℂ) * tr.traceC ψ.toWeakH1C x) *
          tr.traceC ψ.toWeakH1C x =
        (((1 / D.b x) * tr.traceR v.toWeakH1R x * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc ((1 / D.b x : ℝ) : ℂ) * ((tr.traceR v.toWeakH1R x : ℂ) * (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x)) *
            tr.traceC ψ.toWeakH1C x
          = ((1 / D.b x : ℝ) : ℂ) * (tr.traceR v.toWeakH1R x : ℂ) *
              ((starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x) := by ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [hfac, Complex.ofReal_re, h2]
    have hbpos : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb
    have hmax_nn : 0 ≤ max (tr.traceR diff.toWeakH1R x) 0 := le_max_right _ _
    positivity
  -- Simplify RHS integrand and show `-RHS integrand ≥ 0` a.e.
  have hRHS_eq : ∀ x, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re =
      v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 := by
    intro x
    rw [hφ_val x]
    have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfac : star ((v.val x : ℂ) * ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
        (((v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ)) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc (v.val x : ℂ) * (starRingEnd ℂ) (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
          = (v.val x : ℂ) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [hfac, Complex.ofReal_re]
  have hneg_nn : ∀ᵐ x ∂volume.restrict D.Ω,
      0 ≤ -(v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) := by
    filter_upwards [C.β_ae_bounds, hM_bulk] with x hβ hαβ
    rw [hv_val x]
    change 0 ≤ -(max (ns.val x - M_inf_sq) 0 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2)
    rw [hns_val x]
    by_cases hgt : M_inf_sq < ‖ψ.val x‖ ^ 2
    · have hβpos : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβ.1
      have hαle : C.α x ≤ M_inf_sq * C.β x := (div_le_iff₀ hβpos).mp hαβ
      have hsub : 0 ≤ -(C.α x - C.β x * ‖ψ.val x‖ ^ 2) := by nlinarith
      have hmax : 0 ≤ max (‖ψ.val x‖ ^ 2 - M_inf_sq) 0 := le_max_right _ _
      have hprod : 0 ≤ max (‖ψ.val x‖ ^ 2 - M_inf_sq) 0 * (-(C.α x - C.β x * ‖ψ.val x‖ ^ 2)) * ‖ψ.val x‖ ^ 2 :=
        mul_nonneg (mul_nonneg hmax hsub) (sq_nonneg _)
      linarith
    · push Not at hgt
      rw [max_eq_right (by linarith : ‖ψ.val x‖ ^ 2 - M_inf_sq ≤ 0)]
      simp
  have hInt_neg : Integrable (fun x => -(v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2))
      (volume.restrict D.Ω) := by
    have h := (integrable_rhs_GL D C φ.toWeakH1C ψ).re.neg
    simp only [RCLike.re_to_complex] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.neg_apply]; rw [hRHS_eq x]
  have hInt_le0 : ∫ x in D.Ω, -(v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) ≤ 0 := by
    rw [integral_neg]
    have hRHS_eq' : ∫ x in D.Ω, v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 =
        ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re :=
      integral_congr_ae (ae_of_all _ fun x => (hRHS_eq x).symm)
    linarith [hLHS_nn, hRob_nn, hre, hRHS_eq']
  have hInt_eq0 : ∫ x in D.Ω, -(v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) = 0 :=
    le_antisymm hInt_le0 (integral_nonneg_of_ae hneg_nn)
  have hae0 : (fun x => -(v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2))
      =ᵐ[volume.restrict D.Ω] 0 :=
    (integral_eq_zero_iff_of_nonneg_ae hneg_nn hInt_neg).mp hInt_eq0
  filter_upwards [hae0, C.β_ae_bounds, hM_bulk] with x hx hβ hαβ
  by_contra hgt
  push Not at hgt
  have hβpos : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβ.1
  have hαle : C.α x ≤ M_inf_sq * C.β x := (div_le_iff₀ hβpos).mp hαβ
  have hstrict : C.α x - C.β x * ‖ψ.val x‖ ^ 2 < 0 := by nlinarith
  have hvpos : 0 < v.val x := by
    rw [hv_val x]; change 0 < max (ns.val x - M_inf_sq) 0; rw [hns_val x]
    exact lt_max_of_lt_left (by linarith)
  have hψpos : 0 < ‖ψ.val x‖ ^ 2 := lt_of_le_of_lt hM0 hgt
  have hprod_pos : 0 < v.val x * (-(C.α x - C.β x * ‖ψ.val x‖ ^ 2)) * ‖ψ.val x‖ ^ 2 :=
    mul_pos (mul_pos hvpos (neg_pos.mpr hstrict)) hψpos
  change -(v.val x * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) = 0 at hx
  linarith

/-! ## Lemma 3: Master Identity A — Exact 3D Anisotropic Gauge-Shift Identity (`lem:masterA`) -/

/-- **Unconditional Master Identity A for `χ ≡ 1`** (used in Theorem 2(a), Theorem 4(b),
Theorem 5(a), and Theorem 6(a) with ZERO `ClassicalSobolevCalculus` assumptions!). -/
theorem lem_masterA_const_one {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω}
    (hGL_self :
      (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A ψ.val ψ.grad x) (covGrad C.A ψ.val ψ.grad x)) +
      (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x ∂D.surf) =
      ∫ x in D.Ω, star (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω)) :
    2 * (∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x)) +
    (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω ψ.val ψ.grad x)) +
    (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf) =
    ∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 := by
  have hre := gl_real_part hGL_self
  have hRob_eq : ∫ x in D.Γ_R,
      (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf =
      ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hψ2 : star (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
        ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [mul_assoc, hψ2, ← Complex.ofReal_mul, Complex.ofReal_re]
  have hRHS_eq : ∫ x in D.Ω, (star (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re =
      ∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : star (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
        (((C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      calc star (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
          = ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by
            simp only [Complex.star_def]; ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [h1, Complex.ofReal_re]
  -- Pointwise expansion of `|D_ω ψ|_M²`
  have hexp_ae : ∀ᵐ x ∂volume.restrict D.Ω,
      matNormSqC (C.M x) (covGradShift C.A ω ψ.val ψ.grad x) =
      matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) +
      matNormSqR (C.M x) (ω x) * ‖ψ.val x‖ ^ 2 -
      2 * vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) := by
    filter_upwards [C.M_elliptic] with x hMx
    have h1 := covGradShift_expand hMx.1 (1 : ℝ) (0 : Fin d → ℝ) (ω x) (ψ.val x) (covGrad C.A ψ.val ψ.grad x)
    have hcov : covGradShift C.A ω ψ.val ψ.grad x =
        fun i => ((1 : ℝ) : ℂ) * covGrad C.A ψ.val ψ.grad x i +
          ((((0 : Fin d → ℝ) i : ℝ) : ℂ) - Complex.I * ((1 : ℝ) : ℂ) * (ω x i : ℂ)) * ψ.val x := by
      ext i; unfold covGradShift covGrad; simp only [Pi.zero_apply]; push_cast; ring
    have h0 : matNormSqR (C.M x) 0 = 0 := by unfold matNormSqR matInnerR; simp
    rw [hcov, h1, h0]
    unfold vecDotR supercurrent
    simp only [Pi.zero_apply, zero_mul, Finset.sum_const_zero, mul_zero, one_pow, one_mul, zero_add, add_zero, mul_one]
  have hI_D := integrable_matNormSqC C (memLp_covGrad C ψ.toWeakH1C)
  have hI_ω : Integrable (fun x => matNormSqR (C.M x) (ω x) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
    have h1 := integrable_matNormSqR C hω
    refine (h1.const_mul (ψ.bound ^ 2)).mono ?_ ?_
    · exact h1.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)
    · filter_upwards [C.M_elliptic, ψ.ae_le] with x hMx hψx
      have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ω x)
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      nlinarith
  have hI_J := integrable_supercurrent_dot C ψ hω
  have hI_RHS : Integrable (fun x => (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
    have h := (integrable_rhs_GL D C ψ.toWeakH1C ψ).re
    simp only [RCLike.re_to_complex] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have h1 : star (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
        (((C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      calc star (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
          = ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by
            simp only [Complex.star_def]; ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [h1, Complex.ofReal_re]
  have hI_Dω : Integrable (fun x => matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) +
      matNormSqR (C.M x) (ω x) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := hI_D.add hI_ω
  have hInt_shift : ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω ψ.val ψ.grad x) =
      (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) +
      (∫ x in D.Ω, matNormSqR (C.M x) (ω x) * ‖ψ.val x‖ ^ 2) -
      2 * (∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x)) := by
    rw [integral_congr_ae hexp_ae, integral_sub hI_Dω (hI_J.const_mul 2),
        integral_add hI_D hI_ω, integral_const_mul]
  have hInt_rhs_add : ∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 =
      (∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) +
      (∫ x in D.Ω, matNormSqR (C.M x) (ω x) * ‖ψ.val x‖ ^ 2) := by
    rw [← integral_add hI_RHS hI_ω]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hRob_eq, hRHS_eq] at hre
  have hre' : (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) +
      (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf) =
      ∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 := hre
  linarith

/-- **Lemma 3 (`lem:masterA`)**: Exact 3D Anisotropic Gauge-Shift Identity (ID-A) for any
cutoff `χ ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` vanishing on `Γ₀ ∪ Γ₁` and any `ω ∈ L²(Ω; ℝ^d)`. -/
theorem lem_masterA {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr) {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakGLSolution D C tr ψ)
    (χ : WeakH1LinfR D.Ω) (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω)) :
    ∃ χψ : WeakH1LinfC D.Ω,
      (∀ x, χψ.val x = (χ.val x : ℂ) * ψ.val x) ∧
      VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) χψ.toWeakH1C ∧
      (∀ᵐ x ∂D.surf, tr.traceC χψ.toWeakH1C x = (tr.traceR χ.toWeakH1R x : ℂ) * tr.traceC ψ.toWeakH1C x) ∧
      2 * (∫ x in D.Ω, χ.val x ^ 2 * vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x)) +
      (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω χψ.val χψ.grad x)) +
      (∫ x in D.Γ_R, (1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf) =
      ∫ x in D.Ω, (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) +
        matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 := by
  obtain ⟨χψ, hχψ_val, hχψ_grad, hχψ_tr⟩ := mulRC_exists hSob χ ψ
  obtain ⟨χ2, hχ2_val, hχ2_grad, hχ2_tr⟩ := mulRR_exists hSob χ χ
  obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := mulRC_exists hSob χ2 ψ
  have hχψ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) χψ.toWeakH1C := by
    filter_upwards [ae_restrict_of_ae hχψ_tr, hχ] with x h1 h2
    rw [h1, h2]; simp
  have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
    filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hχ2_tr, hχ] with x h1 h2 h3
    rw [h1, h2, h3]; simp
  have hre := gl_real_part (hψ φ.toWeakH1C hφ_van)
  refine ⟨χψ, hχψ_val, hχψ_van, hχψ_tr, ?_⟩
  -- Step 2: rewrite `(GL-w)` real part for `φ = χ² ψ`.
  have hRob_eq : ∫ x in D.Γ_R,
      (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf =
      ∫ x in D.Γ_R, (1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf := by
    refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hχ2_tr] with x h1 h2
    rw [h1, h2]
    have hψ2 : (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
        ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfac : ((1 / D.b x : ℝ) : ℂ) *
          star (((tr.traceR χ.toWeakH1R x * tr.traceR χ.toWeakH1R x : ℝ) : ℂ) * tr.traceC ψ.toWeakH1C x) *
          tr.traceC ψ.toWeakH1C x =
        ((((1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ)) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc ((1 / D.b x : ℝ) : ℂ) * (((tr.traceR χ.toWeakH1R x * tr.traceR χ.toWeakH1R x : ℝ) : ℂ) *
              (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x)) * tr.traceC ψ.toWeakH1C x
          = ((1 / D.b x : ℝ) : ℂ) * ((tr.traceR χ.toWeakH1R x * tr.traceR χ.toWeakH1R x : ℝ) : ℂ) *
              ((starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x) := by ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [hfac, Complex.ofReal_re]
  have hRHS_eq : ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re =
      ∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hφ_val x, hχ2_val x]
    have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfac : star (((χ.val x * χ.val x : ℝ) : ℂ) * ψ.val x) *
          ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
        (((χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ)) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc ((χ.val x * χ.val x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.val x) *
            ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
          = ((χ.val x * χ.val x : ℝ) : ℂ) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) *
              ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [hfac, Complex.ofReal_re]
  -- Step 3: pointwise identity connecting `|D_ω(χψ)|_M²` and `Re((D(χ²ψ))* · M Dψ)`.
  have hdiff_ae : ∀ᵐ x ∂volume.restrict D.Ω,
      matNormSqC (C.M x) (covGradShift C.A ω χψ.val χψ.grad x) +
      2 * (χ.val x ^ 2 * vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x)) =
      (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re +
      (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 := by
    filter_upwards [C.M_elliptic, ae_all_iff.mpr hχψ_grad, ae_all_iff.mpr hχ2_grad, ae_all_iff.mpr hφ_grad]
      with x hMx h1 h2 h3
    have hDχψ : covGradShift C.A ω χψ.val χψ.grad x =
        fun i => (χ.val x : ℂ) * covGrad C.A ψ.val ψ.grad x i +
          ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * (ω x i : ℂ)) * ψ.val x := by
      ext i; unfold covGradShift covGrad; rw [h1 i, hχψ_val x]; push_cast; ring
    have hexp := covGradShift_expand hMx.1 (χ.val x) (χ.grad x) (ω x) (ψ.val x) (covGrad C.A ψ.val ψ.grad x)
    have hDφ : covGrad C.A φ.val φ.grad x =
        fun i => ((χ.val x ^ 2 : ℝ) : ℂ) * covGrad C.A ψ.val ψ.grad x i +
          ((2 * χ.val x * χ.grad x i : ℝ) : ℂ) * ψ.val x := by
      ext i; unfold covGrad; rw [h3 i, h2 i, hφ_val x, hχ2_val x]; push_cast; ring
    have hLHS_φ : (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re =
        χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) +
        2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j *
          (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x j).re)) := by
      rw [hDφ, matInnerC_add_left, Complex.add_re]
      have ht1 : (matInnerC (C.M x) (fun i => ((χ.val x ^ 2 : ℝ) : ℂ) * covGrad C.A ψ.val ψ.grad x i)
          (covGrad C.A ψ.val ψ.grad x)).re = χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) := by
        rw [matInnerC_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl
      have ht2 : (matInnerC (C.M x) (fun i => ((2 * χ.val x * χ.grad x i : ℝ) : ℂ) * ψ.val x)
          (covGrad C.A ψ.val ψ.grad x)).re =
          2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j *
            (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x j).re)) := by
        unfold matInnerC
        simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hterm : ((2 * χ.val x * χ.grad x i : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) *
              covGrad C.A ψ.val ψ.grad x j =
            ((2 * χ.val x * χ.grad x i * C.M x i j : ℝ) : ℂ) *
              ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j) := by push_cast; ring
        rw [hterm, Complex.re_ofReal_mul]; ring
      rw [ht1, ht2]
    rw [hDχψ, hexp, hLHS_φ]
    unfold vecDotR supercurrent
    ring
  -- Step 4: integrate and combine with `hre`.
  have hI_shift := integrable_matNormSqC C (memLp_covGradShift C χψ ω hω)
  have hI_J : Integrable (fun x => χ.val x ^ 2 * vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x))
      (volume.restrict D.Ω) := by
    have hJ := integrable_supercurrent_dot C ψ hω
    refine (hJ.norm.const_mul (χ.bound ^ 2)).mono ?_ ?_
    · exact (χ.memLp_val.aestronglyMeasurable.pow 2).mul hJ.aestronglyMeasurable
    · filter_upwards [χ.ae_le] with x hχx
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg _), Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg (sq_nonneg _) (norm_nonneg _)), Real.norm_eq_abs]
      have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by
        rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
      exact mul_le_mul_of_nonneg_right hχ2 (abs_nonneg _)
  have hI_φ : Integrable (fun x => (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re)
      (volume.restrict D.Ω) := by
    have h := (integrable_matInnerC C (memLp_covGrad C φ.toWeakH1C) (memLp_covGrad C ψ.toWeakH1C)).re
    simpa only [RCLike.re_to_complex] using h
  have hI_extra : Integrable
      (fun x => (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2)
      (volume.restrict D.Ω) := by
    have h1 := integrable_matNormSqR C χ.memLp_grad
    have h2 : Integrable (fun x => χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) (volume.restrict D.Ω) := by
      have hωM := integrable_matNormSqR C hω
      refine (hωM.const_mul (χ.bound ^ 2)).mono ?_ ?_
      · exact (χ.memLp_val.aestronglyMeasurable.pow 2).mul hωM.aestronglyMeasurable
      · filter_upwards [C.M_elliptic, χ.ae_le] with x hMx hχx
        have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ω x)
        rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn),
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
        have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by
          rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
        exact mul_le_mul_of_nonneg_right hχ2 hnn
    have hsum : Integrable (fun x => matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x))
        (volume.restrict D.Ω) := h1.add h2
    refine (hsum.const_mul (ψ.bound ^ 2)).mono ?_ ?_
    · exact hsum.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)
    · filter_upwards [C.M_elliptic, ψ.ae_le] with x hMx hψx
      have hnn1 := matNormSqR_nonneg C.m_min_pos.le hMx (χ.grad x)
      have hnn2 := mul_nonneg (sq_nonneg (χ.val x)) (matNormSqR_nonneg C.m_min_pos.le hMx (ω x))
      have hnn : 0 ≤ matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x) :=
        add_nonneg hnn1 hnn2
      rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
      have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      nlinarith
  have hI_RHS : Integrable (fun x => χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2)
      (volume.restrict D.Ω) := by
    have h := (integrable_rhs_GL D C φ.toWeakH1C ψ).re
    simp only [RCLike.re_to_complex] at h
    refine h.congr (ae_of_all _ fun x => ?_)
    dsimp only
    rw [hφ_val x, hχ2_val x]
    have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hfac : star (((χ.val x * χ.val x : ℝ) : ℂ) * ψ.val x) *
          ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
        (((χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ)) : ℂ) := by
      simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
      calc ((χ.val x * χ.val x : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.val x) *
            ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
          = ((χ.val x * χ.val x : ℝ) : ℂ) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) *
              ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by ring
        _ = _ := by rw [hψ2]; push_cast; ring
    rw [hfac, Complex.ofReal_re]
  have hInt_diff := integral_congr_ae hdiff_ae
  rw [integral_add hI_shift (hI_J.const_mul 2), integral_const_mul,
      integral_add hI_φ hI_extra] at hInt_diff
  have hInt_final : ∫ x in D.Ω,
      (χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) +
        matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 =
      (∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) +
      (∫ x in D.Ω, (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2) := by
    rw [← integral_add hI_RHS hI_extra]
    refine integral_congr_ae (ae_of_all _ fun x => by ring)
  rw [hRob_eq, hRHS_eq] at hre
  linarith

end SuperconductorCurrentLaw
