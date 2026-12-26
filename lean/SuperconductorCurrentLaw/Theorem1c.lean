-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem1
public import Mathlib.Analysis.Complex.Arg
public import Mathlib.Data.Rat.Cast.Order
public import Mathlib.Topology.Instances.Rat
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 1(c): Exact Short-Bridge Aslamazov–Larkin Law (`thm:master` (c), eq. (T1c))

Proves the exact short-bridge torsion bound (T1c):
`|I| ≤ ρ₀ ρ₁ G_M + 4 M_∞ F_max ‖τ‖_{L^∞} G_M + F_max² ‖τ‖_{L^∞}^{3/2} √(|Ω| G_M)`
and its exact `1.000000` Aslamazov–Larkin reduction on a uniform bridge of length `L` and
cross-section `A`:
`|I| ≤ G_I (1 + L² / (3 √3) + L⁴ / (108 √2)) → G_I` as `L → 0`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-- Density of `ℚ` in `ℝ` implies: if `Re(e^{-i q} z) ≤ c` for all `q : ℚ`, then `‖z‖ ≤ c`. -/
theorem norm_le_of_forall_rat_re_exp_mul_le {z : ℂ} {c : ℝ}
    (h : ∀ q : ℚ, (Complex.exp (-Complex.I * (q : ℂ)) * z).re ≤ c) :
    ‖z‖ ≤ c := by
  -- Use `θ = z.arg` and approximate `θ` by rationals `q_n → θ`.
  let θ : ℝ := Complex.arg z
  have hcont : Continuous (fun t : ℝ => (Complex.exp (-Complex.I * (t : ℂ)) * z).re) :=
    Complex.continuous_re.comp ((Complex.continuous_exp.comp
      (continuous_const.mul Complex.continuous_ofReal)).mul continuous_const)
  have hle_θ : (Complex.exp (-Complex.I * (θ : ℂ)) * z).re ≤ c := by
    have hdense : DenseRange (fun q : ℚ => (q : ℝ)) := Rat.denseRange_cast
    have hcl : IsClosed { t : ℝ | (Complex.exp (-Complex.I * (t : ℂ)) * z).re ≤ c } :=
      isClosed_le hcont continuous_const
    have hsub : Set.range (fun q : ℚ => (q : ℝ)) ⊆ { t : ℝ | (Complex.exp (-Complex.I * (t : ℂ)) * z).re ≤ c } := by
      rintro _ ⟨q, rfl⟩
      simpa [Complex.ofReal_ratCast] using h q
    exact (hcl.closure_subset_iff.mpr hsub) (by rw [hdense.closure_eq]; exact Set.mem_univ θ)
  have hval : (Complex.exp (-Complex.I * (θ : ℂ)) * z).re = ‖z‖ := by
    have hpolar : z = (‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I) := (Complex.norm_mul_exp_arg_mul_I z).symm
    conv_lhs => rw [hpolar]
    have hexp : Complex.exp (-Complex.I * (θ : ℂ)) * ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)) = (‖z‖ : ℂ) := by
      calc Complex.exp (-Complex.I * (θ : ℂ)) * ((‖z‖ : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
          = (‖z‖ : ℂ) * (Complex.exp (-Complex.I * (θ : ℂ)) * Complex.exp ((θ : ℂ) * Complex.I)) := by ring
        _ = (‖z‖ : ℂ) * Complex.exp (-Complex.I * (θ : ℂ) + (θ : ℂ) * Complex.I) := by rw [← Complex.exp_add]
        _ = (‖z‖ : ℂ) * Complex.exp 0 := by congr 2; ring
        _ = (‖z‖ : ℂ) := by simp
    rw [hexp, Complex.ofReal_re]
  linarith

/-- **Theorem 1(c) (`thm:master` (c), eq. (T1c))**: Exact Short-Bridge Aslamazov–Larkin Law.
Given `ClassicalSobolevCalculus`, `TraceOp`, a weak GL solution `ψ` with zero vector potential
`C.A = 0` a.e. and zero Robin measure `D.surf.restrict D.Γ_R = 0`, constant-modulus/phase boundary
traces `ρ₀ e^{i φ₀}` on `Γ₀` and `ρ₁ e^{i φ₁}` on `Γ₁` (`0 ≤ ρ₀, ρ₁ ≤ M_inf`), bulk forcing bound
`|α - β |ψ|²| |ψ| ≤ F_max` a.e., weak `M`-harmonic potential `ψh`, weak torsion function `τ`
bounded by `τ_max ≥ 0`, and mixed-boundary Poincaré positivity `0 < lambdaMix` (Evans §5.8.1;
Ziemer Cor. 4.5.2), proves (T1c). -/
theorem thm_master_c {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    (hA0 : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, C.A x i = 0)
    (hΓR : D.surf.restrict D.Γ_R = 0)
    {ρ₀ ρ₁ φ₀ φ₁ M_inf F_max τ_max : ℝ}
    (hρ₀_nn : 0 ≤ ρ₀) (hρ₁_nn : 0 ≤ ρ₁) (hρ₀_le : ρ₀ ≤ M_inf) (hρ₁_le : ρ₁ ≤ M_inf)
    (hM_nn : 0 ≤ M_inf) (hF_nn : 0 ≤ F_max) (hτ_nn : 0 ≤ τ_max)
    (hψ_bdry0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceC ψ.toWeakH1C x = (ρ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
    (hψ_bdry1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceC ψ.toWeakH1C x = (ρ₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hF_ae : ∀ᵐ x ∂volume.restrict D.Ω, |C.α x - C.β x * ‖ψ.val x‖ ^ 2| * ‖ψ.val x‖ ≤ F_max)
    {τ : WeakH1LinfR D.Ω} (hτ : IsWeakTorsion D C.M tr τ τ_max)
    (hPoincare : 0 < lambdaMix D C.M C.A tr) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ρ₀ * ρ₁ * conductance D.Ω C.M ψh.toWeakH1R +
      4 * M_inf * F_max * τ_max * conductance D.Ω C.M ψh.toWeakH1R +
      F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) *
        Real.sqrt ((volume D.Ω).toReal * conductance D.Ω C.M ψh.toWeakH1R) := by
  have hSob := provedSobolevCalculus D tr
  let z₀ : ℂ := (ρ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ))
  let z₁ : ℂ := (ρ₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ))
  let c1 : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top 1
  let oneSub : WeakH1LinfR D.Ω := c1.sub ψh
  -- Step 1: `ψ₀ = (1 - ψh) z₀ + ψh z₁` and `v = ψ - ψ₀ ∈ V₀`.
  let t0 : WeakH1LinfC D.Ω := oneSub.toC.smulC z₀
  let t1 : WeakH1LinfC D.Ω := ψh.toC.smulC z₁
  let ψ₀ : WeakH1LinfC D.Ω := {
    val := fun x => t0.val x + t1.val x
    grad := fun x i => t0.grad x i + t1.grad x i
    memLp_val := t0.memLp_val.add t1.memLp_val
    memLp_grad := fun i => (t0.memLp_grad i).add (t1.memLp_grad i)
    hasGrad := t0.hasGrad.add t0.memLp_val t1.memLp_val t0.memLp_grad t1.memLp_grad t1.hasGrad
    bound := t0.bound + t1.bound
    bound_nonneg := add_nonneg t0.bound_nonneg t1.bound_nonneg
    ae_le := by
      filter_upwards [t0.ae_le, t1.ae_le] with x h1 h2
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
  }
  let neg_ψ₀ : WeakH1LinfC D.Ω := ψ₀.smulC (-1)
  let v : WeakH1LinfC D.Ω := {
    val := fun x => ψ.val x + neg_ψ₀.val x
    grad := fun x i => ψ.grad x i + neg_ψ₀.grad x i
    memLp_val := ψ.memLp_val.add neg_ψ₀.memLp_val
    memLp_grad := fun i => (ψ.memLp_grad i).add (neg_ψ₀.memLp_grad i)
    hasGrad := ψ.hasGrad.add ψ.memLp_val neg_ψ₀.memLp_val ψ.memLp_grad neg_ψ₀.memLp_grad neg_ψ₀.hasGrad
    bound := ψ.bound + neg_ψ₀.bound
    bound_nonneg := add_nonneg ψ.bound_nonneg neg_ψ₀.bound_nonneg
    ae_le := by
      filter_upwards [ψ.ae_le, neg_ψ₀.ae_le] with x h1 h2
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
  }
  have hv_val : ∀ x, v.val x = ψ.val x - ψ₀.val x := fun x => by
    change ψ.val x + (-1 : ℂ) * ψ₀.val x = _; ring
  have hv_grad : ∀ x i, v.grad x i = ψ.grad x i - ψ₀.grad x i := fun x i => by
    change ψ.grad x i + (-1 : ℂ) * ψ₀.grad x i = _; ring
  have hψ₀_grad : ∀ x i, ψ₀.grad x i = (z₁ - z₀) * (ψh.grad x i : ℂ) := fun x i => by
    change z₀ * ((0 - ψh.grad x i : ℝ) : ℂ) + z₁ * (ψh.grad x i : ℂ) = _; push_cast; ring
  -- Trace of `v` vanishes on `Γ₀ ∪ Γ₁`!
  have hv_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) v.toWeakH1C := by
    have htr_c1 := tr.traceR_const 1 c1.toWeakH1R (ae_of_all _ fun _ => rfl)
    have htr_os : ∀ᵐ x ∂D.surf, tr.traceR oneSub.toWeakH1R x = 1 - tr.traceR ψh.toWeakH1R x := by
      have hadd := tr.traceR_add oneSub.toWeakH1R ψh.toWeakH1R c1.toWeakH1R
        (ae_of_all _ fun x => by change (1 : ℝ) = (1 - ψh.val x) + ψh.val x; ring)
      filter_upwards [hadd, htr_c1] with x h1 h2; linarith
    have htr_t0 := tr.traceC_smul z₀ oneSub.toC.toWeakH1C t0.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_t1 := tr.traceC_smul z₁ ψh.toC.toWeakH1C t1.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_osC := tr.trace_ofReal oneSub.toWeakH1R oneSub.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_ψhC := tr.trace_ofReal ψh.toWeakH1R ψh.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_ψ₀ := tr.traceC_add t0.toWeakH1C t1.toWeakH1C ψ₀.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_neg := tr.traceC_smul (-1) ψ₀.toWeakH1C neg_ψ₀.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_v := tr.traceC_add ψ.toWeakH1C neg_ψ₀.toWeakH1C v.toWeakH1C (ae_of_all _ fun _ => rfl)
    have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceC v.toWeakH1C x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_v, ae_restrict_of_ae htr_neg, ae_restrict_of_ae htr_ψ₀,
        ae_restrict_of_ae htr_t0, ae_restrict_of_ae htr_t1, ae_restrict_of_ae htr_osC,
        ae_restrict_of_ae htr_ψhC, ae_restrict_of_ae htr_os, hψh.1.1, hψ_bdry0]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      change z₀ + (-1 : ℂ) * (z₀ * ((1 - 0 : ℝ) : ℂ) + z₁ * ((0 : ℝ) : ℂ)) = 0
      simp
    have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceC v.toWeakH1C x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_v, ae_restrict_of_ae htr_neg, ae_restrict_of_ae htr_ψ₀,
        ae_restrict_of_ae htr_t0, ae_restrict_of_ae htr_t1, ae_restrict_of_ae htr_osC,
        ae_restrict_of_ae htr_ψhC, ae_restrict_of_ae htr_os, hψh.1.2, hψ_bdry1]
        with x h1 h2 h3 h4 h5 h6 h7 h8 h9 h10
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10]
      change z₁ + (-1 : ℂ) * (z₀ * ((1 - 1 : ℝ) : ℂ) + z₁ * ((1 : ℝ) : ℂ)) = 0
      simp
    exact ae_restrict_union h0 h1
  -- Weak equation for `v`: `∫ (∇φ)* · M ∇v = ∫ φ* f` for all `φ ∈ V₀`.
  have hv_weak : ∀ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ →
      ∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (v.grad x) =
      ∫ x in D.Ω, star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x := by
    intro φ hφ_van
    have hGL := hψ φ hφ_van
    rw [hΓR, integral_zero_measure, add_zero] at hGL
    have hcov_eq : ∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x) =
        ∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (ψ.grad x) := by
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hA0] with x hAx
      have h1 : covGrad C.A φ.val φ.grad x = φ.grad x := by ext i; unfold covGrad; rw [hAx i]; simp
      have h2 : covGrad C.A ψ.val ψ.grad x = ψ.grad x := by ext i; unfold covGrad; rw [hAx i]; simp
      rw [h1, h2]
    -- Show `∫ (∇φ)* · M ∇ψ₀ = 0` by `M`-harmonicity of `ψh` (applied to `Re φ` and `Im φ`)!
    have hψ₀_harm : ∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (ψ₀.grad x) = 0 := by
      -- Build real and imaginary parts of `φ : WeakH1C D.Ω`
      let φre : WeakH1R D.Ω := {
        val := fun x => (φ.val x).re, grad := fun x i => (φ.grad x i).re,
        memLp_val := memLp_re φ.memLp_val, memLp_grad := fun i => memLp_re (φ.memLp_grad i),
        hasGrad := by
          intro i η hη hsupp hsub
          have h := congrArg Complex.re (φ.hasGrad i η hη hsupp hsub)
          have hd_mem : MemLp (fun x => (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ)) 2 (volume.restrict D.Ω) :=
            ((Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
              ((hasCompactSupport_fderiv_apply hsupp i).comp_left Complex.ofReal_zero) (μ := volume)).restrict D.Ω
          have hη_mem : MemLp (fun x => (η x : ℂ)) 2 (volume.restrict D.Ω) :=
            ((Complex.continuous_ofReal.comp hη.continuous).memLp_of_hasCompactSupport
              (hsupp.comp_left Complex.ofReal_zero) (μ := volume)).restrict D.Ω
          have hI1 : Integrable (fun x => φ.val x * (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ)) (volume.restrict D.Ω) :=
            φ.memLp_val.integrable_mul hd_mem
          have hI2 : Integrable (fun x => φ.grad x i * (η x : ℂ)) (volume.restrict D.Ω) :=
            (φ.memLp_grad i).integrable_mul hη_mem
          have hL : (∫ x in D.Ω, φ.val x * (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ)).re =
              ∫ x in D.Ω, (φ.val x).re * fderiv ℝ η x (EuclideanSpace.single i 1) := by
            rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI1]
            refine integral_congr_ae (ae_of_all _ fun x => by simp [Complex.reCLM_apply, Complex.mul_re])
          have hR : (∫ x in D.Ω, φ.grad x i * (η x : ℂ)).re = ∫ x in D.Ω, (φ.grad x i).re * η x := by
            rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI2]
            refine integral_congr_ae (ae_of_all _ fun x => by simp [Complex.reCLM_apply, Complex.mul_re])
          rw [hL, Complex.neg_re, hR] at h; exact h
      }
      let negIφ : WeakH1C D.Ω := {
        val := fun x => -Complex.I * φ.val x, grad := fun x i => -Complex.I * φ.grad x i,
        memLp_val := φ.memLp_val.const_mul (-Complex.I),
        memLp_grad := fun i => (φ.memLp_grad i).const_mul (-Complex.I),
        hasGrad := φ.hasGrad.smul (-Complex.I)
      }
      let φim : WeakH1R D.Ω := {
        val := fun x => (negIφ.val x).re, grad := fun x i => (negIφ.grad x i).re,
        memLp_val := memLp_re negIφ.memLp_val, memLp_grad := fun i => memLp_re (negIφ.memLp_grad i),
        hasGrad := by
          intro i η hη hsupp hsub
          have h := congrArg Complex.re (negIφ.hasGrad i η hη hsupp hsub)
          have hd_mem : MemLp (fun x => (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ)) 2 (volume.restrict D.Ω) :=
            ((Complex.continuous_ofReal.comp ((hη.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
              ((hasCompactSupport_fderiv_apply hsupp i).comp_left Complex.ofReal_zero) (μ := volume)).restrict D.Ω
          have hη_mem : MemLp (fun x => (η x : ℂ)) 2 (volume.restrict D.Ω) :=
            ((Complex.continuous_ofReal.comp hη.continuous).memLp_of_hasCompactSupport
              (hsupp.comp_left Complex.ofReal_zero) (μ := volume)).restrict D.Ω
          have hI1 : Integrable (fun x => negIφ.val x * (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ)) (volume.restrict D.Ω) :=
            negIφ.memLp_val.integrable_mul hd_mem
          have hI2 : Integrable (fun x => negIφ.grad x i * (η x : ℂ)) (volume.restrict D.Ω) :=
            (negIφ.memLp_grad i).integrable_mul hη_mem
          have hL : (∫ x in D.Ω, negIφ.val x * (fderiv ℝ η x (EuclideanSpace.single i 1) : ℂ)).re =
              ∫ x in D.Ω, (negIφ.val x).re * fderiv ℝ η x (EuclideanSpace.single i 1) := by
            rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI1]
            refine integral_congr_ae (ae_of_all _ fun x => by simp [Complex.reCLM_apply, Complex.mul_re])
          have hR : (∫ x in D.Ω, negIφ.grad x i * (η x : ℂ)).re = ∫ x in D.Ω, (negIφ.grad x i).re * η x := by
            rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI2]
            refine integral_congr_ae (ae_of_all _ fun x => by simp [Complex.reCLM_apply, Complex.mul_re])
          rw [hL, Complex.neg_re, hR] at h; exact h
      }
      have hre_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) φre := by
        filter_upwards [ae_restrict_of_ae (tr.traceC_re φ φre (ae_of_all _ fun _ => rfl)), hφ_van] with x h1 h2
        rw [h1, h2]; simp
      have him_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) φim := by
        have h1 := tr.traceC_smul (-Complex.I) φ negIφ (ae_of_all _ fun _ => rfl)
        have h2 := tr.traceC_re negIφ φim (ae_of_all _ fun _ => rfl)
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, hφ_van] with x hx1 hx2 hx3
        rw [hx2, hx1, hx3]; simp
      have h0re := hψh.2.2 φre hre_van
      have h0im := hψh.2.2 φim him_van
      have hsplit : ∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (ψ₀.grad x) =
          (z₁ - z₀) * (((∫ x in D.Ω, matInnerR (C.M x) (φre.grad x) (ψh.grad x) : ℝ) : ℂ) -
            Complex.I * ((∫ x in D.Ω, matInnerR (C.M x) (φim.grad x) (ψh.grad x) : ℝ) : ℂ)) := by
        have hIr := integrable_matInnerR C φre.memLp_grad ψh.memLp_grad
        have hIi := integrable_matInnerR C φim.memLp_grad ψh.memLp_grad
        have hIrC : Integrable (fun x => (matInnerR (C.M x) (φre.grad x) (ψh.grad x) : ℂ)) (volume.restrict D.Ω) :=
          Complex.ofRealCLM.integrable_comp hIr
        have hIiC : Integrable (fun x => Complex.I * (matInnerR (C.M x) (φim.grad x) (ψh.grad x) : ℂ)) (volume.restrict D.Ω) :=
          (Complex.ofRealCLM.integrable_comp hIi).const_mul Complex.I
        have hr1 : ((∫ x in D.Ω, matInnerR (C.M x) (φre.grad x) (ψh.grad x) : ℝ) : ℂ) =
            ∫ x in D.Ω, (matInnerR (C.M x) (φre.grad x) (ψh.grad x) : ℂ) := (integral_ofReal).symm
        have hr2 : ((∫ x in D.Ω, matInnerR (C.M x) (φim.grad x) (ψh.grad x) : ℝ) : ℂ) =
            ∫ x in D.Ω, (matInnerR (C.M x) (φim.grad x) (ψh.grad x) : ℂ) := (integral_ofReal).symm
        rw [hr1, hr2, ← integral_const_mul, ← integral_sub hIrC hIiC, ← integral_const_mul]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only [Pi.sub_apply]
        unfold matInnerC matInnerR
        simp_rw [hψ₀_grad x]
        push_cast
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hre_im : star (φ.grad x i) = ((φre.grad x i : ℂ) - Complex.I * (φim.grad x i : ℂ)) := by
          apply Complex.ext
          · simp [φre, φim, negIφ, Complex.star_def]
          · simp [φre, φim, negIφ, Complex.star_def]
        rw [hre_im]; ring
      rw [hsplit, h0re, h0im]; simp
    have hIψ := integrable_matInnerC C φ.memLp_grad ψ.memLp_grad
    have hIψ₀ := integrable_matInnerC C φ.memLp_grad ψ₀.memLp_grad
    have hsub : ∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (v.grad x) =
        (∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (ψ.grad x)) -
        (∫ x in D.Ω, matInnerC (C.M x) (φ.grad x) (ψ₀.grad x)) := by
      rw [← integral_sub hIψ hIψ₀]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only [Pi.sub_apply]
      unfold matInnerC
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hv_grad x j]; ring
    rw [hsub, hψ₀_harm, sub_zero, ← hcov_eq, hGL]
  -- Step 2: Pointwise bound `‖v x‖ ≤ F_max * τ.val x ≤ F_max * τ_max` a.e.!
  have hv_le_τ : ∀ᵐ x ∂volume.restrict D.Ω, ‖v.val x‖ ≤ F_max * τ.val x := by
    have hrat : ∀ q : ℚ, ∀ᵐ x ∂volume.restrict D.Ω,
        (Complex.exp (-Complex.I * (q : ℂ)) * v.val x).re ≤ F_max * τ.val x := by
      intro q
      let e_q : ℂ := Complex.exp (-Complex.I * (q : ℂ))
      let u_q : WeakH1LinfR D.Ω := (v.smulC e_q).rePart
      let Fτ : WeakH1LinfR D.Ω := {
        val := fun x => F_max * τ.val x, grad := fun x i => F_max * τ.grad x i,
        memLp_val := τ.memLp_val.const_mul F_max,
        memLp_grad := fun i => (τ.memLp_grad i).const_mul F_max,
        hasGrad := τ.hasGrad.smul F_max,
        bound := F_max * τ.bound, bound_nonneg := mul_nonneg hF_nn τ.bound_nonneg,
        ae_le := by filter_upwards [τ.ae_le] with x hx; rw [abs_mul, abs_of_nonneg hF_nn]; exact mul_le_mul_of_nonneg_left hx hF_nn
      }
      let diff_q : WeakH1LinfR D.Ω := u_q.sub Fτ
      obtain ⟨ζ, hζ_val, hζ_grad, hζ_tr⟩ := posPartLinf_exists hSob diff_q
      have hζ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) ζ.toWeakH1R := by
        have h1 := tr.traceC_smul e_q v.toWeakH1C (v.smulC e_q).toWeakH1C (ae_of_all _ fun _ => rfl)
        have h2 := tr.traceC_re (v.smulC e_q).toWeakH1C u_q.toWeakH1R (ae_of_all _ fun _ => rfl)
        have h3 := tr.traceR_smul F_max τ.toWeakH1R Fτ.toWeakH1R (ae_of_all _ fun _ => rfl)
        have h4 : ∀ᵐ x ∂D.surf, tr.traceR diff_q.toWeakH1R x = tr.traceR u_q.toWeakH1R x - tr.traceR Fτ.toWeakH1R x := by
          have hadd := tr.traceR_add diff_q.toWeakH1R Fτ.toWeakH1R u_q.toWeakH1R
            (ae_of_all _ fun x => by change u_q.val x = (u_q.val x - Fτ.val x) + Fτ.val x; ring)
          filter_upwards [hadd] with x hx; linarith
        filter_upwards [ae_restrict_of_ae hζ_tr, ae_restrict_of_ae h4, ae_restrict_of_ae h2,
          ae_restrict_of_ae h1, ae_restrict_of_ae h3, hv_van, hτ.1] with x hxζ hx4 hx2 hx1 hx3 hxv hxτ
        rw [hxζ, hx4, hx2, hx1, hx3, hxv, hxτ]; simp
      -- Test `hv_weak` with `φ = e^{i q} ζ ∈ V₀` and take real parts!
      let φ : WeakH1LinfC D.Ω := ζ.toC.smulC (Complex.exp (Complex.I * (q : ℂ)))
      have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
        have h1 := tr.traceC_smul (Complex.exp (Complex.I * (q : ℂ))) ζ.toC.toWeakH1C φ.toWeakH1C (ae_of_all _ fun _ => rfl)
        have h2 := tr.trace_ofReal ζ.toWeakH1R ζ.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
        filter_upwards [ae_restrict_of_ae h1, ae_restrict_of_ae h2, hζ_van] with x hx1 hx2 hx3
        rw [hx1, hx2, hx3]; simp
      have hweq := congrArg Complex.re (hv_weak φ.toWeakH1C hφ_van)
      have hI_L := integrable_matInnerC C φ.memLp_grad v.memLp_grad
      have hI_R := integrable_rhs_GL D C φ.toWeakH1C ψ
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_L,
          ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_R] at hweq
      have hstar_eq : star (Complex.exp (Complex.I * (q : ℂ))) = e_q := by
        dsimp only [e_q]
        rw [Complex.star_def, ← Complex.exp_conj]
        congr 1; simp [Complex.conj_ofReal, Complex.conj_I]
      have hL_eq : ∫ x in D.Ω, (matInnerC (C.M x) (φ.grad x) (v.grad x)).re =
          ∫ x in D.Ω, matInnerR (C.M x) (ζ.grad x) (u_q.grad x) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        unfold matInnerC matInnerR
        simp only [Complex.re_sum]
        refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
        change (star (Complex.exp (Complex.I * (q : ℂ)) * (ζ.grad x i : ℂ)) * (C.M x i j : ℂ) * v.grad x j).re = _
        rw [star_mul', hstar_eq]
        have h1 : e_q * (ζ.grad x i : ℂ) * (C.M x i j : ℂ) * v.grad x j =
            ((ζ.grad x i * C.M x i j : ℝ) : ℂ) * (e_q * v.grad x j) := by push_cast; ring
        have hconj : star (ζ.grad x i : ℂ) = (ζ.grad x i : ℂ) := by simp
        rw [hconj, h1, Complex.re_ofReal_mul]; rfl
      have hR_le : ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re ≤
          F_max * ∫ x in D.Ω, ζ.val x := by
        have hI_ζ : Integrable (fun x => F_max * ζ.val x) (volume.restrict D.Ω) := by
          have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
          exact (ζ.memLp_val.integrable one_le_two).const_mul F_max
        rw [← integral_const_mul]
        have hI_R' : Integrable (fun x => (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re)
            (volume.restrict D.Ω) := by
          have h := hI_R.re; simpa only [RCLike.re_to_complex] using h
        refine integral_mono_ae hI_R' hI_ζ ?_
        filter_upwards [hF_ae] with x hFx
        have hζ_nn : 0 ≤ ζ.val x := by rw [hζ_val x]; exact le_max_right _ _
        have hnorm_eq : ‖e_q‖ = 1 := by
          dsimp only [e_q]
          have : -Complex.I * (q : ℂ) = ((-(q : ℝ) : ℝ) : ℂ) * Complex.I := by push_cast; ring
          rw [this, Complex.norm_exp_ofReal_mul_I]
        have h1 : (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re ≤
            ‖star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x‖ := Complex.re_le_norm _
        have h2 : ‖star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x‖ =
            ζ.val x * (|C.α x - C.β x * ‖ψ.val x‖ ^ 2| * ‖ψ.val x‖) := by
          change ‖star (Complex.exp (Complex.I * (q : ℂ)) * (ζ.val x : ℂ)) *
            ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x‖ = _
          rw [star_mul', hstar_eq, norm_mul, norm_mul, norm_mul, norm_star, hnorm_eq,
              Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hζ_nn]
          ring
        nlinarith
      -- Subtract `F_max * (torsion equation tested with ζ)` -> `∫ |∇ζ|_M² ≤ 0`!
      have hτ_eq := hτ.2.2 ζ.toWeakH1R hζ_van
      have hI_u := integrable_matInnerR C ζ.memLp_grad u_q.memLp_grad
      have hI_τ := integrable_matInnerR C ζ.memLp_grad τ.memLp_grad
      have hgrad_le0 : ∫ x in D.Ω, matNormSqR (C.M x) (ζ.grad x) ≤ 0 := by
        have hdiff : ∫ x in D.Ω, matNormSqR (C.M x) (ζ.grad x) =
            (∫ x in D.Ω, matInnerR (C.M x) (ζ.grad x) (u_q.grad x)) -
            F_max * (∫ x in D.Ω, matInnerR (C.M x) (ζ.grad x) (τ.grad x)) := by
          rw [← integral_const_mul, ← integral_sub hI_u (hI_τ.const_mul F_max)]
          refine integral_congr_ae ?_
          filter_upwards [ae_all_iff.mpr hζ_grad] with x hx
          by_cases hpos : 0 < diff_q.val x
          · have hgv : ζ.grad x = fun i => u_q.grad x i - F_max * τ.grad x i := funext fun i => by
              rw [hx i, if_pos hpos]; rfl
            rw [← matInnerR_smul_right]
            have hsubv : (fun i => u_q.grad x i - F_max * τ.grad x i) =
                fun i => u_q.grad x i + (-1 : ℝ) * (F_max * τ.grad x i) := by ext i; ring
            unfold matNormSqR
            conv_lhs => arg 3; rw [hgv, hsubv]
            rw [matInnerR_add_right, matInnerR_smul_right]; ring
          · have hg0 : ζ.grad x = 0 := funext fun i => by rw [hx i, if_neg hpos]; rfl
            rw [hg0]; unfold matNormSqR matInnerR; simp
        change ∫ x in D.Ω, (matInnerC (C.M x) (φ.grad x) (v.grad x)).re =
          ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re at hweq
        rw [hτ_eq] at hdiff
        linarith [hweq, hL_eq, hR_le, hdiff]
      -- By Poincaré (`0 < lambdaMix`), `∫ ζ² = 0`, hence `ζ = 0` a.e.!
      have hζC_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) ζ.toC.toWeakH1C := by
        filter_upwards [ae_restrict_of_ae (tr.trace_ofReal ζ.toWeakH1R ζ.toC.toWeakH1C (ae_of_all _ fun _ => rfl)), hζ_van]
          with x h1 h2; rw [h1, h2]; simp
      have hRR := lambdaMix_mul_le (C := C) ζ.toC.toWeakH1C hζC_van
      rw [hΓR, integral_zero_measure, add_zero] at hRR
      have hcov_ζ : ∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A ζ.toC.val ζ.toC.grad x) =
          ∫ x in D.Ω, matNormSqR (C.M x) (ζ.grad x) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hA0] with x hAx
        have h1 : covGrad C.A ζ.toC.val ζ.toC.grad x = fun i => (ζ.grad x i : ℂ) := by
          ext i; unfold covGrad; rw [hAx i]; simp [WeakH1LinfR.toC, WeakH1R.toC]
        rw [h1]; unfold matNormSqC matInnerC matNormSqR matInnerR
        simp [Complex.re_sum]
      rw [hcov_ζ] at hRR
      have hnorm_eq0 : ∫ x in D.Ω, ‖ζ.toC.val x‖ ^ 2 = 0 := by
        have hnn : 0 ≤ ∫ x in D.Ω, ‖ζ.toC.val x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
        nlinarith
      have hI_ζ2 : Integrable (fun x => ‖ζ.toC.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp ζ.toC.memLp_val
      have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hI_ζ2).mp hnorm_eq0
      filter_upwards [hae0] with x hx
      have hζ0 : ζ.val x = 0 := by
        have h1 : ‖(ζ.val x : ℂ)‖ ^ 2 = 0 := hx
        have h2 : ‖(ζ.val x : ℂ)‖ = 0 := sq_eq_zero_iff.mp h1
        simpa [Complex.norm_real] using h2
      rw [hζ_val x] at hζ0
      have hle : diff_q.val x ≤ 0 := by
        have := le_max_left (diff_q.val x) 0; linarith
      change (e_q * v.val x).re - F_max * τ.val x ≤ 0 at hle
      linarith
    filter_upwards [ae_all_iff.mpr hrat] with x hx
    exact norm_le_of_forall_rat_re_exp_mul_le hx
  -- Step 3: Energy bound `∫ |∇v|_M² ≤ F_max² * τ_max * Vol(Ω)`.
  have hv_energy : ∫ x in D.Ω, matNormSqC (C.M x) (v.grad x) ≤
      F_max ^ 2 * τ_max * (volume D.Ω).toReal := by
    have hweq := congrArg Complex.re (hv_weak v.toWeakH1C hv_van)
    have hI_L := integrable_matInnerC C v.memLp_grad v.memLp_grad
    have hI_R := integrable_rhs_GL D C v.toWeakH1C ψ
    rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_L,
        ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_R] at hweq
    have hI_R' : Integrable (fun x => (star (v.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re)
        (volume.restrict D.Ω) := by
      have h := hI_R.re; simpa only [RCLike.re_to_complex] using h
    have hconst_int : Integrable (fun _ : Ed d => F_max ^ 2 * τ_max) (volume.restrict D.Ω) := by
      have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
      exact integrable_const _
    have hpt : ∀ᵐ x ∂volume.restrict D.Ω,
        (star (v.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re ≤ F_max ^ 2 * τ_max := by
      filter_upwards [hv_le_τ, hτ.2.1, hF_ae] with x h1 h2 h3
      calc (star (v.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re
          ≤ ‖star (v.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x‖ := Complex.re_le_norm _
        _ = ‖v.val x‖ * (|C.α x - C.β x * ‖ψ.val x‖ ^ 2| * ‖ψ.val x‖) := by
            rw [norm_mul, norm_mul, norm_star, Complex.norm_real, Real.norm_eq_abs]; ring
        _ ≤ (F_max * τ_max) * F_max := by
            have hv_le : ‖v.val x‖ ≤ F_max * τ_max := le_trans h1 (mul_le_mul_of_nonneg_left h2.2 hF_nn)
            exact mul_le_mul hv_le h3 (mul_nonneg (abs_nonneg _) (norm_nonneg _)) (mul_nonneg hF_nn hτ_nn)
        _ = F_max ^ 2 * τ_max := by ring
    have hint := integral_mono_ae hI_R' hconst_int hpt
    rw [setIntegral_const, smul_eq_mul, Measure.real] at hint
    change ∫ x in D.Ω, matNormSqC (C.M x) (v.grad x) =
      ∫ x in D.Ω, (star (v.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re at hweq
    linarith
  -- Step 4: Expand `I = ∫ ∇ψh · Im(ψ* M ∇ψ)` into `I₀ + I_cross + I_vv`!
  have hI_split : transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R =
      (∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (ψ₀.val x) * ψ₀.grad x j).im)) +
      (∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j *
        (star (ψ₀.val x) * v.grad x j + star (v.val x) * ψ₀.grad x j).im)) +
      (∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)) := by
    have hI_piece : ∀ (u₁ u₂ : WeakH1LinfC D.Ω),
        Integrable (fun x => ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (u₁.val x) * u₂.grad x j).im))
          (volume.restrict D.Ω) := by
      intro u₁ u₂
      have hu : ∀ i, MemLp (fun x => Complex.I * (ψh.grad x i : ℂ) * u₁.val x) 2 (volume.restrict D.Ω) := by
        intro i
        have h1 : MemLp (fun x => u₁.val x * (Complex.I * (ψh.grad x i : ℂ))) 2 (volume.restrict D.Ω) :=
          memLp_mul_of_ae_bound_C u₁.bound_nonneg u₁.memLp_val.aestronglyMeasurable u₁.ae_le
            ((memLp_ofReal (ψh.memLp_grad i)).const_mul Complex.I)
        convert h1 using 1; ext x; ring
      have h := (integrable_matInnerC C hu u₂.memLp_grad).re
      simp only [RCLike.re_to_complex] at h
      refine h.congr (ae_of_all _ fun x => ?_)
      unfold matInnerC
      simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : -Complex.I * (ψh.grad x i : ℂ) * (starRingEnd ℂ) (u₁.val x) * (C.M x i j : ℂ) * u₂.grad x j =
          ((ψh.grad x i * C.M x i j : ℝ) : ℂ) * (-Complex.I * ((starRingEnd ℂ) (u₁.val x) * u₂.grad x j)) := by
        push_cast; ring
      rw [h1, Complex.re_ofReal_mul]; simp [Complex.mul_re, mul_assoc]
    have hI0 := hI_piece ψ₀ ψ₀
    have hI12 : Integrable (fun x => ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j *
        (star (ψ₀.val x) * v.grad x j + star (v.val x) * ψ₀.grad x j).im)) (volume.restrict D.Ω) := by
      refine ((hI_piece ψ₀ v).add (hI_piece v ψ₀)).congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]
      simp only [Complex.add_im, mul_add, Finset.sum_add_distrib]
    have hIvv := hI_piece v v
    unfold transportCurrent
    have ha1 := integral_add hI0 hI12
    have ha2 := integral_add (hI0.add hI12) hIvv
    dsimp only [Pi.add_apply] at ha1 ha2
    rw [← ha1, ← ha2]
    refine integral_congr_ae ?_
    filter_upwards [ae_all_iff.mpr hA0] with x hAx
    unfold vecDotR supercurrent
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_add, ← mul_add]
    congr 1
    simp_rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [← mul_add, ← mul_add]
    congr 1
    have hcov : covGrad C.A ψ.val ψ.grad x j = ψ.grad x j := by unfold covGrad; rw [hAx j]; simp
    rw [hcov]
    have hψ_eq : ψ.val x = ψ₀.val x + v.val x := by rw [hv_val x]; ring
    have hψg_eq : ψ.grad x j = ψ₀.grad x j + v.grad x j := by rw [hv_grad x j]; ring
    rw [hψ_eq, hψg_eq, star_add]
    have hexp : (star (ψ₀.val x) + star (v.val x)) * (ψ₀.grad x j + v.grad x j) =
        star (ψ₀.val x) * ψ₀.grad x j + (star (ψ₀.val x) * v.grad x j + star (v.val x) * ψ₀.grad x j) +
        star (v.val x) * v.grad x j := by ring
    rw [hexp, Complex.add_im, Complex.add_im]
  -- Bound Term 1 (`I₀`): `|I₀| ≤ ρ₀ ρ₁ G_M`!
  have hB1 : |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (ψ₀.val x) * ψ₀.grad x j).im)| ≤
      ρ₀ * ρ₁ * conductance D.Ω C.M ψh.toWeakH1R := by
    have him_eq : ∀ x, (star (ψ₀.val x) * (z₁ - z₀)).im = ρ₀ * ρ₁ * Real.sin (φ₁ - φ₀) := by
      intro x
      have hψ₀v : ψ₀.val x = ((1 - ψh.val x : ℝ) : ℂ) * z₀ + (ψh.val x : ℂ) * z₁ := by
        change z₀ * ((1 - ψh.val x : ℝ) : ℂ) + z₁ * (ψh.val x : ℂ) = _; ring
      have hsm : ∀ (r : ℝ) (z : ℂ), star ((r : ℂ) * z) = (starRingEnd ℂ) z * (r : ℂ) := fun r z => by
        simp [mul_comm]
      rw [hψ₀v, star_add, hsm, hsm]
      have hzz : (starRingEnd ℂ) z₀ * z₀ = ((‖z₀‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hzz1 : (starRingEnd ℂ) z₁ * z₁ = ((‖z₁‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hcalc : ((starRingEnd ℂ) z₀ * ((1 - ψh.val x : ℝ) : ℂ) + (starRingEnd ℂ) z₁ * (ψh.val x : ℂ)) * (z₁ - z₀) =
          ((1 - ψh.val x : ℝ) : ℂ) * ((starRingEnd ℂ) z₀ * z₁) -
          (ψh.val x : ℂ) * ((starRingEnd ℂ) z₁ * z₀) +
          (((ψh.val x * ‖z₁‖ ^ 2 - (1 - ψh.val x) * ‖z₀‖ ^ 2 : ℝ)) : ℂ) := by
        calc _ = ((1 - ψh.val x : ℝ) : ℂ) * ((starRingEnd ℂ) z₀ * z₁) -
              (ψh.val x : ℂ) * ((starRingEnd ℂ) z₁ * z₀) +
              (ψh.val x : ℂ) * ((starRingEnd ℂ) z₁ * z₁) -
              ((1 - ψh.val x : ℝ) : ℂ) * ((starRingEnd ℂ) z₀ * z₀) := by ring
          _ = _ := by rw [hzz, hzz1]; push_cast; ring
      rw [hcalc]
      have him_conj : ((starRingEnd ℂ) z₁ * z₀).im = -((starRingEnd ℂ) z₀ * z₁).im := by
        have h : star ((starRingEnd ℂ) z₀ * z₁) = (starRingEnd ℂ) z₁ * z₀ := by
          simp [Complex.star_def, mul_comm]
        rw [← h, Complex.star_def, Complex.conj_im]
      simp only [Complex.add_im, Complex.sub_im, Complex.ofReal_im, add_zero, Complex.im_ofReal_mul, him_conj]
      have hz01 : ((starRingEnd ℂ) z₀ * z₁).im = ρ₀ * ρ₁ * Real.sin (φ₁ - φ₀) := by
        dsimp only [z₀, z₁]
        rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
        have h1 : (starRingEnd ℂ) (Complex.I * (φ₀ : ℂ)) = -(Complex.I * (φ₀ : ℂ)) := by
          simp [Complex.conj_I, Complex.conj_ofReal]
        rw [h1]
        have h2 : (ρ₀ : ℂ) * Complex.exp (-(Complex.I * (φ₀ : ℂ))) * ((ρ₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ))) =
            ((ρ₀ * ρ₁ : ℝ) : ℂ) * Complex.exp (((φ₁ - φ₀ : ℝ) : ℂ) * Complex.I) := by
          calc _ = ((ρ₀ * ρ₁ : ℝ) : ℂ) * (Complex.exp (-(Complex.I * (φ₀ : ℂ))) * Complex.exp (Complex.I * (φ₁ : ℂ))) := by push_cast; ring
            _ = ((ρ₀ * ρ₁ : ℝ) : ℂ) * Complex.exp (-(Complex.I * (φ₀ : ℂ)) + Complex.I * (φ₁ : ℂ)) := by rw [← Complex.exp_add]
            _ = _ := by congr 2; push_cast; ring
        rw [h2, Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im]
      rw [hz01]; ring
    have hI0_eq : ∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (ψ₀.val x) * ψ₀.grad x j).im) =
        ρ₀ * ρ₁ * Real.sin (φ₁ - φ₀) * conductance D.Ω C.M ψh.toWeakH1R := by
      unfold conductance
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      unfold matNormSqR matInnerR
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have hreord : star (ψ₀.val x) * ((z₁ - z₀) * (ψh.grad x j : ℂ)) =
          (ψh.grad x j : ℂ) * (star (ψ₀.val x) * (z₁ - z₀)) := by ring
      rw [hψ₀_grad x j, hreord, Complex.im_ofReal_mul, him_eq x]
      ring
    rw [hI0_eq, abs_mul, abs_mul, abs_mul, abs_of_nonneg hρ₀_nn, abs_of_nonneg hρ₁_nn]
    have hG_nn : 0 ≤ conductance D.Ω C.M ψh.toWeakH1R := by
      unfold conductance; refine integral_nonneg_of_ae ?_
      filter_upwards [C.M_elliptic] with x hMx; exact matNormSqR_nonneg C.m_min_pos.le hMx _
    rw [abs_of_nonneg hG_nn]
    have hsin : |Real.sin (φ₁ - φ₀)| ≤ 1 := Real.abs_sin_le_one _
    have h1 : ρ₀ * ρ₁ * |Real.sin (φ₁ - φ₀)| ≤ ρ₀ * ρ₁ := mul_le_of_le_one_right (mul_nonneg hρ₀_nn hρ₁_nn) hsin
    exact mul_le_mul_of_nonneg_right h1 hG_nn
  -- Bound Term 2 (`I_cross`): `|I_cross| ≤ 4 M_∞ F_max τ_max G_M` via `0 = ∫ ∇ψh · M ∇(ψ₀* v)`.
  have hB2 : |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j *
        (star (ψ₀.val x) * v.grad x j + star (v.val x) * ψ₀.grad x j).im)| ≤
      4 * M_inf * F_max * τ_max * conductance D.Ω C.M ψh.toWeakH1R := by
    obtain ⟨w_prod, hw_val, hw_grad, hw_tr⟩ := hSob.mulCC ψ₀.conj v
    let im_prod : WeakH1LinfR D.Ω := (w_prod.smulC (-Complex.I)).rePart
    have him_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) im_prod.toWeakH1R := by
      have h1 := tr.traceC_smul (-Complex.I) w_prod.toWeakH1C (w_prod.smulC (-Complex.I)).toWeakH1C (ae_of_all _ fun _ => rfl)
      have h2 := tr.traceC_re (w_prod.smulC (-Complex.I)).toWeakH1C im_prod.toWeakH1R (ae_of_all _ fun _ => rfl)
      filter_upwards [ae_restrict_of_ae h2, ae_restrict_of_ae h1, ae_restrict_of_ae hw_tr, hv_van] with x hx2 hx1 hxw hxv
      rw [hx2, hx1, hxw, hxv]; simp
    have hharm0 := hψh.2.2 im_prod.toWeakH1R him_van
    -- Pointwise identity: `∇(Im(ψ₀* v)) = Im((∇ψ₀)* v + ψ₀* ∇v) = Im(ψ₀* ∇v - v* ∇ψ₀)` (since `Im(conj w) = -Im w`),
    -- so `Im(ψ₀* ∇v + v* ∇ψ₀) = ∇(Im(ψ₀* v)) + 2 Im(v* ∇ψ₀)`!
    have hI_2v : Integrable (fun x => 2 * (star (v.val x) * (z₁ - z₀)).im * matNormSqR (C.M x) (ψh.grad x))
        (volume.restrict D.Ω) := by
      have hG := integrable_matNormSqR C ψh.memLp_grad
      refine (hG.const_mul (2 * v.bound * ‖z₁ - z₀‖)).mono ?_ ?_
      · have h1 : AEStronglyMeasurable (fun x => (star (v.val x) * (z₁ - z₀)).im) (volume.restrict D.Ω) :=
          Complex.continuous_im.comp_aestronglyMeasurable
            ((Complex.conjCLE.continuous.comp_aestronglyMeasurable v.memLp_val.aestronglyMeasurable).mul aestronglyMeasurable_const)
        exact ((aestronglyMeasurable_const.mul h1).mul hG.aestronglyMeasurable)
      · filter_upwards [C.M_elliptic, v.ae_le] with x hMx hvx
        have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
        have him_le : |(star (v.val x) * (z₁ - z₀)).im| ≤ v.bound * ‖z₁ - z₀‖ := by
          calc |(star (v.val x) * (z₁ - z₀)).im| ≤ ‖star (v.val x) * (z₁ - z₀)‖ := Complex.abs_im_le_norm _
            _ = ‖v.val x‖ * ‖z₁ - z₀‖ := by rw [norm_mul, norm_star]
            _ ≤ v.bound * ‖z₁ - z₀‖ := mul_le_mul_of_nonneg_right hvx (norm_nonneg _)
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnn,
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (by norm_num : (0 : ℝ) ≤ 2) v.bound_nonneg) (norm_nonneg _)) hnn)]
        nlinarith
    have hI_im := integrable_matInnerR C im_prod.memLp_grad ψh.memLp_grad
    have hcross_eq : ∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j *
          (star (ψ₀.val x) * v.grad x j + star (v.val x) * ψ₀.grad x j).im) =
        ∫ x in D.Ω, 2 * (star (v.val x) * (z₁ - z₀)).im * matNormSqR (C.M x) (ψh.grad x) := by
      have hsum : ∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j *
            (star (ψ₀.val x) * v.grad x j + star (v.val x) * ψ₀.grad x j).im) =
          (∫ x in D.Ω, matInnerR (C.M x) (im_prod.grad x) (ψh.grad x)) +
          (∫ x in D.Ω, 2 * (star (v.val x) * (z₁ - z₀)).im * matNormSqR (C.M x) (ψh.grad x)) := by
        rw [← integral_add hI_im hI_2v]
        refine integral_congr_ae ?_
        filter_upwards [C.M_elliptic, ae_all_iff.mpr hw_grad] with x hMx hwg
        rw [matInnerR_symm hMx.1 (im_prod.grad x) (ψh.grad x)]
        unfold matNormSqR matInnerR
        rw [Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have him_g : im_prod.grad x j = (star (ψ₀.grad x j) * v.val x + star (ψ₀.val x) * v.grad x j).im := by
          change (-Complex.I * w_prod.grad x j).re = _
          rw [hwg j]
          change (-Complex.I * (star (ψ₀.grad x j) * v.val x + star (ψ₀.val x) * v.grad x j)).re = _
          simp [Complex.mul_re]
        have hconj_im : (star (ψ₀.grad x j) * v.val x).im = -(star (v.val x) * ψ₀.grad x j).im := by
          have : star (star (v.val x) * ψ₀.grad x j) = star (ψ₀.grad x j) * v.val x := by
            simp [Complex.star_def, mul_comm]
          rw [← this, Complex.star_def, Complex.conj_im]
        have hψ₀g : (star (v.val x) * ψ₀.grad x j).im = (star (v.val x) * (z₁ - z₀)).im * ψh.grad x j := by
          rw [hψ₀_grad x j, ← mul_assoc, mul_comm (star (v.val x) * (z₁ - z₀)), Complex.im_ofReal_mul]; ring
        rw [him_g, Complex.add_im, Complex.add_im, hconj_im, hψ₀g]
        ring
      rw [hsum, hharm0, zero_add]
    rw [hcross_eq]
    have hz_norm : ‖z₁ - z₀‖ ≤ 2 * M_inf := by
      have hz0 : ‖z₀‖ = ρ₀ := by
        dsimp only [z₀]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ₀_nn,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      have hz1 : ‖z₁‖ = ρ₁ := by
        dsimp only [z₁]; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ₁_nn,
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
      calc ‖z₁ - z₀‖ ≤ ‖z₁‖ + ‖z₀‖ := norm_sub_le _ _
        _ = ρ₁ + ρ₀ := by rw [hz0, hz1]
        _ ≤ 2 * M_inf := by linarith
    unfold conductance
    rw [← integral_const_mul]
    calc |∫ x in D.Ω, 2 * (star (v.val x) * (z₁ - z₀)).im * matNormSqR (C.M x) (ψh.grad x)|
        ≤ ∫ x in D.Ω, |2 * (star (v.val x) * (z₁ - z₀)).im * matNormSqR (C.M x) (ψh.grad x)| :=
          abs_integral_le_integral_abs
      _ ≤ ∫ x in D.Ω, 4 * M_inf * F_max * τ_max * matNormSqR (C.M x) (ψh.grad x) := by
          refine integral_mono_ae hI_2v.norm ((integrable_matNormSqR C ψh.memLp_grad).const_mul _) ?_
          filter_upwards [C.M_elliptic, hv_le_τ, hτ.2.1] with x hMx h1 h2
          have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
          have hv_le : ‖v.val x‖ ≤ F_max * τ_max := le_trans h1 (mul_le_mul_of_nonneg_left h2.2 hF_nn)
          have him_le : |(star (v.val x) * (z₁ - z₀)).im| ≤ 2 * M_inf * F_max * τ_max := by
            calc |(star (v.val x) * (z₁ - z₀)).im| ≤ ‖star (v.val x) * (z₁ - z₀)‖ := Complex.abs_im_le_norm _
              _ = ‖v.val x‖ * ‖z₁ - z₀‖ := by rw [norm_mul, norm_star]
              _ ≤ (F_max * τ_max) * (2 * M_inf) := mul_le_mul hv_le hz_norm (norm_nonneg _) (mul_nonneg hF_nn hτ_nn)
              _ = 2 * M_inf * F_max * τ_max := by ring
          rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 2), abs_of_nonneg hnn]
          nlinarith
  -- Bound Term 3 (`I_vv`): `|I_vv| ≤ F_max² τ_max^{3/2} √(Vol(Ω) G_M)` via Cauchy–Schwarz!
  have hB3 : |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)| ≤
      F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) * Real.sqrt ((volume D.Ω).toReal * conductance D.Ω C.M ψh.toWeakH1R) := by
    set G := conductance D.Ω C.M ψh.toWeakH1R
    set E := ∫ x in D.Ω, matNormSqC (C.M x) (v.grad x)
    have hG_nn : 0 ≤ G := by
      unfold G conductance; refine integral_nonneg_of_ae ?_
      filter_upwards [C.M_elliptic] with x hMx; exact matNormSqR_nonneg C.m_min_pos.le hMx _
    have hE_nn : 0 ≤ E := by
      refine integral_nonneg_of_ae ?_
      filter_upwards [C.M_elliptic] with x hMx; exact matNormSqC_nonneg C.m_min_pos.le hMx _
    have hI_vv : Integrable (fun x => ∑ i : Fin d, ψh.grad x i *
        (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)) (volume.restrict D.Ω) := by
      have hu : ∀ i, MemLp (fun x => Complex.I * (ψh.grad x i : ℂ) * v.val x) 2 (volume.restrict D.Ω) := by
        intro i
        have h1 : MemLp (fun x => v.val x * (Complex.I * (ψh.grad x i : ℂ))) 2 (volume.restrict D.Ω) :=
          memLp_mul_of_ae_bound_C v.bound_nonneg v.memLp_val.aestronglyMeasurable v.ae_le
            ((memLp_ofReal (ψh.memLp_grad i)).const_mul Complex.I)
        convert h1 using 1; ext x; ring
      have h := (integrable_matInnerC C hu v.memLp_grad).re
      simp only [RCLike.re_to_complex] at h
      refine h.congr (ae_of_all _ fun x => ?_)
      unfold matInnerC
      simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun j _ => ?_
      have h1 : -Complex.I * (ψh.grad x i : ℂ) * (starRingEnd ℂ) (v.val x) * (C.M x i j : ℂ) * v.grad x j =
          ((ψh.grad x i * C.M x i j : ℝ) : ℂ) * (-Complex.I * ((starRingEnd ℂ) (v.val x) * v.grad x j)) := by
        push_cast; ring
      rw [h1, Complex.re_ofReal_mul]; simp [Complex.mul_re, mul_assoc]
    -- Show `|I_vv| ≤ (F_max * τ_max) * √(G * E)` using AM-GM with parameter `t > 0`!
    have hcs_GE : |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)| ≤
        (F_max * τ_max) * Real.sqrt (G * E) := by
      have hYoung : ∀ t : ℝ, 0 < t →
          |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)| ≤
          (F_max * τ_max) * ((t / 2) * G + (1 / (2 * t)) * E) := by
        intro t ht
        have hIG := integrable_matNormSqR C ψh.memLp_grad
        have hIE := integrable_matNormSqC C v.memLp_grad
        calc |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)|
            ≤ ∫ x in D.Ω, |∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)| :=
              abs_integral_le_integral_abs
          _ ≤ ∫ x in D.Ω, (F_max * τ_max) * ((t / 2) * matNormSqR (C.M x) (ψh.grad x) +
                (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x)) := by
              refine integral_mono_ae hI_vv.norm (((hIG.const_mul _).add (hIE.const_mul _)).const_mul _) ?_
              filter_upwards [C.M_elliptic, hv_le_τ, hτ.2.1] with x hMx h1 h2
              have hcs := vecDot_supercurrent_sq_le C.m_min_pos.le hMx (ψh.grad x) (v.val x) (v.grad x)
              have hv_le : ‖v.val x‖ ≤ F_max * τ_max := le_trans h1 (mul_le_mul_of_nonneg_left h2.2 hF_nn)
              have ha_nn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
              have hb_nn := matNormSqC_nonneg C.m_min_pos.le hMx (v.grad x)
              have hamgm : matNormSqR (C.M x) (ψh.grad x) * matNormSqC (C.M x) (v.grad x) ≤
                  ((t / 2) * matNormSqR (C.M x) (ψh.grad x) + (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x)) ^ 2 := by
                have hsq : 0 ≤ ((t / 2) * matNormSqR (C.M x) (ψh.grad x) - (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x)) ^ 2 :=
                  sq_nonneg _
                have h4 : 4 * ((t / 2) * matNormSqR (C.M x) (ψh.grad x)) * ((1 / (2 * t)) * matNormSqC (C.M x) (v.grad x)) =
                    matNormSqR (C.M x) (ψh.grad x) * matNormSqC (C.M x) (v.grad x) := by field_simp [ht.ne']; ring
                nlinarith
              have hv2 : ‖v.val x‖ ^ 2 ≤ (F_max * τ_max) ^ 2 := by nlinarith [norm_nonneg (v.val x), mul_nonneg hF_nn hτ_nn]
              have hsq : (∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)) ^ 2 ≤
                  ((F_max * τ_max) * ((t / 2) * matNormSqR (C.M x) (ψh.grad x) + (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x))) ^ 2 := by
                have hmul1 : ‖v.val x‖ ^ 2 * matNormSqR (C.M x) (ψh.grad x) * matNormSqC (C.M x) (v.grad x) ≤
                    (F_max * τ_max) ^ 2 * (matNormSqR (C.M x) (ψh.grad x) * matNormSqC (C.M x) (v.grad x)) := by
                  rw [mul_assoc]; exact mul_le_mul_of_nonneg_right hv2 (mul_nonneg ha_nn hb_nn)
                have hmul2 : (F_max * τ_max) ^ 2 * (matNormSqR (C.M x) (ψh.grad x) * matNormSqC (C.M x) (v.grad x)) ≤
                    (F_max * τ_max) ^ 2 * ((t / 2) * matNormSqR (C.M x) (ψh.grad x) + (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x)) ^ 2 :=
                  mul_le_mul_of_nonneg_left hamgm (sq_nonneg _)
                have hmul3 : (F_max * τ_max) ^ 2 * ((t / 2) * matNormSqR (C.M x) (ψh.grad x) + (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x)) ^ 2 =
                    ((F_max * τ_max) * ((t / 2) * matNormSqR (C.M x) (ψh.grad x) + (1 / (2 * t)) * matNormSqC (C.M x) (v.grad x))) ^ 2 := by ring
                linarith [hcs, hmul1, hmul2, hmul3]
              exact abs_le_of_sq_le_sq hsq (mul_nonneg (mul_nonneg hF_nn hτ_nn) (add_nonneg (mul_nonneg (by positivity) ha_nn) (mul_nonneg (by positivity) hb_nn)))
          _ = (F_max * τ_max) * ((t / 2) * G + (1 / (2 * t)) * E) := by
              rw [integral_const_mul, integral_add (hIG.const_mul _) (hIE.const_mul _),
                  integral_const_mul, integral_const_mul]
              rfl
      by_cases hG0 : G = 0
      · by_cases hFτ : F_max * τ_max = 0
        · have := hYoung 1 zero_lt_one; rw [hFτ, zero_mul] at this; rw [hFτ, zero_mul]; exact this
        · have hFτp : 0 < F_max * τ_max := lt_of_le_of_ne (mul_nonneg hF_nn hτ_nn) (Ne.symm hFτ)
          rw [hG0, zero_mul, Real.sqrt_zero, mul_zero]
          by_contra hgt; push Not at hgt
          set X := |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)|
          let t := (F_max * τ_max) * (E + 1) / X
          have ht : 0 < t := by positivity
          have h := hYoung t ht
          rw [hG0, mul_zero, zero_add] at h
          have hF_ne : F_max ≠ 0 := by intro h; simp [h] at hFτ
          have hτ_ne : τ_max ≠ 0 := by intro h; simp [h] at hFτ
          have hsimp : (F_max * τ_max) * (1 / (2 * t) * E) = (E / (2 * (E + 1))) * X := by
            dsimp only [t]; field_simp [hF_ne, hτ_ne, hgt.ne', (by linarith : E + 1 ≠ 0)]
          have hlt : (E / (2 * (E + 1))) * X < X := by
            have hfrac : E / (2 * (E + 1)) < 1 := by rw [div_lt_one (by linarith)]; linarith
            nlinarith
          linarith
      · have hGp : 0 < G := lt_of_le_of_ne hG_nn (Ne.symm hG0)
        by_cases hE0 : E = 0
        · by_cases hFτ : F_max * τ_max = 0
          · have := hYoung 1 zero_lt_one; rw [hFτ, zero_mul] at this; rw [hFτ, zero_mul]; exact this
          · have hFτp : 0 < F_max * τ_max := lt_of_le_of_ne (mul_nonneg hF_nn hτ_nn) (Ne.symm hFτ)
            rw [hE0, mul_zero, Real.sqrt_zero, mul_zero]
            by_contra hgt; push Not at hgt
            set X := |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)|
            let t := X / ((F_max * τ_max) * G)
            have ht : 0 < t := by positivity
            have h := hYoung t ht
            rw [hE0, mul_zero, add_zero] at h
            have hF_ne : F_max ≠ 0 := by intro h; simp [h] at hFτ
            have hτ_ne : τ_max ≠ 0 := by intro h; simp [h] at hFτ
            have hsimp : (F_max * τ_max) * (t / 2 * G) = X / 2 := by
              dsimp only [t]; field_simp [hF_ne, hτ_ne, hGp.ne']
            linarith
        · have hEp : 0 < E := lt_of_le_of_ne hE_nn (Ne.symm hE0)
          let t := Real.sqrt (E / G)
          have ht : 0 < t := Real.sqrt_pos.mpr (div_pos hEp hGp)
          have h := hYoung t ht
          have hsimp : (t / 2) * G + (1 / (2 * t)) * E = Real.sqrt (G * E) := by
            dsimp only [t]
            rw [Real.sqrt_div hE_nn G, Real.sqrt_mul hG_nn E]
            have hsG : 0 < Real.sqrt G := Real.sqrt_pos.mpr hGp
            have hsE : 0 < Real.sqrt E := Real.sqrt_pos.mpr hEp
            have hsqG : Real.sqrt G ^ 2 = G := Real.sq_sqrt hG_nn
            have hsqE : Real.sqrt E ^ 2 = E := Real.sq_sqrt hE_nn
            field_simp [hsG.ne', hsE.ne']
            nlinarith [hsqG, hsqE]
          rw [hsimp] at h; exact h
    -- Substitute `E ≤ F_max² * τ_max * Vol(Ω)` into `hcs_GE`!
    have hGE_le : G * E ≤ G * (F_max ^ 2 * τ_max * (volume D.Ω).toReal) :=
      mul_le_mul_of_nonneg_left hv_energy hG_nn
    have hsqrt_le : Real.sqrt (G * E) ≤ F_max * Real.sqrt τ_max * Real.sqrt ((volume D.Ω).toReal * G) := by
      calc Real.sqrt (G * E)
          ≤ Real.sqrt (G * (F_max ^ 2 * τ_max * (volume D.Ω).toReal)) := Real.sqrt_le_sqrt hGE_le
        _ = Real.sqrt ((F_max ^ 2 * τ_max) * ((volume D.Ω).toReal * G)) := by congr 1; ring
        _ = Real.sqrt (F_max ^ 2 * τ_max) * Real.sqrt ((volume D.Ω).toReal * G) :=
            Real.sqrt_mul (by positivity) _
        _ = (Real.sqrt (F_max ^ 2) * Real.sqrt τ_max) * Real.sqrt ((volume D.Ω).toReal * G) := by
            rw [Real.sqrt_mul (sq_nonneg _)]
        _ = F_max * Real.sqrt τ_max * Real.sqrt ((volume D.Ω).toReal * G) := by
            rw [Real.sqrt_sq hF_nn]
    have hpow32 : τ_max * Real.sqrt τ_max = τ_max ^ ((3 : ℝ) / 2) := by
      rcases eq_or_lt_of_le hτ_nn with rfl | hτp
      · simp [Real.zero_rpow (by norm_num : ((3 : ℝ) / 2) ≠ 0)]
      · rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hτp, Real.rpow_one, ← Real.sqrt_eq_rpow]
    calc |∫ x in D.Ω, ∑ i : Fin d, ψh.grad x i * (∑ j : Fin d, C.M x i j * (star (v.val x) * v.grad x j).im)|
        ≤ (F_max * τ_max) * Real.sqrt (G * E) := hcs_GE
      _ ≤ (F_max * τ_max) * (F_max * Real.sqrt τ_max * Real.sqrt ((volume D.Ω).toReal * G)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (mul_nonneg hF_nn hτ_nn)
      _ = F_max ^ 2 * (τ_max * Real.sqrt τ_max) * Real.sqrt ((volume D.Ω).toReal * G) := by ring
      _ = F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) * Real.sqrt ((volume D.Ω).toReal * G) := by rw [hpow32]
  -- Combine Terms 1, 2, 3 via triangle inequality!
  rw [hI_split]
  exact le_trans (abs_add_le _ _) (le_trans (add_le_add (abs_add_le _ _) le_rfl) (by linarith [hB1, hB2, hB3]))

/-- **Theorem 1(c) uniform-bridge specialization**: On a uniform bridge of cross-section `A` and
length `L` (`M_∞ = ρ₀ = ρ₁ = 1`, `F_max = 2/(3√3)`, `‖τ‖_∞ = L²/8`, `G = A/L`, `|Ω| = A L`),
the RHS of (T1c) equals `G * (1 + L² / (3 √3) + L⁴ / (108 √2))`, converging to `1.000000 * G` as `L → 0`. -/
theorem thm_master_c_uniform_bridge {A L : ℝ} (hA : 0 < A) (hL : 0 < L) :
    let F_max := (2 : ℝ) / (3 * Real.sqrt 3)
    let τ_max := L ^ 2 / 8
    let G := A / L
    let Vol := A * L
    (1 : ℝ) * 1 * G + 4 * 1 * F_max * τ_max * G +
      F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) * Real.sqrt (Vol * G) =
    G * (1 + L ^ 2 / (3 * Real.sqrt 3) + L ^ 4 / (108 * Real.sqrt 2)) := by
  dsimp only
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have hsq2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have h3p : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have h2p : 0 < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have hVolG : Real.sqrt (A * L * (A / L)) = A := by
    have h1 : A * L * (A / L) = A ^ 2 := by field_simp [hL.ne']
    rw [h1, Real.sqrt_sq hA.le]
  have hτ32 : (L ^ 2 / 8) ^ ((3 : ℝ) / 2) = L ^ 3 / (16 * Real.sqrt 2) := by
    have hpos : 0 < L ^ 2 / 8 := by positivity
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add hpos, Real.rpow_one,
      ← Real.sqrt_eq_rpow, Real.sqrt_div (sq_nonneg L), Real.sqrt_sq hL.le]
    have h8 : Real.sqrt 8 = 2 * Real.sqrt 2 := by
      have : (8 : ℝ) = 2 ^ 2 * 2 := by norm_num
      rw [this, Real.sqrt_mul (by norm_num), Real.sqrt_sq (by norm_num)]
    rw [h8]; ring
  rw [hVolG, hτ32]
  field_simp [hL.ne', h3p.ne', h2p.ne']
  ring_nf
  rw [hsq3]
  ring

/-- **End-to-End Lemma 2 + Theorem 1(c) (`thm_master_c_full`, eq. (T1c))**:
Exact Short-Bridge Aslamazov–Larkin Law with `lem_maxp` inlined: derives the bulk modulus bound
`‖ψ‖ ≤ M_inf` and forcing bound `|α - β |ψ|²| |ψ| ≤ F_max` directly from `hBulk : α / β ≤ M_inf²`
and the pure coefficient bound `hF_coeff`, with ZERO assumed `hF_ae` and ZERO `ClassicalSobolevCalculus`. -/
theorem thm_master_c_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    (hA0 : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, C.A x i = 0)
    (hΓR : D.surf.restrict D.Γ_R = 0)
    {ρ₀ ρ₁ φ₀ φ₁ M_inf F_max τ_max : ℝ}
    (hρ₀_nn : 0 ≤ ρ₀) (hρ₁_nn : 0 ≤ ρ₁) (hρ₀_le : ρ₀ ≤ M_inf) (hρ₁_le : ρ₁ ≤ M_inf)
    (hM_nn : 0 ≤ M_inf) (hF_nn : 0 ≤ F_max) (hτ_nn : 0 ≤ τ_max)
    (hψ_bdry0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceC ψ.toWeakH1C x = (ρ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
    (hψ_bdry1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceC ψ.toWeakH1C x = (ρ₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf ^ 2)
    (hF_coeff : ∀ᵐ x ∂volume.restrict D.Ω, ∀ r : ℝ, 0 ≤ r → r ≤ M_inf → |C.α x - C.β x * r ^ 2| * r ≤ F_max)
    {τ : WeakH1LinfR D.Ω} (hτ : IsWeakTorsion D C.M tr τ τ_max)
    (hPoincare : 0 < lambdaMix D C.M C.A tr) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf ^ 2) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ρ₀ * ρ₁ * conductance D.Ω C.M ψh.toWeakH1R +
      4 * M_inf * F_max * τ_max * conductance D.Ω C.M ψh.toWeakH1R +
      F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) *
        Real.sqrt ((volume D.Ω).toReal * conductance D.Ω C.M ψh.toWeakH1R) := by
  have hBdry0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf ^ 2 := by
    filter_upwards [hψ_bdry0] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ₀_nn,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  have hBdry1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf ^ 2 := by
    filter_upwards [hψ_bdry1] with x hx
    rw [hx, norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg hρ₁_nn,
        mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
    nlinarith
  have hψ_le := lem_maxp hψ (sq_nonneg M_inf) hBulk (ae_restrict_union hBdry0 hBdry1)
  have hF_ae : ∀ᵐ x ∂volume.restrict D.Ω, |C.α x - C.β x * ‖ψ.val x‖ ^ 2| * ‖ψ.val x‖ ≤ F_max := by
    filter_upwards [hψ_le, hF_coeff] with x hψ2 hFc
    have hψ_norm : ‖ψ.val x‖ ≤ M_inf := by nlinarith [norm_nonneg (ψ.val x)]
    exact hFc ‖ψ.val x‖ (norm_nonneg _) hψ_norm
  exact ⟨hψ_le, thm_master_c hψ hψh hA0 hΓR hρ₀_nn hρ₁_nn hρ₀_le hρ₁_le hM_nn hF_nn hτ_nn hψ_bdry0 hψ_bdry1 hF_ae hτ hPoincare⟩

end SuperconductorCurrentLaw
