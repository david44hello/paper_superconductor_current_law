-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Defs
public import SuperconductorCurrentLaw.WeakGrad
public import SuperconductorCurrentLaw.SobolevHelpers
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Sobolev.W1p.ChainRule
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Sobolev.W1p.LevelSet
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Proved Bulk Sobolev Calculus via `TauCeti.W1p`

Connects our distributional weak-gradient structures `WeakH1R` / `WeakH1C` directly to
`TauCeti.W1p` (Apache-2.0) and **proves** all four bulk Sobolev calculus rules with zero
additional axioms:
1. `WeakH1R.grad_zero_on_zero`: `∇u = 0` a.e. on `{u = 0}` (`TauCeti.W1p.gradient_ae_eq_zero_on_level_set`).
2. `WeakH1R.posPart`: Stampacchia positive-part truncation `(u)_+ = max(u, 0)` with
   `∇(u)_+ = 1_{u > 0} ∇u` (`TauCeti.W1p.hasWeakFDerivOn_posPart`).
3. `WeakH1LinfR.compC1`: `C¹` composition chain rule `∇(f ∘ u) = f'(u) ∇u` on `H¹ ∩ L^∞`
   (`TauCeti.W1p.hasWeakFDerivOn_comp_of_ae_abs_le` via global `C¹` linear extension).
4. `WeakH1LinfC.mul`: Complex `H¹ ∩ L^∞` product rule `∇(u v) = (∇u) v + u (∇v)`
   (derived from `compC1` with `t ↦ t²` via polarization `a b = ((a + b)² - (a - b)²) / 4`).

Packages these proved rules together with the boundary trace compatibility fields of `TraceOp`
into `provedSobolevCalculus D tr`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

/-- Internal bundle of proved bulk Sobolev rules + `TraceOp` boundary compatibility
(constructed unconditionally by `provedSobolevCalculus D tr`; never assumed by any theorem). -/
structure ClassicalSobolevCalculus {d : ℕ} (D : GLDomain d) (tr : TraceOp D) where
  mulCC : ∀ (u v : WeakH1LinfC D.Ω),
    ∃ w : WeakH1LinfC D.Ω,
      (∀ x, w.val x = u.val x * v.val x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, w.grad x i = u.grad x i * v.val x + u.val x * v.grad x i) ∧
      (∀ᵐ x ∂D.surf, tr.traceC w.toWeakH1C x = tr.traceC u.toWeakH1C x * tr.traceC v.toWeakH1C x)
  compC1 : ∀ (u : WeakH1LinfR D.Ω) (f f' : ℝ → ℝ),
    (∀ t ∈ Icc (-u.bound) u.bound, HasDerivAt f (f' t) t) →
    ContinuousOn f' (Icc (-u.bound) u.bound) →
    ∃ w : WeakH1LinfR D.Ω,
      (∀ x, w.val x = f (u.val x)) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, w.grad x i = f' (u.val x) * u.grad x i) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w.toWeakH1R x = f (tr.traceR u.toWeakH1R x))
  posPart : ∀ (u : WeakH1R D.Ω),
    ∃ w : WeakH1R D.Ω,
      (∀ x, w.val x = max (u.val x) 0) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, w.grad x i = if 0 < u.val x then u.grad x i else 0) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w x = max (tr.traceR u x) 0)
  grad_zero_on_zero : ∀ (u : WeakH1R D.Ω) (i : Fin d),
    ∀ᵐ x ∂volume.restrict D.Ω, u.val x = 0 → u.grad x i = 0

/-! ## 1. Equivalence Between `WeakH1R` and `TauCeti.W1p` -/

private theorem memLp_finset_sum_aux {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, MemLp (f i) 2 μ) :
    MemLp (fun x => ∑ i ∈ s, f i x) 2 μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem integral_finset_sum_aux {α ι : Type*} [MeasurableSpace α]
    {μ : Measure α} (s : Finset ι) {f : ι → α → ℝ}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    (∫ x, ∑ i ∈ s, f i x ∂μ) = ∑ i ∈ s, ∫ x, f i x ∂μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    rw [integral_add (hf a (Finset.mem_insert_self a s)) (integrable_sum s fun i hi => hf i (Finset.mem_insert_of_mem hi)),
        ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

private theorem locallyIntegrableOn_of_memLp_restrict {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω)
    {f : Ed d → ℝ} (hf : MemLp f 2 (volume.restrict Ω)) :
    LocallyIntegrableOn f Ω volume := by
  rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
  intro K hKΩ hK
  have hfin : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
  have hle : volume.restrict K ≤ volume.restrict Ω := Measure.restrict_mono hKΩ le_rfl
  exact (hf.mono_measure hle).integrable one_le_two

private theorem memLp_toLp_vec {d : ℕ} {Ω : Set (Ed d)} {g : Ed d → Fin d → ℝ}
    (hg : ∀ i : Fin d, MemLp (fun x => g x i) 2 (volume.restrict Ω)) :
    MemLp (fun x => WithLp.toLp 2 (g x) : Ed d → Ed d) 2 (volume.restrict Ω) := by
  have heq : (fun x => WithLp.toLp 2 (g x) : Ed d → Ed d) =
      fun x => ∑ i : Fin d, g x i • EuclideanSpace.single i (1 : ℝ) := by
    ext x i
    simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  rw [heq]
  exact memLp_finset_sum_aux Finset.univ fun i _ =>
    ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single i (1 : ℝ))).comp_memLp' (hg i)

private theorem hasWeakFDerivOn_of_weakH1R {d : ℕ} {Ω : TopologicalSpace.Opens (Ed d)}
    (u : WeakH1R (Ω : Set (Ed d))) :
    TauCeti.HasWeakFDerivOn volume Ω u.val (fun x => innerSL ℝ (WithLp.toLp 2 (u.grad x))) := by
  rw [TauCeti.hasWeakFDerivOn_iff]
  intro v
  rw [TauCeti.hasWeakLineDerivOn_iff_testFunction]
  have hloc_u : LocallyIntegrableOn u.val (Ω : Set (Ed d)) volume :=
    locallyIntegrableOn_of_memLp_restrict Ω.isOpen u.memLp_val
  have hg_inner : MemLp (fun x => innerSL ℝ (WithLp.toLp 2 (u.grad x)) v) 2 (volume.restrict Ω) := by
    have heq : (fun x => innerSL ℝ (WithLp.toLp 2 (u.grad x)) v) =
        fun x => ∑ i : Fin d, v i * u.grad x i := by
      ext x
      simp only [innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct, star_trivial,
        dotProduct, WithLp.ofLp_toLp]
    rw [heq]
    exact memLp_finset_sum_aux Finset.univ fun i _ => (u.memLp_grad i).const_mul (v i)
  have hloc_g : LocallyIntegrableOn (fun x => innerSL ℝ (WithLp.toLp 2 (u.grad x)) v)
      (Ω : Set (Ed d)) volume :=
    locallyIntegrableOn_of_memLp_restrict Ω.isOpen hg_inner
  refine ⟨inferInstance, hloc_u, hloc_g, fun φ => ?_⟩
  have hφ_cd : ContDiff ℝ (⊤ : ℕ∞) (φ : Ed d → ℝ) := φ.contDiff
  have hφ_cs : HasCompactSupport (φ : Ed d → ℝ) := φ.hasCompactSupport
  have hφ_sub : tsupport (φ : Ed d → ℝ) ⊆ (Ω : Set (Ed d)) := φ.tsupport_subset
  have hv_sum : v = ∑ i : Fin d, v i • EuclideanSpace.single i (1 : ℝ) := by
    ext j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
  have hline : ∀ x : Ed d, lineDeriv ℝ (φ : Ed d → ℝ) x v =
      ∑ i : Fin d, v i * fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1) := by
    intro x
    have hdiff : DifferentiableAt ℝ (φ : Ed d → ℝ) x := hφ_cd.differentiable (by simp) x
    rw [hdiff.lineDeriv_eq_fderiv]
    conv_lhs => rw [hv_sum]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => by rw [map_smul, smul_eq_mul]
  have hsupp_ld : Function.support (fun x => lineDeriv ℝ (φ : Ed d → ℝ) x v • u.val x) ⊆ (Ω : Set (Ed d)) := by
    intro x hx
    by_contra hxΩ
    have hx_not : x ∉ tsupport (φ : Ed d → ℝ) := fun h => hxΩ (hφ_sub h)
    have h0 : (φ : Ed d → ℝ) =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp hx_not
    have hfd0 : fderiv ℝ (φ : Ed d → ℝ) x = 0 := by rw [h0.fderiv_eq]; simp
    have hld0 : lineDeriv ℝ (φ : Ed d → ℝ) x v = 0 := by
      rw [(hφ_cd.differentiable (by simp) x).lineDeriv_eq_fderiv, hfd0]; simp
    exact hx (by simp [hld0])
  have hsupp_r : Function.support (fun x => (φ : Ed d → ℝ) x • innerSL ℝ (WithLp.toLp 2 (u.grad x)) v) ⊆ (Ω : Set (Ed d)) := by
    intro x hx
    by_contra hxΩ
    have hx_not : x ∉ tsupport (φ : Ed d → ℝ) := fun h => hxΩ (hφ_sub h)
    have h0 : (φ : Ed d → ℝ) x = 0 := image_eq_zero_of_notMem_tsupport hx_not
    exact hx (by simp [h0])
  have hsetL : (∫ x, lineDeriv ℝ (φ : Ed d → ℝ) x v • u.val x) =
      ∫ x in (Ω : Set (Ed d)), lineDeriv ℝ (φ : Ed d → ℝ) x v • u.val x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Ed d)))
      fun x hx => by by_contra h; exact hx (hsupp_ld (Function.mem_support.mpr h))).symm
  have hsetR : (∫ x, (φ : Ed d → ℝ) x • innerSL ℝ (WithLp.toLp 2 (u.grad x)) v) =
      ∫ x in (Ω : Set (Ed d)), (φ : Ed d → ℝ) x • innerSL ℝ (WithLp.toLp 2 (u.grad x)) v :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Ed d)))
      fun x hx => by by_contra h; exact hx (hsupp_r (Function.mem_support.mpr h))).symm
  rw [hsetL, hsetR]
  have hI_L : ∀ i : Fin d, Integrable (fun x => v i * (u.val x * fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1)))
      (volume.restrict (Ω : Set (Ed d))) := by
    intro i
    have hcd_i : Continuous (fun x => fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1)) :=
      ((hφ_cd.continuous_fderiv (by simp)).clm_apply continuous_const)
    have hcs_i : HasCompactSupport (fun x => fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1)) :=
      hφ_cs.fderiv ℝ |>.comp_left (g := fun L : Ed d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl
    have hlp_i : MemLp (fun x => fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1)) 2 (volume.restrict (Ω : Set (Ed d))) :=
      (hcd_i.memLp_of_hasCompactSupport hcs_i).restrict _
    exact (u.memLp_val.integrable_mul hlp_i).const_mul (v i)
  have hI_R : ∀ i : Fin d, Integrable (fun x => v i * (u.grad x i * (φ : Ed d → ℝ) x))
      (volume.restrict (Ω : Set (Ed d))) := by
    intro i
    have hlp_φ : MemLp (φ : Ed d → ℝ) 2 (volume.restrict (Ω : Set (Ed d))) :=
      (hφ_cd.continuous.memLp_of_hasCompactSupport hφ_cs).restrict _
    exact ((u.memLp_grad i).integrable_mul hlp_φ).const_mul (v i)
  have hLHS : ∫ x in (Ω : Set (Ed d)), lineDeriv ℝ (φ : Ed d → ℝ) x v • u.val x =
      ∑ i : Fin d, v i * ∫ x in (Ω : Set (Ed d)), u.val x * fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1) := by
    have heq : (fun x => lineDeriv ℝ (φ : Ed d → ℝ) x v • u.val x) =
        fun x => ∑ i : Fin d, v i * (u.val x * fderiv ℝ (φ : Ed d → ℝ) x (EuclideanSpace.single i 1)) := by
      ext x; rw [hline x, smul_eq_mul, Finset.sum_mul]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_finset_sum_aux Finset.univ (fun i _ => hI_L i)]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  have hRHS : ∫ x in (Ω : Set (Ed d)), (φ : Ed d → ℝ) x • innerSL ℝ (WithLp.toLp 2 (u.grad x)) v =
      ∑ i : Fin d, v i * ∫ x in (Ω : Set (Ed d)), u.grad x i * (φ : Ed d → ℝ) x := by
    have heq : (fun x => (φ : Ed d → ℝ) x • innerSL ℝ (WithLp.toLp 2 (u.grad x)) v) =
        fun x => ∑ i : Fin d, v i * (u.grad x i * (φ : Ed d → ℝ) x) := by
      ext x
      simp only [smul_eq_mul, innerSL_apply_apply, EuclideanSpace.inner_eq_star_dotProduct,
        star_trivial, dotProduct, WithLp.ofLp_toLp, Finset.mul_sum]
      refine Finset.sum_congr rfl fun i _ => by ring
    rw [heq, integral_finset_sum_aux Finset.univ (fun i _ => hI_R i)]
    refine Finset.sum_congr rfl fun i _ => integral_const_mul _ _
  rw [hLHS, hRHS, ← Finset.sum_neg_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [u.hasGrad i (φ : Ed d → ℝ) hφ_cd hφ_cs hφ_sub]; ring

private noncomputable def toTauCetiW1p {d : ℕ} {Ω : TopologicalSpace.Opens (Ed d)}
    (u : WeakH1R (Ω : Set (Ed d))) : TauCeti.W1p volume Ω 2 :=
  let uLp : Lp ℝ 2 (volume.restrict (Ω : Set (Ed d))) := u.memLp_val.toLp u.val
  let gLp : Lp (Ed d) 2 (volume.restrict (Ω : Set (Ed d))) :=
    (memLp_toLp_vec u.memLp_grad).toLp (fun x => WithLp.toLp 2 (u.grad x))
  have hfd : TauCeti.HasWeakFDerivOn volume Ω uLp (fun x => innerSL ℝ (gLp x)) := by
    have h1 := hasWeakFDerivOn_of_weakH1R u
    have h2 := h1.congr_ae (u.memLp_val.coeFn_toLp).symm
    refine h2.congr_ae_deriv ?_
    filter_upwards [(memLp_toLp_vec u.memLp_grad).coeFn_toLp] with x hx
    rw [hx]
  TauCeti.W1p.mk uLp gLp hfd

private theorem toTauCetiW1p_value_ae {d : ℕ} {Ω : TopologicalSpace.Opens (Ed d)}
    (u : WeakH1R (Ω : Set (Ed d))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Ed d)), TauCeti.W1p.value (toTauCetiW1p u) x = u.val x := by
  unfold toTauCetiW1p
  rw [TauCeti.W1p.value_mk]
  exact u.memLp_val.coeFn_toLp

private theorem toTauCetiW1p_gradient_ae {d : ℕ} {Ω : TopologicalSpace.Opens (Ed d)}
    (u : WeakH1R (Ω : Set (Ed d))) :
    ∀ᵐ x ∂volume.restrict (Ω : Set (Ed d)),
      TauCeti.W1p.gradient (toTauCetiW1p u) x = WithLp.toLp 2 (u.grad x) := by
  unfold toTauCetiW1p
  rw [TauCeti.W1p.gradient_mk]
  exact (memLp_toLp_vec u.memLp_grad).coeFn_toLp

private theorem hasWeakGradR_of_hasWeakFDerivOn {d : ℕ} {Ω : TopologicalSpace.Opens (Ed d)}
    {f : Ed d → ℝ} {G : Ed d → Ed d}
    (h : TauCeti.HasWeakFDerivOn volume Ω f (fun x => innerSL ℝ (G x))) :
    HasWeakGradR (Ω : Set (Ed d)) f (fun x i => G x i) := by
  intro i φ hφ hcs hsub
  let ψ : TestFunction Ω ℝ (⊤ : ℕ∞) := ⟨φ, hφ, hcs, hsub⟩
  have hline := (TauCeti.hasWeakLineDerivOn_iff_testFunction.mp
    ((TauCeti.hasWeakFDerivOn_iff.mp h) (EuclideanSpace.single i (1 : ℝ)))).2.2.2 ψ
  have hsupp_l : Function.support (fun x => lineDeriv ℝ (ψ : Ed d → ℝ) x (EuclideanSpace.single i 1) • f x) ⊆
      (Ω : Set (Ed d)) := by
    intro x hx
    by_contra hxΩ
    have h0 : φ =ᶠ[𝓝 x] 0 := notMem_tsupport_iff_eventuallyEq.mp (fun hm => hxΩ (hsub hm))
    have hfd0 : fderiv ℝ φ x = 0 := by rw [h0.fderiv_eq]; simp
    have hld0 : lineDeriv ℝ (ψ : Ed d → ℝ) x (EuclideanSpace.single i 1) = 0 := by
      change lineDeriv ℝ φ x (EuclideanSpace.single i 1) = 0
      rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv, hfd0]; simp
    exact hx (by simp [hld0])
  have hsupp_r : Function.support (fun x => (ψ : Ed d → ℝ) x • innerSL ℝ (G x) (EuclideanSpace.single i 1)) ⊆
      (Ω : Set (Ed d)) := by
    intro x hx
    by_contra hxΩ
    have h0 : φ x = 0 := image_eq_zero_of_notMem_tsupport (fun hm => hxΩ (hsub hm))
    exact hx (by simp [ψ, h0])
  have hsetL : (∫ x, lineDeriv ℝ (ψ : Ed d → ℝ) x (EuclideanSpace.single i 1) • f x) =
      ∫ x in (Ω : Set (Ed d)), lineDeriv ℝ (ψ : Ed d → ℝ) x (EuclideanSpace.single i 1) • f x :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Ed d)))
      fun x hx => by by_contra hm; exact hx (hsupp_l (Function.mem_support.mpr hm))).symm
  have hsetR : (∫ x, (ψ : Ed d → ℝ) x • innerSL ℝ (G x) (EuclideanSpace.single i 1)) =
      ∫ x in (Ω : Set (Ed d)), (ψ : Ed d → ℝ) x • innerSL ℝ (G x) (EuclideanSpace.single i 1) :=
    (setIntegral_eq_integral_of_forall_compl_eq_zero (s := (Ω : Set (Ed d)))
      fun x hx => by by_contra hm; exact hx (hsupp_r (Function.mem_support.mpr hm))).symm
  rw [hsetL, hsetR] at hline
  have hL : ∫ x in (Ω : Set (Ed d)), f x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      ∫ x in (Ω : Set (Ed d)), lineDeriv ℝ (ψ : Ed d → ℝ) x (EuclideanSpace.single i 1) • f x := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change f x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      lineDeriv ℝ φ x (EuclideanSpace.single i 1) * f x
    rw [(hφ.differentiable (by simp) x).lineDeriv_eq_fderiv]; ring
  have hR : ∫ x in (Ω : Set (Ed d)), G x i * φ x =
      ∫ x in (Ω : Set (Ed d)), (ψ : Ed d → ℝ) x • innerSL ℝ (G x) (EuclideanSpace.single i 1) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change G x i * φ x = φ x * inner ℝ (G x) (EuclideanSpace.single i (1 : ℝ))
    simp [EuclideanSpace.inner_single_right, mul_comm]
  rw [hL, hR]; exact hline

/-! ## 2. Global `C¹` Linear Extension from `[-M, M]` to `ℝ` -/

private noncomputable def linearExtendC1 (M : ℝ) (f f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < -M then f (-M) + f' (-M) * (t + M)
  else if t ≤ M then f t
  else f M + f' M * (t - M)

private noncomputable def linearExtendC1Deriv (M : ℝ) (f' : ℝ → ℝ) (t : ℝ) : ℝ :=
  if t < -M then f' (-M)
  else if t ≤ M then f' t
  else f' M

private theorem linearExtendC1_eq_on {M : ℝ} {f f' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (-M) M) :
    linearExtendC1 M f f' t = f t := by
  unfold linearExtendC1
  rw [if_neg (not_lt.mpr ht.1), if_pos ht.2]

private theorem linearExtendC1Deriv_eq_on {M : ℝ} {f' : ℝ → ℝ} {t : ℝ} (ht : t ∈ Icc (-M) M) :
    linearExtendC1Deriv M f' t = f' t := by
  unfold linearExtendC1Deriv
  rw [if_neg (not_lt.mpr ht.1), if_pos ht.2]

private theorem continuous_linearExtendC1Deriv {M : ℝ} (hM : 0 ≤ M) {f' : ℝ → ℝ}
    (hf' : ContinuousOn f' (Icc (-M) M)) :
    Continuous (linearExtendC1Deriv M f') := by
  have hclamp : Continuous (fun t : ℝ => max (-M) (min M t)) :=
    continuous_const.max (continuous_const.min continuous_id)
  have hmem : ∀ t : ℝ, max (-M) (min M t) ∈ Icc (-M) M := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have heq : linearExtendC1Deriv M f' = fun t => f' (max (-M) (min M t)) := by
    ext t; unfold linearExtendC1Deriv
    by_cases h1 : t < -M
    · rw [if_pos h1, min_eq_right (by linarith), max_eq_left h1.le]
    · push Not at h1
      rw [if_neg (not_lt.mpr h1)]
      by_cases h2 : t ≤ M
      · rw [if_pos h2, min_eq_right h2, max_eq_right h1]
      · push Not at h2
        rw [if_neg (not_le.mpr h2), min_eq_left h2.le, max_eq_right (by linarith)]
  rw [heq]
  exact hf'.comp_continuous hclamp hmem

private theorem hasDerivAt_linearExtendC1 {M : ℝ} (hM : 0 ≤ M) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (-M) M, HasDerivAt f (f' t) t) (t : ℝ) :
    HasDerivAt (linearExtendC1 M f f') (linearExtendC1Deriv M f' t) t := by
  rcases lt_trichotomy t (-M) with hlt | ht_neg | hgt
  · have hev : linearExtendC1 M f f' =ᶠ[𝓝 t] fun s => f (-M) + f' (-M) * (s + M) := by
      filter_upwards [eventually_lt_nhds hlt] with s hs
      unfold linearExtendC1; rw [if_pos hs]
    have hd : HasDerivAt (fun s => f (-M) + f' (-M) * (s + M)) (f' (-M)) t := by
      simpa using (((hasDerivAt_id t).add_const M).const_mul (f' (-M))).const_add (f (-M))
    rw [show linearExtendC1Deriv M f' t = f' (-M) by unfold linearExtendC1Deriv; rw [if_pos hlt]]
    exact hd.congr_of_eventuallyEq hev
  · subst ht_neg
    rw [hasDerivAt_iff_tendsto_slope,
        show linearExtendC1Deriv M f' (-M) = f' (-M) from linearExtendC1Deriv_eq_on ⟨le_rfl, by linarith⟩,
        show (𝓝[≠] (-M)) = 𝓝[<] (-M) ⊔ 𝓝[>] (-M) by rw [← nhdsWithin_union, Set.Iio_union_Ioi],
        tendsto_sup]
    have hv : linearExtendC1 M f f' (-M) = f (-M) := linearExtendC1_eq_on ⟨le_rfl, by linarith⟩
    constructor
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with s (hs : s < -M)
      rw [slope_def_field, hv]
      have hval : linearExtendC1 M f f' s = f (-M) + f' (-M) * (s + M) := by
        unfold linearExtendC1; rw [if_pos hs]
      rw [hval]
      have hne : s - -M ≠ 0 := sub_ne_zero.mpr hs.ne
      have hsum : s + M = s - -M := by ring
      rw [hsum]; field_simp [hne]; ring
    · rcases eq_or_lt_of_le hM with hM0 | hMpos
      · subst hM0
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : -0 < s)
        have hs0 : 0 < s := by simpa using hs
        rw [slope_def_field, hv]
        have hval : linearExtendC1 0 f f' s = f 0 + f' 0 * (s - 0) := by
          unfold linearExtendC1
          have h1 : ¬ s < -0 := by linarith
          have h2 : ¬ s ≤ 0 := not_le.mpr hs0
          simp only [h1, h2, ite_false]
        rw [hval, neg_zero, sub_zero]
        field_simp [hs0.ne']; ring
      · have hfr := hasDerivWithinAt_iff_tendsto_slope.mp
          ((hf (-M) ⟨le_rfl, by linarith⟩).hasDerivWithinAt (s := Ioi (-M)))
        have hsub : Ioi (-M) ⊆ Ioi (-M) \ {-M} := fun s hs => ⟨hs, (ne_of_gt hs)⟩
        refine (hfr.mono_left (nhdsWithin_mono (-M) hsub)).congr' ?_
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_lt_nhds (show -M < M by linarith)),
          self_mem_nhdsWithin] with s hs_lt (hs_gt : -M < s)
        rw [slope_def_field, slope_def_field, hv, linearExtendC1_eq_on ⟨hs_gt.le, hs_lt.le⟩]
  · rcases lt_trichotomy t M with hltM | ht_pos | hgtM
    · have hev : linearExtendC1 M f f' =ᶠ[𝓝 t] f := by
        filter_upwards [eventually_gt_nhds hgt, eventually_lt_nhds hltM] with s hs1 hs2
        exact linearExtendC1_eq_on ⟨hs1.le, hs2.le⟩
      rw [linearExtendC1Deriv_eq_on ⟨hgt.le, hltM.le⟩]
      exact (hf t ⟨hgt.le, hltM.le⟩).congr_of_eventuallyEq hev
    · rw [ht_pos] at hgt ⊢
      rw [hasDerivAt_iff_tendsto_slope,
          show linearExtendC1Deriv M f' M = f' M from linearExtendC1Deriv_eq_on ⟨by linarith, le_rfl⟩,
          show (𝓝[≠] M) = 𝓝[<] M ⊔ 𝓝[>] M by rw [← nhdsWithin_union, Set.Iio_union_Ioi],
          tendsto_sup]
      have hv : linearExtendC1 M f f' M = f M := linearExtendC1_eq_on ⟨by linarith, le_rfl⟩
      constructor
      · have hfl := hasDerivWithinAt_iff_tendsto_slope.mp
          ((hf M ⟨by linarith, le_rfl⟩).hasDerivWithinAt (s := Iio M))
        have hsub : Iio M ⊆ Iio M \ {M} := fun s hs => ⟨hs, ne_of_lt hs⟩
        refine (hfl.mono_left (nhdsWithin_mono M hsub)).congr' ?_
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds hgt),
          self_mem_nhdsWithin] with s hs_gt (hs_lt : s < M)
        rw [slope_def_field, slope_def_field, hv, linearExtendC1_eq_on ⟨hs_gt.le, hs_lt.le⟩]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [self_mem_nhdsWithin] with s (hs : M < s)
        rw [slope_def_field, hv]
        have hval : linearExtendC1 M f f' s = f M + f' M * (s - M) := by
          unfold linearExtendC1
          have h1 : ¬ s < -M := not_lt.mpr (by linarith)
          have h2 : ¬ s ≤ M := not_le.mpr hs
          simp only [h1, h2, ite_false]
        rw [hval]
        have hne : s - M ≠ 0 := sub_ne_zero.mpr hs.ne'
        field_simp [hne]; ring
    · have hev : linearExtendC1 M f f' =ᶠ[𝓝 t] fun s => f M + f' M * (s - M) := by
        filter_upwards [eventually_gt_nhds hgtM] with s hs
        unfold linearExtendC1
        have h1 : ¬ s < -M := not_lt.mpr (by linarith)
        have h2 : ¬ s ≤ M := not_le.mpr hs
        simp only [h1, h2, ite_false]
      have hd : HasDerivAt (fun s => f M + f' M * (s - M)) (f' M) t := by
        simpa using (((hasDerivAt_id t).sub_const M).const_mul (f' M)).const_add (f M)
      rw [show linearExtendC1Deriv M f' t = f' M by
        unfold linearExtendC1Deriv
        have h1 : ¬ t < -M := not_lt.mpr (by linarith)
        have h2 : ¬ t ≤ M := not_le.mpr hgtM
        simp only [h1, h2, ite_false]]
      exact hd.congr_of_eventuallyEq hev

private theorem contDiff_one_linearExtendC1 {M : ℝ} (hM : 0 ≤ M) {f f' : ℝ → ℝ}
    (hf : ∀ t ∈ Icc (-M) M, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc (-M) M)) :
    ContDiff ℝ 1 (linearExtendC1 M f f') := by
  rw [contDiff_one_iff_deriv]
  refine ⟨fun t => (hasDerivAt_linearExtendC1 hM hf t).differentiableAt, ?_⟩
  have heq : deriv (linearExtendC1 M f f') = linearExtendC1Deriv M f' :=
    funext fun t => (hasDerivAt_linearExtendC1 hM hf t).deriv
  rw [heq]
  exact continuous_linearExtendC1Deriv hM hf'

/-! ## 3. Proved Bulk Sobolev Rules (Zero Axioms!) -/

/-- **Proved Stampacchia Level-Set Theorem**: `∇u = 0` a.e. on `{u = 0}` for every `u ∈ H¹(Ω; ℝ)`. -/
theorem weakH1R_grad_zero_on_zero {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω)
    (u : WeakH1R Ω) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict Ω, u.val x = 0 → u.grad x i = 0 := by
  let Ωo : TopologicalSpace.Opens (Ed d) := ⟨Ω, hΩ⟩
  let w : TauCeti.W1p volume Ωo 2 := toTauCetiW1p u
  have hls := TauCeti.W1p.gradient_ae_eq_zero_on_level_set (p := (2 : ℝ≥0∞)) (by norm_num) w 0
  filter_upwards [hls, toTauCetiW1p_value_ae (Ω := Ωo) u, toTauCetiW1p_gradient_ae (Ω := Ωo) u] with x h1 h2 h3 hu0
  have hval0 : TauCeti.W1p.value w x = 0 := by rw [h2, hu0]
  have hgrad0 : TauCeti.W1p.gradient w x = 0 := h1 hval0
  have hgi := congrArg (fun v : Ed d => v i) (h3.symm.trans hgrad0)
  simpa using hgi

/-- **Proved Stampacchia Positive-Part Truncation**: `(u)_+ = max(u, 0) ∈ H¹(Ω; ℝ)` with
`∇(u)_+ = 1_{u > 0} ∇u` a.e. -/
theorem weakH1R_posPart_exists {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω) (u : WeakH1R Ω) :
    ∃ w : WeakH1R Ω,
      (∀ x, w.val x = max (u.val x) 0) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, w.grad x i = if 0 < u.val x then u.grad x i else 0) := by
  let Ωo : TopologicalSpace.Opens (Ed d) := ⟨Ω, hΩ⟩
  let wu : TauCeti.W1p volume Ωo 2 := toTauCetiW1p u
  have hpos := TauCeti.W1p.hasWeakFDerivOn_posPart (p := (2 : ℝ≥0∞)) (by norm_num) wu
  have hv_ae := toTauCetiW1p_value_ae (Ω := Ωo) u
  have hg_ae := toTauCetiW1p_gradient_ae (Ω := Ωo) u
  have hfd : TauCeti.HasWeakFDerivOn volume Ωo (fun x => max (u.val x) 0)
      (fun x => innerSL ℝ (WithLp.toLp 2 (fun i => if 0 < u.val x then u.grad x i else 0))) := by
    refine (hpos.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hv_ae] with x hx; rw [hx]
    · filter_upwards [hv_ae, hg_ae] with x hx hg
      congr 1
      ext i
      by_cases h0 : 0 < u.val x
      · have hmem : x ∈ {y | 0 < TauCeti.W1p.value wu y} := by change 0 < TauCeti.W1p.value wu x; rw [hx]; exact h0
        rw [Set.indicator_of_mem hmem, hg]; simp [h0]
      · have hmem : x ∉ {y | 0 < TauCeti.W1p.value wu y} := by change ¬ 0 < TauCeti.W1p.value wu x; rw [hx]; exact h0
        rw [Set.indicator_of_notMem hmem]; simp [h0]
  have hmem_val : MemLp (fun x => max (u.val x) 0) 2 (volume.restrict Ω) := by
    refine u.memLp_val.mono (u.memLp_val.aestronglyMeasurable.sup aestronglyMeasurable_const)
      (ae_of_all _ fun x => ?_)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (le_max_right _ _)]
    exact max_le (le_abs_self _) (abs_nonneg _)
  have hmem_grad : ∀ i : Fin d, MemLp (fun x => if 0 < u.val x then u.grad x i else 0) 2 (volume.restrict Ω) := by
    intro i
    have hmeas : AEStronglyMeasurable (fun x => if 0 < u.val x then u.grad x i else 0) (volume.restrict Ω) := by
      let fu := u.memLp_val.aestronglyMeasurable.mk u.val
      have hm : AEStronglyMeasurable (fun x => if 0 < fu x then u.grad x i else 0) (volume.restrict Ω) :=
        ((u.memLp_grad i).aestronglyMeasurable.indicator
          (measurableSet_lt (measurable_const (a := (0 : ℝ))) u.memLp_val.aestronglyMeasurable.measurable_mk)).congr
          (ae_of_all _ fun x => by simp only [Set.indicator_apply, Set.mem_setOf_eq, fu])
      refine hm.congr ?_
      filter_upwards [u.memLp_val.aestronglyMeasurable.ae_eq_mk] with x hx; simp [fu, hx]
    refine (u.memLp_grad i).mono hmeas (ae_of_all _ fun x => ?_)
    split_ifs
    · exact le_rfl
    · simp
  exact ⟨{
    val := fun x => max (u.val x) 0
    grad := fun x i => if 0 < u.val x then u.grad x i else 0
    memLp_val := hmem_val
    memLp_grad := hmem_grad
    hasGrad := hasWeakGradR_of_hasWeakFDerivOn (Ω := Ωo) hfd
  }, fun _ => rfl, fun _ => ae_of_all _ fun _ => rfl⟩

/-- **Proved `C¹` Composition Chain Rule on `H¹(Ω; ℝ) ∩ L^∞(Ω)`**:
`f ∘ u ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` with `∇(f ∘ u) = f'(u) ∇u` a.e. -/
theorem weakH1LinfR_compC1_exists {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤)
    (u : WeakH1LinfR Ω) (f f' : ℝ → ℝ)
    (hf : ∀ t ∈ Icc (-u.bound) u.bound, HasDerivAt f (f' t) t)
    (hf' : ContinuousOn f' (Icc (-u.bound) u.bound)) :
    ∃ w : WeakH1LinfR Ω,
      (∀ x, w.val x = f (u.val x)) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, w.grad x i = f' (u.val x) * u.grad x i) := by
  let Ωo : TopologicalSpace.Opens (Ed d) := ⟨Ω, hΩ⟩
  let wu : TauCeti.W1p volume Ωo 2 := toTauCetiW1p u.toWeakH1R
  let F := linearExtendC1 u.bound f f'
  have hF_cd : ContDiff ℝ 1 F := contDiff_one_linearExtendC1 u.bound_nonneg hf hf'
  have hv_ae := toTauCetiW1p_value_ae (Ω := Ωo) u.toWeakH1R
  have hg_ae := toTauCetiW1p_gradient_ae (Ω := Ωo) u.toWeakH1R
  have hM_ae : ∀ᵐ x ∂volume.restrict (Ωo : Set (Ed d)), |TauCeti.W1p.value wu x| ≤ u.bound := by
    filter_upwards [hv_ae, u.ae_le] with x h1 h2; rw [h1]; exact h2
  have hcomp := TauCeti.W1p.hasWeakFDerivOn_comp_of_ae_abs_le (p := (2 : ℝ≥0∞)) (by norm_num) hF_cd hM_ae
  have hfd : TauCeti.HasWeakFDerivOn volume Ωo (fun x => f (u.val x))
      (fun x => innerSL ℝ (WithLp.toLp 2 (fun i => f' (u.val x) * u.grad x i))) := by
    refine (hcomp.congr_ae ?_).congr_ae_deriv ?_
    · filter_upwards [hv_ae, u.ae_le] with x h1 h2
      rw [h1]
      exact linearExtendC1_eq_on (abs_le.mp h2)
    · filter_upwards [hv_ae, hg_ae, u.ae_le] with x h1 h2 h3
      rw [h1, h2, (hasDerivAt_linearExtendC1 u.bound_nonneg hf (u.val x)).deriv,
          linearExtendC1Deriv_eq_on (abs_le.mp h3)]
      congr 1
  -- Bounds on `f` and `f'` on compact `Icc (-u.bound) u.bound`:
  have hf_cont : ContinuousOn f (Icc (-u.bound) u.bound) := fun t ht =>
    (hf t ht).continuousAt.continuousWithinAt
  obtain ⟨Cf, hCf⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-u.bound) u.bound, |f t| ≤ C := by
    have hcomp := isCompact_Icc.image_of_continuousOn hf_cont.abs
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
    have hm := hC ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at hm
    exact le_trans hm (le_max_left C 0)
  obtain ⟨Cf', hCf'⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (-u.bound) u.bound, |f' t| ≤ C := by
    have hcomp := isCompact_Icc.image_of_continuousOn hf'.abs
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
    have hm := hC ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_abs] at hm
    exact le_trans hm (le_max_left C 0)
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
  have hf_ae_m : AEStronglyMeasurable (fun x => f (u.val x)) (volume.restrict Ω) := by
    refine (hF_cd.continuous.comp_aestronglyMeasurable u.memLp_val.aestronglyMeasurable).congr ?_
    filter_upwards [u.ae_le] with x hx
    exact linearExtendC1_eq_on (abs_le.mp hx)
  have hf'_ae_m : AEStronglyMeasurable (fun x => f' (u.val x)) (volume.restrict Ω) := by
    refine ((continuous_linearExtendC1Deriv u.bound_nonneg hf').comp_aestronglyMeasurable
      u.memLp_val.aestronglyMeasurable).congr ?_
    filter_upwards [u.ae_le] with x hx
    exact linearExtendC1Deriv_eq_on (abs_le.mp hx)
  have hmem_val : MemLp (fun x => f (u.val x)) 2 (volume.restrict Ω) :=
    MemLp.of_bound hf_ae_m Cf (by filter_upwards [u.ae_le] with x hx; rw [Real.norm_eq_abs]; exact hCf.2 _ (abs_le.mp hx))
  have hmem_grad : ∀ i : Fin d, MemLp (fun x => f' (u.val x) * u.grad x i) 2 (volume.restrict Ω) := by
    intro i
    refine ((u.memLp_grad i).const_mul Cf').mono (hf'_ae_m.mul (u.memLp_grad i).aestronglyMeasurable) ?_
    filter_upwards [u.ae_le] with x hx
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg hCf'.1]
    exact mul_le_mul_of_nonneg_right (hCf'.2 _ (abs_le.mp hx)) (abs_nonneg _)
  exact ⟨{
    val := fun x => f (u.val x)
    grad := fun x i => f' (u.val x) * u.grad x i
    memLp_val := hmem_val
    memLp_grad := hmem_grad
    hasGrad := hasWeakGradR_of_hasWeakFDerivOn (Ω := Ωo) hfd
    bound := Cf
    bound_nonneg := hCf.1
    ae_le := by filter_upwards [u.ae_le] with x hx; exact hCf.2 _ (abs_le.mp hx)
  }, fun _ => rfl, fun _ => ae_of_all _ fun _ => rfl⟩

private def WeakH1LinfR.add {d : ℕ} {Ω : Set (Ed d)} (u v : WeakH1LinfR Ω) : WeakH1LinfR Ω where
  val := fun x => u.val x + v.val x
  grad := fun x i => u.grad x i + v.grad x i
  memLp_val := u.memLp_val.add v.memLp_val
  memLp_grad := fun i => (u.memLp_grad i).add (v.memLp_grad i)
  hasGrad := u.hasGrad.add u.memLp_val v.memLp_val u.memLp_grad v.memLp_grad v.hasGrad
  bound := u.bound + v.bound
  bound_nonneg := add_nonneg u.bound_nonneg v.bound_nonneg
  ae_le := by
    filter_upwards [u.ae_le, v.ae_le] with x hu hv
    exact le_trans (abs_add_le _ _) (add_le_add hu hv)

private noncomputable def WeakH1LinfC.imPart {d : ℕ} {Ω : Set (Ed d)} (ψ : WeakH1LinfC Ω) : WeakH1LinfR Ω :=
  (WeakH1LinfC.smulC (-Complex.I) ψ).rePart

/-- **Proved Real `H¹ ∩ L^∞` Product Rule**: derived from `compC1` with `t ↦ t²` via
polarization `u v = ((u + v)² - (u - v)²) / 4`! -/
theorem weakH1LinfR_mul_exists {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤)
    (u v : WeakH1LinfR Ω) :
    ∃ w : WeakH1LinfR Ω,
      (∀ x, w.val x = u.val x * v.val x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, w.grad x i = u.grad x i * v.val x + u.val x * v.grad x i) := by
  let uv_add : WeakH1LinfR Ω := u.add v
  let uv_sub : WeakH1LinfR Ω := u.sub v
  have hsq_d : ∀ t : ℝ, HasDerivAt (fun s : ℝ => s ^ 2) (2 * t) t := fun t => by
    simpa using hasDerivAt_pow 2 t
  have hsq_c : Continuous (fun t : ℝ => (2 : ℝ) * t) := continuous_const.mul continuous_id
  obtain ⟨s1, hs1_v, hs1_g⟩ := weakH1LinfR_compC1_exists hΩ hvol uv_add (fun t => t ^ 2) (fun t => 2 * t)
    (fun t _ => hsq_d t) hsq_c.continuousOn
  obtain ⟨s2, hs2_v, hs2_g⟩ := weakH1LinfR_compC1_exists hΩ hvol uv_sub (fun t => t ^ 2) (fun t => 2 * t)
    (fun t _ => hsq_d t) hsq_c.continuousOn
  let diff := s1.sub s2
  have hval_eq : ∀ x, (1 / 4 : ℝ) * diff.val x = u.val x * v.val x := fun x => by
    change (1 / 4 : ℝ) * (s1.val x - s2.val x) = _
    rw [hs1_v x, hs2_v x]; change (1 / 4 : ℝ) * ((u.val x + v.val x) ^ 2 - (u.val x - v.val x) ^ 2) = _; ring
  have hgrad_ae : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω,
      (1 / 4 : ℝ) * diff.grad x i = u.grad x i * v.val x + u.val x * v.grad x i := by
    intro i
    filter_upwards [hs1_g i, hs2_g i] with x h1 h2
    change (1 / 4 : ℝ) * (s1.grad x i - s2.grad x i) = _
    rw [h1, h2]
    change (1 / 4 : ℝ) * (2 * (u.val x + v.val x) * (u.grad x i + v.grad x i) -
      2 * (u.val x - v.val x) * (u.grad x i - v.grad x i)) = _
    ring
  exact ⟨{
    val := fun x => u.val x * v.val x
    grad := fun x i => (1 / 4 : ℝ) * diff.grad x i
    memLp_val := by
      convert diff.memLp_val.const_mul (1 / 4 : ℝ) using 1
      ext x; exact (hval_eq x).symm
    memLp_grad := fun i => (diff.memLp_grad i).const_mul (1 / 4 : ℝ)
    hasGrad := by
      have h := diff.hasGrad.smul (1 / 4 : ℝ)
      intro i φ hφ hcs hsub
      have h1 := h i φ hφ hcs hsub
      simpa only [hval_eq] using h1
    bound := u.bound * v.bound
    bound_nonneg := mul_nonneg u.bound_nonneg v.bound_nonneg
    ae_le := by
      filter_upwards [u.ae_le, v.ae_le] with x hu hv
      rw [abs_mul]; exact mul_le_mul hu hv (abs_nonneg _) u.bound_nonneg
  }, fun _ => rfl, hgrad_ae⟩

/-- **Proved Complex `H¹ ∩ L^∞` Product Rule**: derived by splitting `u, v` into real and
imaginary parts and applying `weakH1LinfR_mul_exists`! -/
theorem weakH1LinfC_mul_exists {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω) (hvol : volume Ω ≠ ⊤)
    (u v : WeakH1LinfC Ω) :
    ∃ w : WeakH1LinfC Ω,
      (∀ x, w.val x = u.val x * v.val x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, w.grad x i = u.grad x i * v.val x + u.val x * v.grad x i) := by
  let ur := u.rePart; let ui := u.imPart; let vr := v.rePart; let vi := v.imPart
  obtain ⟨p1, hp1_v, hp1_g⟩ := weakH1LinfR_mul_exists hΩ hvol ur vr
  obtain ⟨p2, hp2_v, hp2_g⟩ := weakH1LinfR_mul_exists hΩ hvol ui vi
  obtain ⟨p3, hp3_v, hp3_g⟩ := weakH1LinfR_mul_exists hΩ hvol ur vi
  obtain ⟨p4, hp4_v, hp4_g⟩ := weakH1LinfR_mul_exists hΩ hvol ui vr
  let wr := p1.sub p2
  let wi := p3.add p4
  let wC : WeakH1LinfC Ω := {
    val := fun x => u.val x * v.val x
    grad := fun x i => (wr.grad x i : ℂ) + Complex.I * (wi.grad x i : ℂ)
    memLp_val := by
      have hre : MemLp (fun x => (wr.val x : ℂ)) 2 (volume.restrict Ω) := memLp_ofReal wr.memLp_val
      have him : MemLp (fun x => Complex.I * (wi.val x : ℂ)) 2 (volume.restrict Ω) :=
        (memLp_ofReal wi.memLp_val).const_mul Complex.I
      convert hre.add him using 1
      ext x; simp only [Pi.add_apply]
      apply Complex.ext
      · simp [wr, wi, hp1_v, hp2_v, hp3_v, hp4_v, ur, ui, vr, vi,
          WeakH1LinfC.rePart, WeakH1LinfC.imPart, WeakH1LinfC.smulC, WeakH1LinfR.sub, WeakH1LinfR.add]
      · simp [wr, wi, hp1_v, hp2_v, hp3_v, hp4_v, ur, ui, vr, vi,
          WeakH1LinfC.rePart, WeakH1LinfC.imPart, WeakH1LinfC.smulC, WeakH1LinfR.sub, WeakH1LinfR.add]
    memLp_grad := fun i => (memLp_ofReal (wr.memLp_grad i)).add ((memLp_ofReal (wi.memLp_grad i)).const_mul Complex.I)
    hasGrad := by
      have h1 := wr.toC.hasGrad
      have h2 := wi.toC.hasGrad.smul Complex.I
      have hadd := h1.add (memLp_ofReal wr.memLp_val) ((memLp_ofReal wi.memLp_val).const_mul Complex.I)
        (fun i => memLp_ofReal (wr.memLp_grad i)) (fun i => (memLp_ofReal (wi.memLp_grad i)).const_mul Complex.I) h2
      intro i φ hφ hcs hsub
      have heq := hadd i φ hφ hcs hsub
      have hval_eq : ∀ x, (wr.val x : ℂ) + Complex.I * (wi.val x : ℂ) = u.val x * v.val x := fun x => by
        apply Complex.ext
        · simp [wr, wi, hp1_v, hp2_v, hp3_v, hp4_v, ur, ui, vr, vi,
            WeakH1LinfC.rePart, WeakH1LinfC.imPart, WeakH1LinfC.smulC, WeakH1LinfR.sub, WeakH1LinfR.add]
        · simp [wr, wi, hp1_v, hp2_v, hp3_v, hp4_v, ur, ui, vr, vi,
            WeakH1LinfC.rePart, WeakH1LinfC.imPart, WeakH1LinfC.smulC, WeakH1LinfR.sub, WeakH1LinfR.add]
      simpa only [WeakH1LinfR.toC, WeakH1R.toC, hval_eq] using heq
    bound := u.bound * v.bound
    bound_nonneg := mul_nonneg u.bound_nonneg v.bound_nonneg
    ae_le := by
      filter_upwards [u.ae_le, v.ae_le] with x hu hv
      rw [norm_mul]; exact mul_le_mul hu hv (norm_nonneg _) u.bound_nonneg
  }
  refine ⟨wC, fun _ => rfl, fun i => ?_⟩
  filter_upwards [hp1_g i, hp2_g i, hp3_g i, hp4_g i] with x h1 h2 h3 h4
  change ((p1.grad x i - p2.grad x i : ℝ) : ℂ) + Complex.I * ((p3.grad x i + p4.grad x i : ℝ) : ℂ) = _
  rw [h1, h2, h3, h4]
  apply Complex.ext <;>
    simp [ur, ui, vr, vi, WeakH1LinfC.rePart, WeakH1LinfC.imPart, WeakH1LinfC.smulC] <;> ring

/-! ## 4. Canonical Proved `ClassicalSobolevCalculus` Instance -/

/-- **Unconditional Proved Bulk Sobolev Calculus (`TauCeti.W1p` + `TraceOp`)**:
Constructs the complete `ClassicalSobolevCalculus D tr` record directly from `HasWeakGradR`
using `TauCeti.W1p` (`ChainRule` and `LevelSet`), with zero bulk Sobolev assumptions. -/
theorem provedSobolevCalculus {d : ℕ} (D : GLDomain d) (tr : TraceOp D) :
    ClassicalSobolevCalculus D tr where
  mulCC u v := by
    obtain ⟨w, hval, hgrad⟩ := weakH1LinfC_mul_exists D.isOpen_Ω D.vol_ne_top u v
    exact ⟨w, hval, hgrad, tr.traceC_mul u v w (ae_of_all _ hval)⟩
  compC1 u f f' hf hf' := by
    obtain ⟨w, hval, hgrad⟩ := weakH1LinfR_compC1_exists D.isOpen_Ω D.vol_ne_top u f f' hf hf'
    exact ⟨w, hval, hgrad, tr.traceR_compC1 u w f f' hf hf' (ae_of_all _ hval)⟩
  posPart u := by
    obtain ⟨w, hval, hgrad⟩ := weakH1R_posPart_exists D.isOpen_Ω u
    exact ⟨w, hval, hgrad, tr.traceR_posPart u w (ae_of_all _ hval)⟩
  grad_zero_on_zero u i := weakH1R_grad_zero_on_zero D.isOpen_Ω u i

end SuperconductorCurrentLaw
