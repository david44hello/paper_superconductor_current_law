-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Defs
public import SuperconductorCurrentLaw.WeakGrad
public import SuperconductorCurrentLaw.PhiM
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Derived Sobolev Operations and Integrability Helpers

Builds all `H¹ ∩ L^∞` algebraic constructors (`toC`, `conj`, `rePart`, `smulC`, `const`, `sub`)
from `HasWeakGradR`, `HasWeakGradC`, and `TraceOp`, together with `L²`/`L¹` integrability lemmas
for covariant gradients, anisotropic inner products, supercurrents, and Robin boundary integrals.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Basic `L²` / `L¹` Integrability Helpers -/

theorem ae_restrict_union {α : Type*} [MeasurableSpace α] {μ : Measure α} {s t : Set α}
    {p : α → Prop} (hs : ∀ᵐ x ∂μ.restrict s, p x) (ht : ∀ᵐ x ∂μ.restrict t, p x) :
    ∀ᵐ x ∂μ.restrict (s ∪ t), p x :=
  ae_mono (Measure.restrict_union_le s t) (ae_add_measure_iff.mpr ⟨hs, ht⟩)

theorem re_neg_I_mul_ofReal (r : ℝ) : (-Complex.I * (r : ℂ)).re = 0 := by
  rw [mul_comm, Complex.re_ofReal_mul]; simp

theorem re_ofReal_mul_complex (r : ℝ) (z : ℂ) : ((r : ℂ) * z).re = r * z.re :=
  Complex.re_ofReal_mul r z

theorem integrable_norm_sq_of_memLp {α E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} {f : α → E} (hf : MemLp f 2 μ) :
    Integrable (fun x => ‖f x‖ ^ 2) μ :=
  (hf.norm.integrable_mul hf.norm).congr (ae_of_all _ fun _ => by simp only [Pi.mul_apply, sq])

theorem aestronglyMeasurable_comp_of_continuousOn_Icc {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {u : α → ℝ} {f : ℝ → ℝ} {B : ℝ} (hB : 0 ≤ B)
    (hu : AEStronglyMeasurable u μ) (hbd : ∀ᵐ x ∂μ, |u x| ≤ B)
    (hf : ContinuousOn f (Icc (-B) B)) :
    AEStronglyMeasurable (fun x => f (u x)) μ := by
  let clamp : ℝ → ℝ := fun t => max (-B) (min t B)
  have hclamp_cont : Continuous clamp := continuous_const.max (continuous_id.min continuous_const)
  have hclamp_mem : ∀ t : ℝ, clamp t ∈ Icc (-B) B := fun t =>
    ⟨le_max_left _ _, max_le (by linarith) (min_le_right _ _)⟩
  have hfc : Continuous (fun t => f (clamp t)) := hf.comp_continuous hclamp_cont hclamp_mem
  refine (hfc.comp_aestronglyMeasurable hu).congr ?_
  filter_upwards [hbd] with x hx
  have hle := abs_le.mp hx
  have hce : clamp (u x) = u x := by
    dsimp only [clamp]; rw [min_eq_left hle.2, max_eq_right hle.1]
  rw [hce]

theorem integrable_sum {α ι E : Type*} [MeasurableSpace α] [NormedAddCommGroup E]
    {μ : Measure α} (s : Finset ι) {f : ι → α → E}
    (hf : ∀ i ∈ s, Integrable (f i) μ) :
    Integrable (fun x => ∑ i ∈ s, f i x) μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    simp_rw [Finset.sum_insert ha]
    exact (hf a (Finset.mem_insert_self a s)).add
      (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

theorem memLp_mul_of_ae_bound_R {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℝ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f μ) (hf_bd : ∀ᵐ x ∂μ, |f x| ≤ C)
    (hg : MemLp g 2 μ) :
    MemLp (fun x => f x * g x) 2 μ := by
  have h1 : MemLp (fun x => C * ‖g x‖) 2 μ := hg.norm.const_mul C
  refine h1.mono (hf_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hf_bd] with x hx
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs, Real.norm_eq_abs,
    abs_of_nonneg (mul_nonneg hC (abs_nonneg _))]
  exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)

theorem memLp_mul_of_ae_bound_C {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {f g : α → ℂ} {C : ℝ} (hC : 0 ≤ C)
    (hf_meas : AEStronglyMeasurable f μ) (hf_bd : ∀ᵐ x ∂μ, ‖f x‖ ≤ C)
    (hg : MemLp g 2 μ) :
    MemLp (fun x => f x * g x) 2 μ := by
  have h1 : MemLp (fun x => C * ‖g x‖) 2 μ := hg.norm.const_mul C
  refine h1.mono (hf_meas.mul hg.aestronglyMeasurable) ?_
  filter_upwards [hf_bd] with x hx
  rw [norm_mul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hC (norm_nonneg _))]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

theorem memLp_ofReal {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℝ}
    (hf : MemLp f 2 μ) : MemLp (fun x => (f x : ℂ)) 2 μ :=
  Complex.ofRealCLM.comp_memLp' hf

theorem memLp_conj {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => star (f x)) 2 μ :=
  Complex.conjCLE.toContinuousLinearMap.comp_memLp' hf

theorem memLp_re {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => (f x).re) 2 μ :=
  Complex.reCLM.comp_memLp' hf

theorem memLp_covGrad {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω) (ψ : WeakH1C Ω) (i : Fin d) :
    MemLp (fun x => covGrad C.A ψ.val ψ.grad x i) 2 (volume.restrict Ω) := by
  unfold covGrad
  have hA : MemLp (fun x => (Complex.I * (C.A x i : ℂ)) * ψ.val x) 2 (volume.restrict Ω) := by
    refine memLp_mul_of_ae_bound_C C.A_bound_nonneg
      (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (C.A_meas i)))
      ?_ ψ.memLp_val
    filter_upwards [C.A_ae_le i] with x hx
    simp only [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
    exact hx
  exact (ψ.memLp_grad i).sub hA

theorem memLp_covGradShift {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω) (ψ : WeakH1LinfC Ω)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict Ω)) (i : Fin d) :
    MemLp (fun x => covGradShift C.A ω ψ.val ψ.grad x i) 2 (volume.restrict Ω) := by
  have heq : (fun x => covGradShift C.A ω ψ.val ψ.grad x i) =
      fun x => covGrad C.A ψ.val ψ.grad x i - Complex.I * (ω x i : ℂ) * ψ.val x := by
    ext x; unfold covGradShift covGrad; push_cast; ring
  rw [heq]
  have h1 := memLp_covGrad C ψ.toWeakH1C i
  have h2 : MemLp (fun x => ψ.val x * (Complex.I * (ω x i : ℂ))) 2 (volume.restrict Ω) :=
    memLp_mul_of_ae_bound_C ψ.bound_nonneg ψ.memLp_val.aestronglyMeasurable ψ.ae_le
      ((memLp_ofReal (hω i)).const_mul Complex.I)
  have h2' : MemLp (fun x => Complex.I * (ω x i : ℂ) * ψ.val x) 2 (volume.restrict Ω) := by
    convert h2 using 1; ext x; ring
  exact h1.sub h2'

theorem integrable_matInnerC {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω)
    {u v : Ed d → Fin d → ℂ}
    (hu : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω))
    (hv : ∀ i, MemLp (fun x => v x i) 2 (volume.restrict Ω)) :
    Integrable (fun x => matInnerC (C.M x) (u x) (v x)) (volume.restrict Ω) := by
  unfold matInnerC
  refine integrable_sum Finset.univ fun i _ => integrable_sum Finset.univ fun j _ => ?_
  have hMbd : ∀ᵐ x ∂volume.restrict Ω, |C.M x i j| ≤ C.m_max := by
    filter_upwards [C.M_elliptic] with x hMx
    have hm0 : 0 ≤ C.m_min := C.m_min_pos.le
    have hcs := matInnerR_sq_le hm0 hMx (Pi.single i 1) (Pi.single j 1)
    have hii : matNormSqR (C.M x) (Pi.single i 1) ≤ C.m_max := by
      have := (hMx.2 (Pi.single i 1)).2
      simpa [Pi.single_apply] using this
    have hjj : matNormSqR (C.M x) (Pi.single j 1) ≤ C.m_max := by
      have := (hMx.2 (Pi.single j 1)).2
      simpa [Pi.single_apply] using this
    have hij : matInnerR (C.M x) (Pi.single i 1) (Pi.single j 1) = C.M x i j := by
      unfold matInnerR
      simp [Pi.single_apply]
    rw [hij] at hcs
    have hnn_i : 0 ≤ matNormSqR (C.M x) (Pi.single i 1) := matNormSqR_nonneg hm0 hMx _
    have hmmax_nn : 0 ≤ C.m_max := le_trans hm0 C.m_le
    have hsq : (C.M x i j) ^ 2 ≤ C.m_max ^ 2 := by nlinarith
    exact abs_le_of_sq_le_sq hsq hmmax_nn
  have hmmax_nn : 0 ≤ C.m_max := le_trans C.m_min_pos.le C.m_le
  have hMv : MemLp (fun x => (C.M x i j : ℂ) * v x j) 2 (volume.restrict Ω) := by
    refine memLp_mul_of_ae_bound_C hmmax_nn
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (C.M_meas i j)) ?_ (hv j)
    filter_upwards [hMbd] with x hx
    simpa [Complex.norm_real, Real.norm_eq_abs] using hx
  have hprod : Integrable (fun x => star (u x i) * ((C.M x i j : ℂ) * v x j)) (volume.restrict Ω) :=
    (memLp_conj (hu i)).integrable_mul hMv
  convert hprod using 1; ext x; ring

theorem integrable_matNormSqC {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω)
    {u : Ed d → Fin d → ℂ}
    (hu : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) :
    Integrable (fun x => matNormSqC (C.M x) (u x)) (volume.restrict Ω) := by
  have h := (integrable_matInnerC C hu hu).re
  simpa only [RCLike.re_to_complex, matNormSqC] using h

theorem integrable_matInnerR {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω)
    {u v : Ed d → Fin d → ℝ}
    (hu : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω))
    (hv : ∀ i, MemLp (fun x => v x i) 2 (volume.restrict Ω)) :
    Integrable (fun x => matInnerR (C.M x) (u x) (v x)) (volume.restrict Ω) := by
  have h := (integrable_matInnerC C (fun i => memLp_ofReal (hu i)) (fun i => memLp_ofReal (hv i))).re
  simp only [RCLike.re_to_complex] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  unfold matInnerR matInnerC
  simp [Complex.re_sum, Complex.star_def]

theorem integrable_matNormSqR {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω)
    {u : Ed d → Fin d → ℝ}
    (hu : ∀ i, MemLp (fun x => u x i) 2 (volume.restrict Ω)) :
    Integrable (fun x => matNormSqR (C.M x) (u x)) (volume.restrict Ω) :=
  integrable_matInnerR C hu hu

theorem integrable_robin_C {d : ℕ} (D : GLDomain d) (tr : TraceOp D)
    (φ ψ : WeakH1C D.Ω) :
    Integrable (fun x => ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ x)
      (D.surf.restrict D.Γ_R) := by
  have hinv_bd : ∀ᵐ x ∂D.surf.restrict D.Γ_R, ‖((1 / D.b x : ℝ) : ℂ)‖ ≤ 1 / D.b_min := by
    filter_upwards [D.b_ae_ge] with x hx
    have hbx : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hx
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hbx.le)]
    exact one_div_le_one_div_of_le D.b_min_pos hx
  have hinv_meas : AEStronglyMeasurable (fun x => ((1 / D.b x : ℝ) : ℂ)) (D.surf.restrict D.Γ_R) := by
    have h1 : AEStronglyMeasurable (fun x => 1 / D.b x) (D.surf.restrict D.Γ_R) :=
      ((measurable_const.div measurable_id).comp_aemeasurable D.b_meas.aemeasurable).aestronglyMeasurable
    exact Complex.continuous_ofReal.comp_aestronglyMeasurable h1
  have h1 : MemLp (fun x => ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x)) 2 (D.surf.restrict D.Γ_R) :=
    memLp_mul_of_ae_bound_C (one_div_nonneg.mpr D.b_min_pos.le) hinv_meas hinv_bd
      (memLp_conj (tr.memLp_traceC φ))
  exact h1.integrable_mul (tr.memLp_traceC ψ)

theorem integrable_robin_normSq {d : ℕ} (D : GLDomain d) (tr : TraceOp D) (φ : WeakH1C D.Ω) :
    Integrable (fun x => (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2) (D.surf.restrict D.Γ_R) := by
  have h := (integrable_robin_C D tr φ φ).re
  simp only [RCLike.re_to_complex] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  have hnorm : star (tr.traceC φ x) * tr.traceC φ x = ((‖tr.traceC φ x‖ ^ 2 : ℝ) : ℂ) := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
  dsimp only
  rw [mul_assoc, hnorm, ← Complex.ofReal_mul, Complex.ofReal_re]

theorem integrable_supercurrent_dot {d : ℕ} {Ω : Set (Ed d)} (C : GLCoeffs d Ω)
    (ψ : WeakH1LinfC Ω) {ω : Ed d → Fin d → ℝ}
    (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict Ω)) :
    Integrable (fun x => vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x)) (volume.restrict Ω) := by
  have hu : ∀ i, MemLp (fun x => Complex.I * (ω x i : ℂ) * ψ.val x) 2 (volume.restrict Ω) := by
    intro i
    have h1 : MemLp (fun x => ψ.val x * (Complex.I * (ω x i : ℂ))) 2 (volume.restrict Ω) :=
      memLp_mul_of_ae_bound_C ψ.bound_nonneg ψ.memLp_val.aestronglyMeasurable ψ.ae_le
        ((memLp_ofReal (hω i)).const_mul Complex.I)
    convert h1 using 1; ext x; ring
  have h := (integrable_matInnerC C hu (memLp_covGrad C ψ.toWeakH1C)).re
  simp only [RCLike.re_to_complex] at h
  refine h.congr (ae_of_all _ fun x => ?_)
  unfold vecDotR supercurrent matInnerC
  simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have h1 : -Complex.I * (ω x i : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) *
        covGrad C.A ψ.val ψ.grad x j =
      ((ω x i * C.M x i j : ℝ) : ℂ) *
        (-Complex.I * ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j)) := by
    push_cast; ring
  rw [h1, Complex.re_ofReal_mul]
  simp [Complex.mul_re, mul_assoc]

/-! ## 2. Derived `WeakH1` / `WeakH1Linf` Constructors -/

/-- Embed `u ∈ H¹(Ω; ℝ)` into `H¹(Ω; ℂ)`. -/
def WeakH1R.toC {d : ℕ} {Ω : Set (Ed d)} (u : WeakH1R Ω) : WeakH1C Ω where
  val := fun x => (u.val x : ℂ)
  grad := fun x i => (u.grad x i : ℂ)
  memLp_val := memLp_ofReal u.memLp_val
  memLp_grad := fun i => memLp_ofReal (u.memLp_grad i)
  hasGrad := by
    intro i φ hφ hsupp hsub
    have h := u.hasGrad i φ hφ hsupp hsub
    have hL : ∫ x in Ω, (u.val x : ℂ) * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) =
        ((∫ x in Ω, u.val x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]
      exact integral_ofReal
    have hR : ∫ x in Ω, (u.grad x i : ℂ) * (φ x : ℂ) =
        ((∫ x in Ω, u.grad x i * φ x : ℝ) : ℂ) := by
      simp_rw [← Complex.ofReal_mul]
      exact integral_ofReal
    rw [hL, hR, h, Complex.ofReal_neg]

/-- Embed `u ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` into `H¹(Ω; ℂ) ∩ L^∞(Ω)`. -/
def WeakH1LinfR.toC {d : ℕ} {Ω : Set (Ed d)} (u : WeakH1LinfR Ω) : WeakH1LinfC Ω where
  toWeakH1C := u.toWeakH1R.toC
  bound := u.bound
  bound_nonneg := u.bound_nonneg
  ae_le := by
    filter_upwards [u.ae_le] with x hx
    simpa [WeakH1R.toC, Complex.norm_real, Real.norm_eq_abs] using hx

/-- Complex conjugate of `ψ ∈ H¹(Ω; ℂ) ∩ L^∞(Ω)`. -/
def WeakH1LinfC.conj {d : ℕ} {Ω : Set (Ed d)} (ψ : WeakH1LinfC Ω) : WeakH1LinfC Ω where
  val := fun x => star (ψ.val x)
  grad := fun x i => star (ψ.grad x i)
  memLp_val := memLp_conj ψ.memLp_val
  memLp_grad := fun i => memLp_conj (ψ.memLp_grad i)
  hasGrad := by
    intro i φ hφ hsupp hsub
    have h := congrArg (starRingEnd ℂ) (ψ.hasGrad i φ hφ hsupp hsub)
    have hL : (starRingEnd ℂ) (∫ x in Ω, ψ.val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) =
        ∫ x in Ω, star (ψ.val x) * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) := by
      change Complex.conjCLE (∫ x in Ω, ψ.val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) = _
      rw [← Complex.conjCLE.integral_comp_comm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Complex.star_def]
    have hR : (starRingEnd ℂ) (∫ x in Ω, ψ.grad x i * (φ x : ℂ)) =
        ∫ x in Ω, star (ψ.grad x i) * (φ x : ℂ) := by
      change Complex.conjCLE (∫ x in Ω, ψ.grad x i * (φ x : ℂ)) = _
      rw [← Complex.conjCLE.integral_comp_comm]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Complex.star_def]
    rw [hL, map_neg, hR] at h
    exact h
  bound := ψ.bound
  bound_nonneg := ψ.bound_nonneg
  ae_le := by
    filter_upwards [ψ.ae_le] with x hx
    simpa using hx

/-- Real part of `ψ ∈ H¹(Ω; ℂ) ∩ L^∞(Ω)`. -/
def WeakH1LinfC.rePart {d : ℕ} {Ω : Set (Ed d)} (ψ : WeakH1LinfC Ω) : WeakH1LinfR Ω where
  val := fun x => (ψ.val x).re
  grad := fun x i => (ψ.grad x i).re
  memLp_val := memLp_re ψ.memLp_val
  memLp_grad := fun i => memLp_re (ψ.memLp_grad i)
  hasGrad := by
    intro i φ hφ hsupp hsub
    have h := congrArg Complex.re (ψ.hasGrad i φ hφ hsupp hsub)
    have hd_mem : MemLp (fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) 2 (volume.restrict Ω) :=
      ((Complex.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
        ((hasCompactSupport_fderiv_apply hsupp i).comp_left Complex.ofReal_zero) (μ := volume)).restrict Ω
    have hφ_mem : MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict Ω) :=
      ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
        (hsupp.comp_left Complex.ofReal_zero) (μ := volume)).restrict Ω
    have hI1 : Integrable (fun x => ψ.val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) (volume.restrict Ω) :=
      ψ.memLp_val.integrable_mul hd_mem
    have hI2 : Integrable (fun x => ψ.grad x i * (φ x : ℂ)) (volume.restrict Ω) :=
      (ψ.memLp_grad i).integrable_mul hφ_mem
    have hL : (∫ x in Ω, ψ.val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)).re =
        ∫ x in Ω, (ψ.val x).re * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI1]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Complex.reCLM_apply, Complex.mul_re]
    have hR : (∫ x in Ω, ψ.grad x i * (φ x : ℂ)).re =
        ∫ x in Ω, (ψ.grad x i).re * φ x := by
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Complex.reCLM_apply, Complex.mul_re]
    rw [hL, Complex.neg_re, hR] at h
    exact h
  bound := ψ.bound
  bound_nonneg := ψ.bound_nonneg
  ae_le := by
    filter_upwards [ψ.ae_le] with x hx
    exact le_trans (Complex.abs_re_le_norm (ψ.val x)) hx

/-- Scalar multiplication of `ψ ∈ H¹(Ω; ℂ) ∩ L^∞(Ω)` by `c : ℂ`. -/
noncomputable def WeakH1LinfC.smulC {d : ℕ} {Ω : Set (Ed d)} (c : ℂ) (ψ : WeakH1LinfC Ω) : WeakH1LinfC Ω where
  val := fun x => c * ψ.val x
  grad := fun x i => c * ψ.grad x i
  memLp_val := ψ.memLp_val.const_mul c
  memLp_grad := fun i => (ψ.memLp_grad i).const_mul c
  hasGrad := ψ.hasGrad.smul c
  bound := ‖c‖ * ψ.bound
  bound_nonneg := mul_nonneg (norm_nonneg c) ψ.bound_nonneg
  ae_le := by
    filter_upwards [ψ.ae_le] with x hx
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left hx (norm_nonneg c)

/-- Constant function in `H¹(Ω; ℝ) ∩ L^∞(Ω)` on a finite-volume open set. -/
def WeakH1LinfR.const {d : ℕ} {Ω : Set (Ed d)} (hvol : volume Ω ≠ ⊤) (c : ℝ) : WeakH1LinfR Ω where
  val := fun _ => c
  grad := fun _ _ => 0
  memLp_val := by
    have : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
    exact memLp_const c
  memLp_grad := fun _ => MemLp.zero
  hasGrad := by
    intro i φ hφ hsupp hsub
    simp only [zero_mul, integral_zero, neg_zero]
    rw [integral_const_mul, integral_fderiv_eq_zero_of_hasCompactSupport i φ hφ hsupp hsub, mul_zero]
  bound := |c|
  bound_nonneg := abs_nonneg c
  ae_le := ae_of_all _ fun _ => le_rfl

/-- Difference of two functions in `H¹(Ω; ℝ) ∩ L^∞(Ω)`. -/
def WeakH1LinfR.sub {d : ℕ} {Ω : Set (Ed d)} (u v : WeakH1LinfR Ω) : WeakH1LinfR Ω where
  val := fun x => u.val x - v.val x
  grad := fun x i => u.grad x i - v.grad x i
  memLp_val := u.memLp_val.sub v.memLp_val
  memLp_grad := fun i => (u.memLp_grad i).sub (v.memLp_grad i)
  hasGrad := by
    have hneg : HasWeakGradR Ω (fun x => (-1 : ℝ) * v.val x) (fun x i => (-1 : ℝ) * v.grad x i) :=
      v.hasGrad.smul (-1)
    have hadd := u.hasGrad.add u.memLp_val (v.memLp_val.const_mul (-1)) u.memLp_grad
      (fun i => (v.memLp_grad i).const_mul (-1)) hneg
    intro i φ hφ hsupp hsub
    have h := hadd i φ hφ hsupp hsub
    have hL : ∫ x in Ω, (u.val x - v.val x) * fderiv ℝ φ x (EuclideanSpace.single i 1) =
        ∫ x in Ω, (u.val x + (-1 : ℝ) * v.val x) * fderiv ℝ φ x (EuclideanSpace.single i 1) :=
      integral_congr_ae (ae_of_all _ fun x => by ring)
    have hR : ∫ x in Ω, (u.grad x i - v.grad x i) * φ x =
        ∫ x in Ω, (u.grad x i + (-1 : ℝ) * v.grad x i) * φ x :=
      integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hL, hR]
    exact h
  bound := u.bound + v.bound
  bound_nonneg := add_nonneg u.bound_nonneg v.bound_nonneg
  ae_le := by
    filter_upwards [u.ae_le, v.ae_le] with x hu hv
    calc |u.val x - v.val x| ≤ |u.val x| + |v.val x| := abs_sub _ _
      _ ≤ u.bound + v.bound := add_le_add hu hv

end SuperconductorCurrentLaw
