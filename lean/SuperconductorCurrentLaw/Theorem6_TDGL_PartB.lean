-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem6_TDGL_PartA
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 6(b): Genuine 3D Weak TDGL Superconducting-Banks Power & Voltage Floors (`thm:tdgl` (b))

Proves Step 6 (temporal-gauge $W^{1,1}(0, T)$ energy differentiation) and Theorem 6(b)
(eqs. (T6b)–(T6b')) directly from the genuine weak 3D gauge-invariant TDGL system
(`SatisfiesWeakTDGL1At`, `SatisfiesWeakChargeConsAt`), static vector potential `A`,
Bochner `H¹(0, T; L²)` weak time derivatives, `T`-periodicity up to global phase
`ψ(T) = e^{i α_T} ψ(0)`, and `provedSobolevCalculus D tr`:
1. `hasWeakGradC_ae_eq`: distributional uniqueness of weak gradient on open `Ω`.
2. `glFreeEnergy_global_phase_invariance`: `ψ(T) = e^{i α_T} ψ(0)` implies
   `glFreeEnergy(ψ T) = glFreeEnergy(ψ 0)`.
3. `tdgl_temporal_gauge_weak_deriv`: **Step 6 Core Distributional Cancellation** — proves
   `HasWeakTimeDeriv T (e^{i Λ} Dψ) (e^{i Λ} (D(D_t ψ) - i (∇Φ_el) ψ))` in `L²(Ω; ℂ^d)` by
   spatial/temporal IBP cancellation of `± i (∇Λ) e^{i Λ} D_t ψ` without ever forming `Φ_el Dψ`.
4. `tdgl_free_energy_balance`: **Step 6 Full Free-Energy Balance** — combines kinetic (`u = e^{i Λ} Dψ`),
   quadratic (`-α |ψ|²`), quartic (`(β/2) |ψ|⁴`), and Robin (`b⁻¹ |ψ|²`) $W^{1,1}(0, T)$ energy
   identities, tests genuine weak `(TDGL-1)` against `D_t ψ ∈ V₀`, tests genuine weak `(TDGL-2)`
   against `Φ̃ = Φ_el - V(t)(1 - w) ∈ V₀`, and proves
   `overline{I · V} = overline{γ ∫_Ω |D_t ψ|²} + overline{P_Joule}`.
5. `thm_tdgl_b_genuine`: derives the collar supercurrent ceiling `|overline{I_s}| ≤ I_bound(χ, θ)`
   directly from genuine weak `(TDGL-1)` tested against `χ² ψ(t) ∈ V₀` and proves BOTH (T6b) and (T6b').
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Uniqueness of Weak Gradient & Global-Phase Invariance of `glFreeEnergy` -/

/-- Distributional uniqueness of complex weak gradients on an open set `Ω ⊆ ℝ^d`. -/
theorem hasWeakGradC_ae_eq {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω)
    {u v : WeakH1C Ω} (hval : ∀ᵐ x ∂volume.restrict Ω, u.val x = v.val x) (i : Fin d) :
    ∀ᵐ x ∂volume.restrict Ω, u.grad x i = v.grad x i := by
  have hdiff_lp : MemLp (fun x => u.grad x i - v.grad x i) 2 (volume.restrict Ω) :=
    (u.memLp_grad i).sub (v.memLp_grad i)
  have hloc : LocallyIntegrableOn (fun x => u.grad x i - v.grad x i) Ω volume := by
    rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
    intro K hKΩ hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact (hdiff_lp.mono_measure (Measure.restrict_mono hKΩ le_rfl)).integrable one_le_two
  have hzero := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hloc (fun φ hφ hcs hsub => by
    have hu := u.hasGrad i φ hφ hcs hsub
    have hv := v.hasGrad i φ hφ hcs hsub
    have hL : ∫ x in Ω, u.val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) =
        ∫ x in Ω, v.val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) := by
      refine integral_congr_ae ?_
      filter_upwards [hval] with x hx; rw [hx]
    have hR : ∫ x in Ω, u.grad x i * (φ x : ℂ) = ∫ x in Ω, v.grad x i * (φ x : ℂ) := by
      have : -(∫ x in Ω, u.grad x i * (φ x : ℂ)) = -(∫ x in Ω, v.grad x i * (φ x : ℂ)) := by
        rw [← hu, ← hv, hL]
      exact neg_inj.mp this
    have hφ_mem : MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict Ω) :=
      ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
        (hcs.comp_left Complex.ofReal_zero) (μ := volume)).restrict Ω
    have hIu : Integrable (fun x => u.grad x i * (φ x : ℂ)) (volume.restrict Ω) :=
      (u.memLp_grad i).integrable_mul hφ_mem
    have hIv : Integrable (fun x => v.grad x i * (φ x : ℂ)) (volume.restrict Ω) :=
      (v.memLp_grad i).integrable_mul hφ_mem
    have hsub_int : ∫ x in Ω, φ x • (u.grad x i - v.grad x i) =
        (∫ x in Ω, u.grad x i * (φ x : ℂ)) - (∫ x in Ω, v.grad x i * (φ x : ℂ)) := by
      rw [← integral_sub hIu hIv]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      simp [Complex.real_smul]; ring
    have hsupp_zero : ∫ x, φ x • (u.grad x i - v.grad x i) ∂volume =
        ∫ x in Ω, φ x • (u.grad x i - v.grad x i) := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun hm => hx (hsub hm), zero_smul]
    rw [hsupp_zero, hsub_int, hR, sub_self])
  filter_upwards [ae_restrict_of_ae hzero, ae_restrict_mem hΩ.measurableSet] with x hx hmem
  exact sub_eq_zero.mp (hx hmem)

/-- Global-phase invariance of `glFreeEnergy`: if `ψ_T = e^{i α_T} ψ_0` a.e. in `Ω`,
then `glFreeEnergy D C tr ψ_T = glFreeEnergy D C tr ψ_0`! -/
theorem glFreeEnergy_global_phase_invariance {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {ψ₀ ψT : WeakH1LinfC D.Ω} {α_T : ℝ}
    (hper : ∀ᵐ x ∂volume.restrict D.Ω, ψT.val x = Complex.exp (Complex.I * (α_T : ℂ)) * ψ₀.val x) :
    glFreeEnergy D C tr ψT = glFreeEnergy D C tr ψ₀ := by
  let c : ℂ := Complex.exp (Complex.I * (α_T : ℂ))
  have hnc : ‖c‖ = 1 := by dsimp only [c]; rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
  have hunit : star c * c = 1 := by
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnc]; norm_num
  let cψ₀ : WeakH1C D.Ω := (ψ₀.smulC c).toWeakH1C
  have hgrad_ae : ∀ᵐ x ∂volume.restrict D.Ω, ∀ i : Fin d, ψT.grad x i = c * ψ₀.grad x i :=
    ae_all_iff.mpr fun i => hasWeakGradC_ae_eq D.isOpen_Ω (u := ψT.toWeakH1C) (v := cψ₀) hper i
  have htr_ae : ∀ᵐ x ∂D.surf, tr.traceC ψT.toWeakH1C x = c * tr.traceC ψ₀.toWeakH1C x :=
    tr.traceC_smul c ψ₀.toWeakH1C ψT.toWeakH1C hper
  unfold glFreeEnergy
  congr 1
  · refine integral_congr_ae ?_
    filter_upwards [hper, hgrad_ae] with x hval hgrad
    have hcov : covGrad C.A ψT.val ψT.grad x = fun i => c * covGrad C.A ψ₀.val ψ₀.grad x i := by
      ext i; unfold covGrad; rw [hval, hgrad i]; ring
    have hD : matNormSqC (C.M x) (covGrad C.A ψT.val ψT.grad x) =
        matNormSqC (C.M x) (covGrad C.A ψ₀.val ψ₀.grad x) := by
      rw [hcov]; unfold matNormSqC; rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc, hunit, one_mul]
    have hn : ‖ψT.val x‖ = ‖ψ₀.val x‖ := by rw [hval, norm_mul, hnc, one_mul]
    rw [hD, hn]
  · refine integral_congr_ae ?_
    filter_upwards [ae_restrict_of_ae htr_ae] with x htr
    rw [htr, norm_mul, hnc, one_mul]

/-! ## 2. Step 6: Temporal-Gauge Weak Time Derivative Cancellation (`∂_t u = e^{i Λ}(D(D_t ψ) - i(∇Φ_el)ψ)`) -/

/-- **Step 6 Core Distributional Cancellation**: Proves `HasWeakTimeDeriv T u_Lp du_Lp` in
`Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω)` for `u = e^{i Λ} Dψ` and
`du = e^{i Λ} (D(D_t ψ) - i (∇Φ_el) ψ)` by canceling the `± i (∇Λ) e^{i Λ} D_t ψ` terms
identically without ever forming `Φ_el Dψ`! -/
theorem tdgl_temporal_gauge_weak_deriv {d : ℕ} {Ω : Set (Ed d)} (hΩ : IsOpen Ω)
    {T : ℝ} (_hT : 0 < T)
    (A : Ed d → Fin d → ℝ)
    (ψ : ℝ → WeakH1LinfC Ω) (Φ_el : ℝ → WeakH1R Ω) (Dtψ : ℝ → WeakH1C Ω)
    (Λ : ℝ → Ed d → ℝ) (gΛ : ℝ → Ed d → Fin d → ℝ)
    (hΛ_m : ∀ t, AEStronglyMeasurable (Λ t) (volume.restrict Ω))
    (hu_lp : ∀ t, MemLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad A (ψ t).val (ψ t).grad x i)) 2 (volume.restrict Ω))
    (hdu_lp : ∀ t, MemLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) *
        (covGrad A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x))) 2 (volume.restrict Ω))
    (hu_mem : MemLp (fun t => (hu_lp t).toLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad A (ψ t).val (ψ t).grad x i))) 2 (volume.restrict (Ioo 0 T)))
    (hdu_mem : MemLp (fun t => (hdu_lp t).toLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) *
        (covGrad A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x)))) 2 (volume.restrict (Ioo 0 T)))
    (hSpace_tildeψ : ∀ (i : Fin d) (φ : Ed d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ) =
        - ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ))
    (hSpace_Dtψ : ∀ (i : Fin d) (φ : Ed d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ) =
        - ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ))
    (hTime_tildeψ : ∀ (η : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ∀ (χ : Ed d → ℂ), (∀ (t : ℝ), Integrable (fun x => Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x * χ x) (volume.restrict Ω)) →
        (∃ B : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖χ x‖ ≤ B) →
        AEStronglyMeasurable χ (volume.restrict Ω) →
        ∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x * χ x =
        - ∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x * χ x)
    (hTime_gΛψ : ∀ (i : Fin d) (η : ℝ → ℝ) (φ : Ed d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      ∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ) =
      - ∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω,
          (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
           (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ))
    (hA_bd : ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, |A x i| ≤ B)
    (hA_m : ∀ i : Fin d, AEStronglyMeasurable (fun x => A x i) (volume.restrict Ω))
    (hInt_split_t : ∀ (i : Fin d) (η : ℝ → ℝ) (φ : Ed d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) η → HasCompactSupport η → tsupport η ⊆ Ioo 0 T →
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∀ t ∈ Ioo 0 T,
        Integrable (fun x => Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) (volume.restrict Ω) ∧
        Integrable (fun x => Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) (volume.restrict Ω) ∧
        Integrable (fun x => Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) (volume.restrict Ω) ∧
        Integrable (fun x => Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) (volume.restrict Ω) ∧
        Integrable (fun x => Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
          (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) (volume.restrict Ω) ∧
        Integrable (fun x => Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) (volume.restrict Ω)) ∧
      Integrable (fun t => ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => (η t : ℂ) * ∫ x in Ω, Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
        (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) ∧
      Integrable (fun t => (η t : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) (volume.restrict (Ioo 0 T))) :
    HasWeakTimeDeriv T
      (fun t => (hu_lp t).toLp (fun x => toRVec (fun i =>
        Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad A (ψ t).val (ψ t).grad x i)))
      (fun t => (hdu_lp t).toLp (fun x => toRVec (fun i =>
        Complex.exp (Complex.I * (Λ t x : ℂ)) *
          (covGrad A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x)))) := by
  let u : ℝ → Ed d → Fin d → ℂ := fun t x i =>
    Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad A (ψ t).val (ψ t).grad x i
  let du : ℝ → Ed d → Fin d → ℂ := fun t x i =>
    Complex.exp (Complex.I * (Λ t x : ℂ)) *
      (covGrad A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x)
  let uL : ℝ → Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) :=
    fun t => (hu_lp t).toLp (fun x => toRVec (u t x))
  let duL : ℝ → Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) :=
    fun t => (hdu_lp t).toLp (fun x => toRVec (du t x))
  have htilde_lp : ∀ t : ℝ, MemLp (fun x => Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) 2 (volume.restrict Ω) := by
    intro t
    have he_m : AEStronglyMeasurable (fun x => Complex.exp (Complex.I * (Λ t x : ℂ))) (volume.restrict Ω) :=
      (Complex.continuous_exp.comp (continuous_const.mul Complex.continuous_ofReal)).comp_aestronglyMeasurable (hΛ_m t)
    exact (ψ t).memLp_val.mono (he_m.mul (ψ t).memLp_val.aestronglyMeasurable)
      (ae_of_all _ fun x => by rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul])
  intro η hη hcη hsη
  let W : Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) :=
    (∫ t in Ioo 0 T, deriv η t • uL t) + (∫ t in Ioo 0 T, η t • duL t)
  suffices hW0 : W = 0 by exact eq_neg_of_add_eq_zero_left hW0
  -- Step A: Complex space-time cancellation identity for every `i : Fin d` and `φ ∈ C_c^∞(Ω)`!
  have hcancel : ∀ (i : Fin d) (φ : Ed d → ℝ),
      ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
      (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, u t x i * (φ x : ℂ)) =
      - (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, du t x i * (φ x : ℂ)) := by
    intro i φ hφ hcsφ hsubφ
    obtain ⟨hIx, hIt1, hIt2, hIt3, hId1, hId2, hId3⟩ := hInt_split_t i η φ hη hcη hsη hφ hcsφ hsubφ
    have hu_split : ∀ t ∈ Ioo 0 T,
        (∫ x in Ω, u t x i * (φ x : ℂ)) =
        (∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) -
        (∫ x in Ω, Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) -
        (∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) := by
      intro t ht; obtain ⟨h1, h2, h3, _, _, _⟩ := hIx t ht
      have hs1 := integral_sub h1 h2
      have hs2 := integral_sub (h1.sub h2) h3
      dsimp only [Pi.sub_apply] at hs1 hs2
      rw [← hs1, ← hs2]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [u, covGrad]; ring)
    have hdu_split : ∀ t ∈ Ioo 0 T,
        (∫ x in Ω, du t x i * (φ x : ℂ)) =
        (∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) -
        (∫ x in Ω, Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
          (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) -
        (∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) := by
      intro t ht; obtain ⟨_, _, _, h4, h5, h6⟩ := hIx t ht
      have hs1 := integral_sub h4 h5
      have hs2 := integral_sub (h4.sub h5) h6
      dsimp only [Pi.sub_apply] at hs1 hs2
      rw [← hs1, ← hs2]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [du, covGrad]; ring)
    have hT1 : (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) =
        - (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) := by
      have hL1 : (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) =
          - (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [hSpace_tildeψ i φ hφ hcsφ hsubφ] with t ht; rw [ht]; ring
      have hR1 : (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) =
          - (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) := by
        rw [← integral_neg]; refine integral_congr_ae ?_
        filter_upwards [hSpace_Dtψ i φ hφ hcsφ hsubφ] with t ht; rw [ht]; ring
      have hχ_cont : Continuous (fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) :=
        Complex.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)
      have hχ_cs : HasCompactSupport (fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) :=
        (hasCompactSupport_fderiv_apply hcsφ i).comp_left Complex.ofReal_zero
      obtain ⟨Bχ, hBχ⟩ := hχ_cont.bounded_above_of_compact_support hχ_cs
      have hχ_I : ∀ t : ℝ, Integrable (fun x => Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x *
          (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) (volume.restrict Ω) := fun t =>
        (htilde_lp t).integrable_mul ((hχ_cont.memLp_of_hasCompactSupport hχ_cs (p := 2) (μ := volume)).restrict Ω)
      have hMid := hTime_tildeψ η hη hcη hsη (fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ))
        hχ_I ⟨Bχ, ae_of_all _ fun x => hBχ x⟩ hχ_cont.aestronglyMeasurable
      rw [hL1, hR1, hMid]
    have hT2 : (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) =
        - (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
          (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) := by
      have h2 := congrArg (Complex.I * ·) (hTime_gΛψ i η φ hη hcη hsη hφ hcsφ hsubφ)
      have hL2 : Complex.I * (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) =
          ∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ) := by
        rw [← integral_const_mul]; refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only; rw [mul_left_comm, ← integral_const_mul]; congr 1; refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
      have hR2 : Complex.I * (-(∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω,
            (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
             (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ))) =
          - (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
            (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) := by
        rw [mul_neg, ← integral_const_mul]; congr 1; refine integral_congr_ae (ae_of_all _ fun t => ?_)
        dsimp only; rw [mul_left_comm, ← integral_const_mul]; congr 1; refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
      rw [hL2, hR2] at h2; exact h2
    have hT3 : (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) =
        - (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) := by
      obtain ⟨BA, hBA_nn, hBA⟩ := hA_bd
      obtain ⟨Bφ, hBφ⟩ := (Complex.continuous_ofReal.comp hφ.continuous).bounded_above_of_compact_support
        (hcsφ.comp_left Complex.ofReal_zero)
      let χA : Ed d → ℂ := fun x => Complex.I * (A x i : ℂ) * (φ x : ℂ)
      have hχA_m : AEStronglyMeasurable χA (volume.restrict Ω) :=
        (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA_m i))).mul
          (Complex.continuous_ofReal.comp hφ.continuous).aestronglyMeasurable
      have hχA_lp : MemLp χA 2 (volume.restrict Ω) := by
        have hφ_lp : MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict Ω) :=
          ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
            (hcsφ.comp_left Complex.ofReal_zero) (μ := volume)).restrict Ω
        refine (memLp_mul_of_ae_bound_C hBA_nn
          (aestronglyMeasurable_const.mul (Complex.continuous_ofReal.comp_aestronglyMeasurable (hA_m i)))
          (by filter_upwards [hBA i] with x hx; rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]; exact hx)
          hφ_lp)
      have hχA_bd : ∃ B : ℝ, ∀ᵐ x ∂volume.restrict Ω, ‖χA x‖ ≤ B := by
        refine ⟨BA * max Bφ 0, ?_⟩
        filter_upwards [hBA i] with x hx
        dsimp only [χA]
        rw [norm_mul, norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul hx (le_trans (hBφ x) (le_max_left _ _)) (norm_nonneg _) hBA_nn
      have hχA_I : ∀ t : ℝ, Integrable (fun x => Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x * χA x) (volume.restrict Ω) :=
        fun t => (htilde_lp t).integrable_mul hχA_lp
      have h3 := hTime_tildeψ η hη hcη hsη χA hχA_I hχA_bd hχA_m
      have hL3 : (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) =
          ∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x * χA x :=
        integral_congr_ae (ae_of_all _ fun t => by
          dsimp only; congr 1; exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [χA]; ring))
      have hR3 : (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) =
          ∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x * χA x :=
        integral_congr_ae (ae_of_all _ fun t => by
          dsimp only; congr 1; exact integral_congr_ae (ae_of_all _ fun x => by dsimp only [χA]; ring))
      rw [hL3, hR3]; exact h3
    have hL_tot : (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, u t x i * (φ x : ℂ)) =
        (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) -
        (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) -
        (∫ t in Ioo 0 T, ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) := by
      have hs1 := integral_sub hIt1 hIt2
      have hs2 := integral_sub (hIt1.sub hIt2) hIt3
      dsimp only [Pi.sub_apply] at hs1 hs2
      rw [← hs1, ← hs2]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hu_split t ht]; ring
    have hR_tot : (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, du t x i * (φ x : ℂ)) =
        (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) -
        (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
          (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) -
        (∫ t in Ioo 0 T, (η t : ℂ) * ∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) := by
      have hs1 := integral_sub hId1 hId2
      have hs2 := integral_sub (hId1.sub hId2) hId3
      dsimp only [Pi.sub_apply] at hs1 hs2
      rw [← hs1, ← hs2]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
      rw [hdu_split t ht]; ring
    rw [hL_tot, hR_tot, hT1, hT2, hT3]; ring
  -- Step B: Deduce `W = 0` in `Lp` via `isOpen_Ω.ae_eq_zero_of_integral_contDiff_smul_eq_zero`!
  have hW_loc : LocallyIntegrableOn (W : Ed d → EuclideanSpace ℝ (Fin d × Fin 2)) Ω volume := by
    rw [locallyIntegrableOn_iff hΩ.isLocallyClosed]
    intro K hKΩ hK
    have : IsFiniteMeasure (volume.restrict K) := ⟨by simp [hK.measure_lt_top]⟩
    exact ((Lp.memLp W).mono_measure (Measure.restrict_mono hKΩ le_rfl)).integrable one_le_two
  have hW_ae0 := hΩ.ae_eq_zero_of_integral_contDiff_smul_eq_zero hW_loc (fun φ hφ hcsφ hsubφ => by
    ext p
    rcases p with ⟨i, c⟩
    have hφ_lp : MemLp φ 2 (volume.restrict Ω) := (hφ.continuous.memLp_of_hasCompactSupport hcsφ).restrict Ω
    have hφ_vec_lp : MemLp (fun x => φ x • EuclideanSpace.single (i, c) (1 : ℝ)) 2 (volume.restrict Ω) :=
      ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single (i, c) (1 : ℝ))).comp_memLp' hφ_lp
    let φLp : Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) := hφ_vec_lp.toLp _
    let Lφ : Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) →L[ℝ] ℝ := innerSL ℝ φLp
    have hfinI : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
    have hη'_lp : MemLp (deriv η) 2 (volume.restrict (Ioo 0 T)) :=
      ((hη.continuous_deriv (by simp)).memLp_of_hasCompactSupport hcη.deriv).restrict _
    have hη_lp : MemLp η 2 (volume.restrict (Ioo 0 T)) :=
      (hη.continuous.memLp_of_hasCompactSupport hcη).restrict _
    have hI_u : Integrable (fun t => deriv η t • uL t) (volume.restrict (Ioo 0 T)) :=
      (hη'_lp.smul hu_mem).integrable le_rfl
    have hI_du : Integrable (fun t => η t • duL t) (volume.restrict (Ioo 0 T)) :=
      (hη_lp.smul hdu_mem).integrable le_rfl
    have hLW : Lφ W =
        (∫ t in Ioo 0 T, deriv η t * Lφ (uL t)) + (∫ t in Ioo 0 T, η t * Lφ (duL t)) := by
      dsimp only [W]
      rw [map_add, ← Lφ.integral_comp_comm hI_u, ← Lφ.integral_comp_comm hI_du]
      simp_rw [map_smul, smul_eq_mul]
    have hL_eval : ∀ (v : Ed d → Fin d → ℂ) (hv : MemLp (fun x => toRVec (v x)) 2 (volume.restrict Ω)),
        Lφ (hv.toLp (fun x => toRVec (v x))) =
          if c = 0 then (∫ x in Ω, v x i * (φ x : ℂ)).re else (∫ x in Ω, v x i * (φ x : ℂ)).im := by
      intro v hv
      have hIv : Integrable (fun x => v x i * (φ x : ℂ)) (volume.restrict Ω) := by
        have hvi_lp : MemLp (fun x => v x i) 2 (volume.restrict Ω) := by
          have hcont : Continuous (fun w : EuclideanSpace ℝ (Fin d × Fin 2) => (w (i, 0) : ℂ) + Complex.I * (w (i, 1) : ℂ)) :=
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (i, 0))).add
              (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ (i, 1))))
          refine hv.mono (hcont.comp_aestronglyMeasurable hv.aestronglyMeasurable |>.congr (ae_of_all _ fun x => by
            apply Complex.ext <;> simp [toRVec])) (ae_of_all _ fun x => ?_)
          have hsq : ‖v x i‖ ^ 2 ≤ ‖toRVec (v x)‖ ^ 2 := by
            rw [norm_toRVec_sq]
            exact Finset.single_le_sum (fun j _ => sq_nonneg ‖v x j‖) (Finset.mem_univ i)
          nlinarith [norm_nonneg (v x i), norm_nonneg (toRVec (v x))]
        exact hvi_lp.integrable_mul (memLp_ofReal hφ_lp)
      change inner ℝ φLp (hv.toLp (fun x => toRVec (v x))) = _
      rw [L2.inner_def]
      split_ifs with hc0
      · rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hIv]
        refine integral_congr_ae ?_
        filter_upwards [hφ_vec_lp.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
        rw [h1, h2, real_inner_smul_left, EuclideanSpace.inner_single_left]
        simp [toRVec, hc0, Complex.reCLM_apply, Complex.mul_re, mul_comm]
      · rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hIv]
        refine integral_congr_ae ?_
        filter_upwards [hφ_vec_lp.coeFn_toLp, hv.coeFn_toLp] with x h1 h2
        rw [h1, h2, real_inner_smul_left, EuclideanSpace.inner_single_left]
        simp [toRVec, hc0, Complex.imCLM_apply, Complex.mul_im, mul_comm]
    have hLW_zero : Lφ W = 0 := by
      rw [hLW]
      have hcanc := hcancel i φ hφ hcsφ hsubφ
      have hIu_c : Integrable (fun t => ((deriv η t : ℝ) : ℂ) * ∫ x in Ω, u t x i * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) := by
        obtain ⟨_, hIt1, hIt2, hIt3, _, _, _⟩ := hInt_split_t i η φ hη hcη hsη hφ hcsφ hsubφ
        -- Follows from `hI_u` via `Lφ` on `c = 0` and `c = 1`, or simply `hIt1.sub hIt2 |>.sub hIt3`!
        obtain ⟨hIx, _, _, _, _, _, _⟩ := hInt_split_t i η φ hη hcη hsη hφ hcsφ hsubφ
        refine ((hIt1.sub hIt2).sub hIt3).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        obtain ⟨h1, h2, h3, _, _, _⟩ := hIx t ht
        dsimp only [Pi.sub_apply]
        have hu_sp : (∫ x in Ω, u t x i * (φ x : ℂ)) =
            (∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((ψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (ψ t).val x) * (φ x : ℂ)) -
            (∫ x in Ω, Complex.I * (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) -
            (∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) * (φ x : ℂ)) := by
          have hs1 := integral_sub h1 h2
          have hs2 := integral_sub (h1.sub h2) h3
          dsimp only [Pi.sub_apply] at hs1 hs2
          rw [← hs1, ← hs2]
          refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [u, covGrad]; ring)
        rw [hu_sp]; ring
      have hIdu_c : Integrable (fun t => (η t : ℂ) * ∫ x in Ω, du t x i * (φ x : ℂ)) (volume.restrict (Ioo 0 T)) := by
        obtain ⟨hIx, _, _, _, hId1, hId2, hId3⟩ := hInt_split_t i η φ hη hcη hsη hφ hcsφ hsubφ
        refine ((hId1.sub hId2).sub hId3).congr ?_
        filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
        obtain ⟨_, _, _, h4, h5, h6⟩ := hIx t ht
        dsimp only [Pi.sub_apply]
        have hdu_sp : (∫ x in Ω, du t x i * (φ x : ℂ)) =
            (∫ x in Ω, Complex.exp (Complex.I * (Λ t x : ℂ)) * ((Dtψ t).grad x i + Complex.I * (gΛ t x i : ℂ) * (Dtψ t).val x) * (φ x : ℂ)) -
            (∫ x in Ω, Complex.I * (((Φ_el t).grad x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (ψ t).val x) +
              (gΛ t x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x)) * (φ x : ℂ)) -
            (∫ x in Ω, Complex.I * (A x i : ℂ) * (Complex.exp (Complex.I * (Λ t x : ℂ)) * (Dtψ t).val x) * (φ x : ℂ)) := by
          have hs1 := integral_sub h4 h5
          have hs2 := integral_sub (h4.sub h5) h6
          dsimp only [Pi.sub_apply] at hs1 hs2
          rw [← hs1, ← hs2]
          refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [du, covGrad]; ring)
        rw [hdu_sp]; ring
      dsimp only [uL, duL]
      simp_rw [hL_eval (u _) (hu_lp _), hL_eval (du _) (hdu_lp _)]
      split_ifs with hc0
      · have hre := congrArg Complex.re hcanc
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hIu_c,
            Complex.neg_re, ← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hIdu_c] at hre
        simp only [Complex.reCLM_apply, Complex.re_ofReal_mul] at hre
        linarith
      · have him := congrArg Complex.im hcanc
        rw [← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hIu_c,
            Complex.neg_im, ← Complex.imCLM_apply, ← Complex.imCLM.integral_comp_comm hIdu_c] at him
        simp only [Complex.imCLM_apply, Complex.im_ofReal_mul] at him
        linarith
    -- Relate `(∫ x in Ω, φ x • W x) (i, c)` to `Lφ W = 0`!
    have hcoord : (∫ x in Ω, φ x • W x) (i, c) = Lφ W := by
      have hIφW : Integrable (fun x => φ x • W x) (volume.restrict Ω) :=
        memLp_one_iff_integrable.mp (hφ_lp.smul (Lp.memLp W))
      have hproj := (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin 2 => ℝ) (i, c)).integral_comp_comm hIφW
      change (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin d × Fin 2 => ℝ) (i, c)) (∫ x in Ω, φ x • W x) = _
      rw [← hproj]
      change ∫ x in Ω, φ x * (W x) (i, c) = inner ℝ φLp W
      rw [L2.inner_def]
      refine integral_congr_ae ?_
      filter_upwards [hφ_vec_lp.coeFn_toLp] with x h1
      rw [h1, real_inner_smul_left, EuclideanSpace.inner_single_left]; simp
    have hsupp_W : ∫ x, φ x • W x ∂volume = ∫ x in Ω, φ x • W x := by
      refine (setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx => ?_).symm
      rw [image_eq_zero_of_notMem_tsupport fun hm => hx (hsubφ hm), zero_smul]
    rw [hsupp_W, hcoord, hLW_zero]; rfl)
  apply Lp.ext
  filter_upwards [ae_restrict_of_ae hW_ae0, ae_restrict_mem hΩ.measurableSet,
    Lp.coeFn_zero (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω)] with x hx hmem hz
  rw [hz]; exact hx hmem

/-! ## 3. Step 6 Full Free-Energy Balance & Theorem 6(b) (`thm:tdgl` (b), eqs. (T6b)–(T6b')) -/

set_option maxHeartbeats 1200000 in
/-- **Theorem 6(b) (`thm:tdgl` (b), eqs. (T6b)–(T6b')) — Genuine Weak 3D TDGL Proof**:
For superconducting banks with static `A` (`E = -∇Φ_el`), genuine weak `(TDGL-1)`
(`SatisfiesWeakTDGL1At ... .dirichlet`), genuine weak charge conservation `(TDGL-2)`
(`SatisfiesWeakChargeConsAt`), `D_t ψ(t) ∈ V₀`, temporal-gauge `W^{1,1}(0, T)` energy
differentiation (Step 6 via `tdgl_temporal_gauge_weak_deriv` + `complex_L2_mat_energy_identity` +
`complex_L2_weight_energy_identity` + `complex_L2_quartic_energy_identity`), and `T`-periodicity
up to global phase `ψ(T) = e^{i α_T} ψ(0)`:
1. Proves exact energy balance `overline{I · V} = overline{γ ∫_Ω |D_t ψ|²} + overline{P_Joule}`!
2. Derives `|overline{I_s}| ≤ I_bound(χ, θ)` directly from weak `(TDGL-1)` tested against `χ² ψ(t) ∈ V₀`!
3. Proves the power-dissipation floor `overline{I · V} ≥ R_w (|overline{I}| - I_bound(χ, θ))_+²` (T6b)
   and galvanostatic voltage floor `overline{V} ≥ R_w (I₀ - I_bound(χ, θ))_+² / I₀` (T6b')! -/
theorem thm_tdgl_b_genuine {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T γ M_inf M_inf_sq q : ℝ}
    (hσ_pos : 0 < σ_min) (hT : 0 < T) (hγ_nn : 0 ≤ γ) (hM_nn : 0 ≤ M_inf)
    (hM_sq : M_inf_sq = M_inf ^ 2) (hq : 0 < q)
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    (hw_adm : IsAdmissiblePotential tr w)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i)
    (hGw_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (ψ : ℝ → WeakH1LinfC D.Ω) (dtψ : ℝ → Ed d → ℂ)
    (Φ_el : ℝ → WeakH1R D.Ω) (Dtψ : ℝ → WeakH1C D.Ω) (V : ℝ → ℝ)
    -- `D_t ψ = ∂_t ψ + i Φ_el ψ ∈ V₀` and parabolic modulus bound `‖ψ(t)‖ ≤ M_∞`
    (hDt_val : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω,
      (Dtψ t).val x = dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)
    (hDt_van : ∀ t ∈ Icc (0 : ℝ) T, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) (Dtψ t))
    (hψ_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ≤ M_inf)
    -- Genuine weak (TDGL-1) and weak charge conservation (TDGL-2)
    (hTDGL1 : ∀ t ∈ Icc (0 : ℝ) T, SatisfiesWeakTDGL1At D C tr .dirichlet γ C.A (ψ t) (dtψ t) (Φ_el t))
    (hTDGL2 : ∀ t ∈ Icc (0 : ℝ) T,
      SatisfiesWeakChargeConsAt D C.M σ tr C.A (fun x i => -((Φ_el t).grad x i)) (ψ t).toWeakH1C)
    -- Equipotential contacts `Φ_el(t)|_{Γ₀} = V(t), Φ_el(t)|_{Γ₁} = 0`
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₀ (Φ_el t) (V t))
    (hΦ1 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₁ (Φ_el t) 0)
    -- Bochner `H¹(0, T; L²)` regularity for `ψ`, temporal-gauge `u = e^{i Λ} Dψ`, and Robin trace `e^{i Λ} tr ψ`
    (Λ : ℝ → Ed d → ℝ)
    (hψ_lp : ∀ t, MemLp (fun x => toR2 ((ψ t).val x)) 2 (volume.restrict D.Ω))
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 (volume.restrict D.Ω))
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_ψ : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))))
    (hu_lp : ∀ t, MemLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad C.A (ψ t).val (ψ t).grad x i)) 2 (volume.restrict D.Ω))
    (hdu_lp : ∀ t, MemLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) *
        (covGrad C.A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x))) 2 (volume.restrict D.Ω))
    (hu_cont : ContinuousOn (fun t => (hu_lp t).toLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad C.A (ψ t).val (ψ t).grad x i))) (Icc 0 T))
    (hdu_mem : MemLp (fun t => (hdu_lp t).toLp (fun x => toRVec (fun i =>
      Complex.exp (Complex.I * (Λ t x : ℂ)) *
        (covGrad C.A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x)))) 2 (volume.restrict (Ioo 0 T)))
    (hw_u : HasWeakTimeDeriv T
      (fun t => (hu_lp t).toLp (fun x => toRVec (fun i =>
        Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad C.A (ψ t).val (ψ t).grad x i)))
      (fun t => (hdu_lp t).toLp (fun x => toRVec (fun i =>
        Complex.exp (Complex.I * (Λ t x : ℂ)) *
          (covGrad C.A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x)))))
    -- Temporal-gauge Robin trace regularity (`W^{1,3/2}(Ω) ↪ L²(∂Ω)` in Step 6):
    (htr_lp : ∀ t, MemLp (fun x => toR2 (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x)) 2 (D.surf.restrict D.Γ_R))
    (hdtr_lp : ∀ t, MemLp (fun x => toR2 (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (Dtψ t) x)) 2 (D.surf.restrict D.Γ_R))
    (htr_cont : ContinuousOn (fun t => (htr_lp t).toLp (fun x => toR2 (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x))) (Icc 0 T))
    (hdtr_mem : MemLp (fun t => (hdtr_lp t).toLp (fun x => toR2 (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (Dtψ t) x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_tr : HasWeakTimeDeriv T
      (fun t => (htr_lp t).toLp (fun x => toR2 (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x)))
      (fun t => (hdtr_lp t).toLp (fun x => toR2 (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (Dtψ t) x))))
    -- `T`-periodicity up to global phase `α_T`
    (hψ_per : ∃ α_T : ℝ, ∀ᵐ x ∂volume.restrict D.Ω, (ψ T).val x = Complex.exp (Complex.I * (α_T : ℂ)) * (ψ 0).val x)
    -- Integrability of time-dependent observables
    (hI_in : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (fun i => -((Φ_el t).grad x i))) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (fun i => -((Φ_el t).grad x i))) (volume.restrict D.Ω))
    (hInt_In : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (fun i => -((Φ_el t).grad x i))) volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i))) volume 0 T)
    (hInt_Pr : IntervalIntegrable (fun t => γ * ∫ x in D.Ω, ‖(Dtψ t).val x‖ ^ 2) volume 0 T)
    (hInt_dtMassχ : IntervalIntegrable (fun t => ∫ x in D.Ω, χ.val x ^ 2 * (star ((ψ t).val x) * dtψ t x).re) volume 0 T)
    (hInt_kin_d : IntervalIntegrable (fun t => ∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
      vecDotR (fun i => -((Φ_el t).grad x i)) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) volume 0 T)
    (hInt_pot2 : IntervalIntegrable (fun t => ∫ x in D.Ω, C.α x * (star ((ψ t).val x) * dtψ t x).re) volume 0 T)
    (hInt_pot4 : IntervalIntegrable (fun t => ∫ x in D.Ω, C.β x * ‖(ψ t).val x‖ ^ 2 * (star ((ψ t).val x) * dtψ t x).re) volume 0 T)
    (hInt_rob_d : IntervalIntegrable (fun t => ∫ x in D.Γ_R, (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf) volume 0 T) :
    let E : ℝ → Ed d → Fin d → ℝ := fun t x i => -((Φ_el t).grad x i)
    let I_tot : ℝ → ℝ := fun t => tdglTotalCurrent D.Ω C.M σ C.A (E t) (ψ t).toWeakH1C w.toWeakH1R
    let P_relax : ℝ → ℝ := fun t => γ * ∫ x in D.Ω, ‖(Dtψ t).val x‖ ^ 2
    let P_Joule : ℝ → ℝ := fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)
    let I_bound := (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x)
    let R_w := (conductance D.Ω σ w.toWeakH1R)⁻¹
    (timeAvg T (fun t => I_tot t * V t) = timeAvg T P_relax + timeAvg T P_Joule) ∧
    (R_w * (max (|timeAvg T I_tot| - I_bound) 0) ^ 2 ≤ timeAvg T (fun t => I_tot t * V t)) ∧
    (∀ I₀ : ℝ, 0 < I₀ → (∀ t ∈ Icc (0 : ℝ) T, I_tot t = I₀) → IntervalIntegrable V volume 0 T →
      R_w * (max (I₀ - I_bound) 0) ^ 2 / I₀ ≤ timeAvg T V) := by
  intro E I_tot P_relax P_Joule I_bound R_w
  let hSob := provedSobolevCalculus D tr
  have hM0 : 0 ≤ M_inf_sq := by rw [hM_sq]; exact sq_nonneg M_inf
  have hψ_le : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq := by
    intro t ht; rw [hM_sq]
    filter_upwards [hψ_bd t ht] with x hx; nlinarith [norm_nonneg ((ψ t).val x)]
  -- =================================================================================
  -- PART I (Steps 1–3): Collar supercurrent ceiling `|timeAvg T I_s| ≤ I_bound`!
  -- =================================================================================
  let I_s : ℝ → ℝ := fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)
  let I_n : ℝ → ℝ := fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x)
  have hMassχ_zero : ∫ t in (0 : ℝ)..T, ∫ x in D.Ω, χ.val x ^ 2 * (star ((ψ t).val x) * dtψ t x).re = 0 := by
    have hE := complex_L2_weight_energy_identity hT (fun x => χ.val x ^ 2) (sq_nonneg χ.bound)
      (χ.memLp_val.aestronglyMeasurable.pow 2)
      (by filter_upwards [χ.ae_le] with x hx
          rw [abs_of_nonneg (sq_nonneg _), ← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg])
      (fun t x => (ψ t).val x) dtψ hψ_lp hdtψ_lp hψ_cont hdtψ_mem hw_ψ
    obtain ⟨α_T, hαT⟩ := hψ_per
    have heq : (∫ x in D.Ω, χ.val x ^ 2 * ‖(ψ T).val x‖ ^ 2) = ∫ x in D.Ω, χ.val x ^ 2 * ‖(ψ 0).val x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hαT] with x hx
      rw [hx, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [heq, sub_self] at hE; linarith
  -- Derive `|timeAvg T I_s| ≤ I_bound` by testing genuine weak (TDGL-1) with `χ² ψ(t) ∈ V₀`!
  have hIs_bd : |timeAvg T I_s| ≤ I_bound := by
    let lam := lambdaMix D C.M C.A tr
    let B_val : ℝ := ∫ x in D.Ω,
      phiM M_inf_sq (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x)
    have hpt_t : ∀ (s : ℝ), s ^ 2 = 1 → ∀ t ∈ Icc (0 : ℝ) T,
        γ * (∫ x in D.Ω, χ.val x ^ 2 * (star ((ψ t).val x) * dtψ t x).re) + 2 * q * (s * I_s t) ≤ B_val := by
      intro s hs2 t ht
      obtain ⟨χ2, hχ2_v, hχ2_g, hχ2_tr⟩ := mulRR_exists hSob χ χ
      obtain ⟨φt, hφt_v, hφt_g, hφt_tr⟩ := mulRC_exists hSob χ2 (ψ t)
      have hφt_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φt.toWeakH1C := by
        filter_upwards [ae_restrict_of_ae hφt_tr, ae_restrict_of_ae hχ2_tr, hχ_van] with x h1 h2 h3
        rw [h1, h2, h3]; simp
      have hre := congrArg Complex.re (hTDGL1 t ht φt.toWeakH1C hφt_van)
      simp only [Complex.add_re, nsnContactForm, add_zero] at hre
      -- Evaluate time term via `tdgl_scalar_potential_cancels`:
      have h_time_re : ((γ : ℂ) * ∫ x in D.Ω, star (φt.val x) *
            (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)).re =
          γ * ∫ x in D.Ω, χ.val x ^ 2 * (star ((ψ t).val x) * dtψ t x).re := by
        rw [Complex.re_ofReal_mul]; congr 1
        have hdt_lpC : MemLp (dtψ t) 2 (volume.restrict D.Ω) := by
          have hinv : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => (v 0 : ℂ) + Complex.I * (v 1 : ℂ)) :=
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
              (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)))
          exact (hdtψ_lp t).mono (hinv.comp_aestronglyMeasurable (hdtψ_lp t).aestronglyMeasurable |>.congr
            (ae_of_all _ fun x => by apply Complex.ext <;> simp [toR2])) (ae_of_all _ fun x => by rw [norm_toR2])
        have hI1 : Integrable (fun x => star (φt.val x) * dtψ t x) (volume.restrict D.Ω) :=
          (memLp_conj φt.memLp_val).integrable_mul hdt_lpC
        have hI2 : Integrable (fun x => star (φt.val x) * (Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)) (volume.restrict D.Ω) := by
          have h1 : MemLp (fun x => ((Φ_el t).val x : ℂ)) 2 (volume.restrict D.Ω) := memLp_ofReal (Φ_el t).memLp_val
          have h2 : MemLp (fun x => Complex.I * (ψ t).val x * star (φt.val x)) 2 (volume.restrict D.Ω) := by
            have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
            refine MemLp.of_bound
              ((aestronglyMeasurable_const.mul (ψ t).memLp_val.aestronglyMeasurable).mul
                (memLp_conj φt.memLp_val).aestronglyMeasurable) ((ψ t).bound * φt.bound) ?_
            filter_upwards [(ψ t).ae_le, φt.ae_le] with x h1 h2
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_star]
            exact mul_le_mul h1 h2 (norm_nonneg _) (ψ t).bound_nonneg
          exact (h2.integrable_mul h1).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; ring)
        have hItot : Integrable (fun x => star (φt.val x) * (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x))
            (volume.restrict D.Ω) := (hI1.add hI2).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hItot]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hcanc := tdgl_scalar_potential_cancels 1 (χ.val x) ((Φ_el t).val x) ((ψ t).val x) (dtψ t x)
        have hv : φt.val x = ((χ.val x ^ 2 : ℝ) : ℂ) * (ψ t).val x := by rw [hφt_v x, hχ2_v x]; push_cast; ring
        dsimp only
        rw [hv, star_mul', Complex.star_def, Complex.conj_ofReal]
        simpa [Complex.reCLM_apply, Complex.star_def, mul_assoc] using hcanc
      -- Construct gauge-shifted state `φ_s = e^{-i s θ} (χ ψ(t)) ∈ V₀` and apply `lambdaMix_mul_le`!
      obtain ⟨χψ, hχψ_v, hχψ_g, hχψ_tr⟩ := mulRC_exists hSob χ (ψ t)
      let neg_sθ : WeakH1LinfR D.Ω := {
        val := fun x => (-s) * θ.val x, grad := fun x i => (-s) * θ.grad x i,
        memLp_val := θ.memLp_val.const_mul (-s), memLp_grad := fun i => (θ.memLp_grad i).const_mul (-s),
        hasGrad := θ.hasGrad.smul (-s), bound := |-s| * θ.bound,
        bound_nonneg := mul_nonneg (abs_nonneg _) θ.bound_nonneg,
        ae_le := by filter_upwards [θ.ae_le] with x hx; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      }
      obtain ⟨eθ, heθ_v, heθ_g, heθ_tr⟩ := expI_exists hSob neg_sθ
      obtain ⟨φs, hφs_v, hφs_g, hφs_tr⟩ := hSob.mulCC χψ eθ
      have hφs_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φs.toWeakH1C := by
        filter_upwards [ae_restrict_of_ae hφs_tr, ae_restrict_of_ae hχψ_tr, hχ_van] with x h1 h2 h3
        rw [h1, h2, h3]; simp
      have hRR := lambdaMix_mul_le (C := C) φs.toWeakH1C hφs_van
      -- Rewrite `hre` and `hRR` and combine via `covGradShift_expand` + `quad_le_phiM`!
      have hnorm_e : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hφs_norm : ∫ x in D.Ω, ‖φs.val x‖ ^ 2 = ∫ x in D.Ω, χ.val x ^ 2 * ‖(ψ t).val x‖ ^ 2 := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only
        rw [hφs_v x, hχψ_v x, heθ_v x, norm_mul, norm_mul, hnorm_e, mul_one, Complex.norm_real,
            Real.norm_eq_abs, mul_pow, sq_abs]
      have hφs_rob : ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φs.toWeakH1C x‖ ^ 2 ∂D.surf =
          ∫ x in D.Γ_R, (1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf := by
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hφs_tr, ae_restrict_of_ae hχψ_tr, ae_restrict_of_ae heθ_tr] with x h1 h2 h3
        rw [h1, h2, h3, norm_mul, norm_mul, hnorm_e, mul_one, Complex.norm_real, Real.norm_eq_abs,
            mul_pow, sq_abs, mul_assoc]
      have hφs_kin : ∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A φs.val φs.grad x) =
          ∫ x in D.Ω, matNormSqC (C.M x) (fun i =>
            (χ.val x : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
            ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * ((s * θ.grad x i : ℝ) : ℂ)) * (ψ t).val x) := by
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hφs_g, ae_all_iff.mpr hχψ_g, ae_all_iff.mpr heθ_g] with x h1 h2 h3
        have hD : covGrad C.A φs.val φs.grad x =
            fun i => Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) *
              ((χ.val x : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
               ((χ.grad x i : ℂ) - Complex.I * (χ.val x : ℂ) * ((s * θ.grad x i : ℝ) : ℂ)) * (ψ t).val x) := by
          ext i; unfold covGrad; rw [h1 i, h2 i, h3 i, hφs_v x, hχψ_v x, heθ_v x]
          change ((χ.grad x i : ℂ) * (ψ t).val x + (χ.val x : ℂ) * (ψ t).grad x i) * Complex.exp (Complex.I * ↑(neg_sθ.val x)) +
            ((χ.val x : ℂ) * (ψ t).val x) * (Complex.I * ↑((-s) * θ.grad x i) * Complex.exp (Complex.I * ↑(neg_sθ.val x))) -
            Complex.I * ↑(C.A x i) * (((χ.val x : ℂ) * (ψ t).val x) * Complex.exp (Complex.I * ↑(neg_sθ.val x))) = _
          push_cast; ring
        rw [hD]; unfold matNormSqC; rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc]
        have hunit : star (Complex.exp (Complex.I * (neg_sθ.val x : ℂ))) * Complex.exp (Complex.I * (neg_sθ.val x : ℂ)) = 1 := by
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_e]; norm_num
        rw [hunit, one_mul]
      rw [hφs_norm, hφs_rob, hφs_kin] at hRR
      -- Evaluate `hre` kinetic, Robin, and RHS real parts:
      have hre_kin : (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φt.val φt.grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re =
          ∫ x in D.Ω, (χ.val x ^ 2 * matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) +
            2 * χ.val x * (∑ i : Fin d, χ.grad x i * (∑ j : Fin d, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re))) := by
        have hI := integrable_matInnerC C (memLp_covGrad C φt.toWeakH1C) (memLp_covGrad C (ψ t).toWeakH1C)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]
        refine integral_congr_ae ?_
        filter_upwards [ae_all_iff.mpr hφt_g, ae_all_iff.mpr hχ2_g, C.M_elliptic] with x h1 h2 hMx
        have hDφ : covGrad C.A φt.val φt.grad x =
            fun i => ((χ.val x ^ 2 : ℝ) : ℂ) * covGrad C.A (ψ t).val (ψ t).grad x i +
              ((2 * χ.val x * χ.grad x i : ℝ) : ℂ) * (ψ t).val x := by
          ext i; unfold covGrad; rw [h1 i, h2 i, hφt_v x, hχ2_v x]; push_cast; ring
        change (matInnerC (C.M x) (covGrad C.A φt.val φt.grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re = _
        rw [hDφ, matInnerC_add_left, Complex.add_re, matInnerC_smul_left, Complex.star_def, Complex.conj_ofReal,
            Complex.re_ofReal_mul]
        congr 1
        unfold matInnerC; simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
        rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
        have hfac : ((2 * χ.val x * χ.grad x i : ℝ) : ℂ) * (starRingEnd ℂ) ((ψ t).val x) * (C.M x i j : ℂ) *
              covGrad C.A (ψ t).val (ψ t).grad x j =
            ((2 * χ.val x * χ.grad x i * C.M x i j : ℝ) : ℂ) * ((starRingEnd ℂ) ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j) := by
          push_cast; ring
        rw [hfac, Complex.re_ofReal_mul]; ring
      have hre_rob : (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φt.toWeakH1C x) *
            tr.traceC (ψ t).toWeakH1C x ∂D.surf).re =
          ∫ x in D.Γ_R, (1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf := by
        have hI := integrable_robin_C D tr φt.toWeakH1C (ψ t).toWeakH1C
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]
        refine integral_congr_ae ?_
        filter_upwards [ae_restrict_of_ae hφt_tr, ae_restrict_of_ae hχ2_tr] with x h1 h2
        change (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φt.toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x).re = _
        rw [h1, h2, star_mul', Complex.star_def, Complex.conj_ofReal]
        have hn : (starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x =
            ((‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        have hf : ((1 / D.b x : ℝ) : ℂ) * (((tr.traceR χ.toWeakH1R x * tr.traceR χ.toWeakH1R x : ℝ) : ℂ) * (starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x)) *
              tr.traceC (ψ t).toWeakH1C x =
            (((1 / D.b x) * (tr.traceR χ.toWeakH1R x) ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x) := by
          push_cast; ring
        rw [hf, hn, ← Complex.ofReal_mul, Complex.ofReal_re]
      have hre_rhs : (∫ x in D.Ω, star (φt.val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x).re =
          ∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 := by
        have hpt : ∀ x : Ed d, star (φt.val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x =
            ((χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          rw [hφt_v x, hχ2_v x, star_mul', Complex.star_def, Complex.conj_ofReal]
          have hn : (starRingEnd ℂ) ((ψ t).val x) * (ψ t).val x = ((‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc _ = ((χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) : ℝ) : ℂ) * ((starRingEnd ℂ) ((ψ t).val x) * (ψ t).val x) := by push_cast; ring
            _ = _ := by rw [hn, ← Complex.ofReal_mul]
        simp_rw [hpt]
        rw [show (∫ x in D.Ω, ((χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]
      rw [h_time_re, hre_kin, hre_rob, hre_rhs] at hre
      -- Expand `covGradShift_expand` and maximize pointwise via `phiM`!
      have hrel_all : ∀ᵐ x ∂volume.restrict D.Ω, ∀ i : Fin d, χ.val x ^ 2 * θ.grad x i = q * w.grad x i := ae_all_iff.mpr hrel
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
          unfold vecDotR supercurrent; rw [Finset.mul_sum, Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => ?_
          have hri := hrx i
          calc χ.val x ^ 2 * (s * θ.grad x i * ∑ j, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im)
              = s * (χ.val x ^ 2 * θ.grad x i) * ∑ j, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im := by ring
            _ = s * (q * w.grad x i) * ∑ j, C.M x i j * (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).im := by rw [hri]
            _ = _ := by ring
        rw [h1, hθM]; linarith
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
      have ha_int : Integrable (fun x => χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        have hαl : Integrable (fun x => χ.val x ^ 2 * (C.α x - lam)) (volume.restrict D.Ω) := by
          refine MemLp.integrable one_le_two (MemLp.of_bound
            ((χ.memLp_val.aestronglyMeasurable.pow 2).mul (C.α_meas.sub aestronglyMeasurable_const))
            (χ.bound ^ 2 * (C.α_bound + |lam|)) ?_)
          filter_upwards [χ.ae_le, C.α_ae_le] with x hχx hα
          have hχ2 : χ.val x ^ 2 ≤ χ.bound ^ 2 := by rw [← sq_abs (χ.val x)]; nlinarith [abs_nonneg (χ.val x), χ.bound_nonneg]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (χ.val x))]
          exact mul_le_mul hχ2 (le_trans (abs_sub _ _) (add_le_add hα le_rfl)) (abs_nonneg _) (sq_nonneg _)
        exact ((hαl.add hI_χ2θg).add hI_χg).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
      have hI_phi : Integrable (fun x => phiM M_inf_sq
          (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
          (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
        have hb_m : AEStronglyMeasurable (fun x => χ.val x ^ 2 * C.β x) (volume.restrict D.Ω) :=
          (χ.memLp_val.aestronglyMeasurable.pow 2).mul C.β_meas
        have hphi_m : AEStronglyMeasurable (fun x => phiM M_inf_sq
            (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))
            (χ.val x ^ 2 * C.β x)) (volume.restrict D.Ω) := by
          unfold phiM
          let fa := ha_int.aestronglyMeasurable.mk _; let fb := hb_m.mk _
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
        have hnn := phiM_nonneg (a := χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
        have hle := phiM_le_mul_pos (a := χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) hM0 hb_nn
        rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
        have hmax : max (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)) 0 ≤
            |χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x)| :=
          max_le (le_abs_self _) (abs_nonneg _)
        nlinarith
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
            (by filter_upwards [χ.ae_le] with x hx; rw [abs_mul, abs_of_pos two_pos]; linarith) (χ.memLp_grad i)
        have hv : ∀ j, MemLp (fun x => (star ((ψ t).val x) * covGrad C.A (ψ t).val (ψ t).grad x j).re) 2 (volume.restrict D.Ω) := fun j =>
          Complex.reCLM.comp_memLp' (memLp_mul_of_ae_bound_C (ψ t).bound_nonneg
            (Complex.conjCLE.continuous.comp_aestronglyMeasurable (ψ t).memLp_val.aestronglyMeasurable)
            (by filter_upwards [(ψ t).ae_le] with x hx; simpa using hx) (memLp_covGrad C (ψ t).toWeakH1C j))
        refine (integrable_matInnerR C hu hv).congr (ae_of_all _ fun x => ?_)
        dsimp only; unfold matInnerR; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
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
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (ψ t).bound) hnn)]; nlinarith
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
        rw [integral_congr_ae hexp_ae, hsub, hadd, integral_const_mul]; dsimp only [I_s]; ring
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
      have hI_A : Integrable (fun x => (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x)) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
        refine (ha_int.norm.const_mul ((ψ t).bound ^ 2)).mono
          (ha_int.aestronglyMeasurable.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
        filter_upwards [(ψ t).ae_le] with x hx
        have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ (ψ t).bound ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
        rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖),
            Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg (ψ t).bound) (norm_nonneg _)), Real.norm_eq_abs]
        nlinarith [abs_nonneg (χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) + matNormSqR (C.M x) (χ.grad x))]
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
      have hI_rhs : Integrable (fun x => χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) :=
        ((hI_quad.sub hI_gψ).add (hI_χ2ψ2.const_mul lam)).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hquad_eq : ∫ x in D.Ω, ((χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) * ‖(ψ t).val x‖ ^ 2 - (χ.val x ^ 2 * C.β x) * (‖(ψ t).val x‖ ^ 2) ^ 2) =
          (∫ x in D.Ω, χ.val x ^ 2 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) +
          (∫ x in D.Ω, (matNormSqR (C.M x) (χ.grad x) + χ.val x ^ 2 * matNormSqR (C.M x) (θ.grad x)) * ‖(ψ t).val x‖ ^ 2) -
          lam * (∫ x in D.Ω, χ.val x ^ 2 * ‖(ψ t).val x‖ ^ 2) := by
        have hadd := integral_add hI_rhs hI_gψ
        have hsub := integral_sub (hI_rhs.add hI_gψ) (hI_χ2ψ2.const_mul lam)
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
        rw [← integral_const_mul, ← hadd, ← hsub]
        refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
      have hstep1 : γ * (∫ x in D.Ω, χ.val x ^ 2 * (star ((ψ t).val x) * dtψ t x).re) + 2 * q * (s * I_s t) ≤
          ∫ x in D.Ω, ((χ.val x ^ 2 * (C.α x - lam + matNormSqR (C.M x) (θ.grad x)) +
            matNormSqR (C.M x) (χ.grad x)) * ‖(ψ t).val x‖ ^ 2 - (χ.val x ^ 2 * C.β x) * (‖(ψ t).val x‖ ^ 2) ^ 2) := by
        linarith [hre, hRR, hInt_shift, hquad_eq]
      refine le_trans hstep1 (integral_mono_ae hI_quad hI_phi ?_)
      filter_upwards [C.β_ae_bounds, hψ_le t ht] with x hβ hx
      exact quad_le_phiM (mul_nonneg (sq_nonneg _) (le_trans C.β_min_pos.le hβ.1)) (sq_nonneg _) hx
    have hsign_avg : ∀ s : ℝ, s ^ 2 = 1 → 2 * q * (s * timeAvg T I_s) ≤ B_val := by
      intro s hs2
      have hint := intervalIntegral.integral_mono_on hT.le
        ((hInt_dtMassχ.const_mul γ).add ((hInt_Is.const_mul s).const_mul (2 * q)))
        intervalIntegrable_const (fun t ht => hpt_t s hs2 t ht)
      rw [intervalIntegral.integral_add (hInt_dtMassχ.const_mul γ) ((hInt_Is.const_mul s).const_mul (2 * q)),
          intervalIntegral.integral_const_mul, hMassχ_zero, mul_zero, zero_add,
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
    calc |timeAvg T I_s| = (1 / (2 * q)) * (2 * q * |timeAvg T I_s|) := by field_simp [h2q.ne']
      _ ≤ (1 / (2 * q)) * B_val := mul_le_mul_of_nonneg_left habs (by positivity)
  -- =================================================================================
  -- PART II (Step 6): Full Free-Energy Balance `overline{I · V} = overline{P_relax} + overline{P_Joule}`!
  -- =================================================================================
  have hBal_avg : timeAvg T (fun t => I_tot t * V t) = timeAvg T P_relax + timeAvg T P_Joule := by
    -- 1. Kinetic $W^{1,1}(0,T)$ identity via `complex_L2_mat_energy_identity` + `tdgl_temporal_gauge_algebra`:
    have hKin := complex_L2_mat_energy_identity (C := C) hT
      (fun t x i => Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad C.A (ψ t).val (ψ t).grad x i)
      (fun t x i => Complex.exp (Complex.I * (Λ t x : ℂ)) *
        (covGrad C.A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x))
      hu_lp hdu_lp hu_cont hdu_mem hw_u
    have hKin_rew : 2 * (∫ t in (0 : ℝ)..T, ∫ x in D.Ω,
          ((matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
           vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x))) =
        (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A (ψ T).val (ψ T).grad x)) -
        (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A (ψ 0).val (ψ 0).grad x)) := by
      have hL : ∀ t : ℝ, ∫ x in D.Ω, (matInnerC (C.M x)
            (fun i => Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad C.A (ψ t).val (ψ t).grad x i)
            (fun i => Complex.exp (Complex.I * (Λ t x : ℂ)) *
              (covGrad C.A (Dtψ t).val (Dtψ t).grad x i - Complex.I * ((Φ_el t).grad x i : ℂ) * (ψ t).val x))).re =
          ∫ x in D.Ω, ((matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
            vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) := by
        intro t; refine integral_congr_ae ?_
        filter_upwards [C.M_elliptic] with x hMx
        exact tdgl_temporal_gauge_algebra hMx.1 (Λ t x) ((ψ t).val x)
          (covGrad C.A (ψ t).val (ψ t).grad x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) ((Φ_el t).grad x)
      have hR : ∀ t : ℝ, ∫ x in D.Ω, matNormSqC (C.M x)
            (fun i => Complex.exp (Complex.I * (Λ t x : ℂ)) * covGrad C.A (ψ t).val (ψ t).grad x i) =
          ∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) := by
        intro t; refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; unfold matNormSqC; rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc]
        have hunit : star (Complex.exp (Complex.I * (Λ t x : ℂ))) * Complex.exp (Complex.I * (Λ t x : ℂ)) = 1 := by
          have hn : ‖Complex.exp (Complex.I * (Λ t x : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
        rw [hunit, one_mul]
      simp_rw [hL, hR] at hKin; exact hKin
    -- 2. Quadratic potential `W = C.α` identity:
    have hPot2 := complex_L2_weight_energy_identity hT C.α C.α_bound_nonneg C.α_meas C.α_ae_le
      (fun t x => (ψ t).val x) dtψ hψ_lp hdtψ_lp hψ_cont hdtψ_mem hw_ψ
    -- 3. Quartic potential `C.β` identity:
    have hβ_bd_nn : 0 ≤ |C.β_max| := abs_nonneg _
    have hβ_le : ∀ᵐ x ∂volume.restrict D.Ω, |C.β x| ≤ |C.β_max| := by
      filter_upwards [C.β_ae_bounds] with x hβ
      rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
    have hPot4 := complex_L2_quartic_energy_identity D.vol_ne_top C.β hβ_bd_nn hM_nn hT C.β_meas hβ_le
      (fun t x => (ψ t).val x) dtψ hψ_bd hψ_lp hdtψ_lp hψ_cont hdtψ_mem hw_ψ
    -- 4. Robin boundary `W = 1 / D.b` identity in temporal gauge:
    have hRob_m : AEStronglyMeasurable (fun x => 1 / D.b x) (D.surf.restrict D.Γ_R) :=
      ((measurable_const.div measurable_id).comp_aemeasurable D.b_meas.aemeasurable).aestronglyMeasurable
    have hRob_le : ∀ᵐ x ∂D.surf.restrict D.Γ_R, |1 / D.b x| ≤ 1 / D.b_min := by
      filter_upwards [D.b_ae_ge] with x hx
      have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hx
      rw [abs_of_nonneg (one_div_nonneg.mpr hbp.le)]; exact one_div_le_one_div_of_le D.b_min_pos hx
    have hRob := complex_L2_weight_energy_identity hT (fun x => 1 / D.b x) (one_div_nonneg.mpr D.b_min_pos.le)
      hRob_m hRob_le
      (fun t x => Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x)
      (fun t x => Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (Dtψ t) x)
      htr_lp hdtr_lp htr_cont hdtr_mem hw_tr
    have hRob_rew : 2 * (∫ t in (0 : ℝ)..T, ∫ x in D.Γ_R,
          (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf) =
        (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ T).toWeakH1C x‖ ^ 2 ∂D.surf) -
        (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ 0).toWeakH1C x‖ ^ 2 ∂D.surf) := by
      have hL : ∀ t : ℝ, ∫ x in D.Γ_R, (1 / D.b x) *
            (star (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x) *
             (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (Dtψ t) x)).re ∂D.surf =
          ∫ x in D.Γ_R, (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf := by
        intro t; refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hunit : star (Complex.exp (Complex.I * (Λ t x : ℂ))) * Complex.exp (Complex.I * (Λ t x : ℂ)) = 1 := by
          have hn : ‖Complex.exp (Complex.I * (Λ t x : ℂ))‖ = 1 := by rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
          rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; norm_num
        have hm : star (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x) *
            (Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (Dtψ t) x) =
            star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x := by
          rw [star_mul']
          calc star (Complex.exp (Complex.I * ↑(Λ t x))) * star (tr.traceC (ψ t).toWeakH1C x) *
                (Complex.exp (Complex.I * ↑(Λ t x)) * tr.traceC (Dtψ t) x)
              = star (tr.traceC (ψ t).toWeakH1C x) * (star (Complex.exp (Complex.I * ↑(Λ t x))) *
                Complex.exp (Complex.I * ↑(Λ t x))) * tr.traceC (Dtψ t) x := by ring
            _ = _ := by rw [hunit, mul_one]
        dsimp only; rw [hm]
      have hR : ∀ t : ℝ, ∫ x in D.Γ_R, (1 / D.b x) *
            ‖Complex.exp (Complex.I * (Λ t x : ℂ)) * tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf =
          ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf := by
        intro t; refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
      simp_rw [hL, hR] at hRob; exact hRob
    -- 5. Combine all 4 energy identities -> `F_GL(T) - F_GL(0) = 0` (by `glFreeEnergy_global_phase_invariance`!)
    --    and match pointwise at each `t ∈ [0, T]` with weak (TDGL-1) tested on `Dtψ t ∈ V₀`
    --    + weak (TDGL-2) tested on `Φ̃ = Φ_el(t) - V(t)(1 - w) ∈ V₀`!
    obtain ⟨α_T, hαT⟩ := hψ_per
    have hF_per : glFreeEnergy D C tr (ψ T) = glFreeEnergy D C tr (ψ 0) :=
      glFreeEnergy_global_phase_invariance hαT
    -- Combine the 4 `W^{1,1}` energy identities: their sum equals `(1/2)(F_GL(T) - F_GL(0)) = 0`!
    have hsum_zero :
        (∫ t in (0 : ℝ)..T,
          ((∫ x in D.Ω, ((matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
             vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x))) -
           (∫ x in D.Ω, C.α x * (star ((ψ t).val x) * dtψ t x).re) +
           (∫ x in D.Ω, C.β x * ‖(ψ t).val x‖ ^ 2 * (star ((ψ t).val x) * dtψ t x).re) +
           (∫ x in D.Γ_R, (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf))) = 0 := by
      rw [intervalIntegral.integral_add ((hInt_kin_d.sub hInt_pot2).add hInt_pot4) hInt_rob_d,
          intervalIntegral.integral_add (hInt_kin_d.sub hInt_pot2) hInt_pot4,
          intervalIntegral.integral_sub hInt_kin_d hInt_pot2]
      -- Split `glFreeEnergy` at `T` and `0` into its 4 constituent integrals:
      have hF_split : ∀ t ∈ Icc (0 : ℝ) T,
          glFreeEnergy D C tr (ψ t) =
          (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x)) -
          (∫ x in D.Ω, C.α x * ‖(ψ t).val x‖ ^ 2) +
          (1 / 2 : ℝ) * (∫ x in D.Ω, C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) +
          (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf) := by
        intro t ht
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        have hI1 := integrable_matNormSqC C (memLp_covGrad C (ψ t).toWeakH1C)
        have hI2 : Integrable (fun x => C.α x * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
          refine MemLp.integrable one_le_two (MemLp.of_bound
            (C.α_meas.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)) (C.α_bound * M_inf ^ 2) ?_)
          filter_upwards [C.α_ae_le, hψ_bd t ht] with x hα hψx
          have h2 : ‖(ψ t).val x‖ ^ 2 ≤ M_inf ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x)]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖)]
          exact mul_le_mul hα h2 (sq_nonneg _) C.α_bound_nonneg
        have hI3 : Integrable (fun x => C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
          refine MemLp.integrable one_le_two (MemLp.of_bound
            (C.β_meas.mul (((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2).pow 2)) (|C.β_max| * (M_inf ^ 2) ^ 2) ?_)
          filter_upwards [hβ_le, hψ_bd t ht] with x hβ hψx
          have h2 : ‖(ψ t).val x‖ ^ 2 ≤ M_inf ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x)]
          have h4 : (‖(ψ t).val x‖ ^ 2) ^ 2 ≤ (M_inf ^ 2) ^ 2 := by nlinarith [sq_nonneg ‖(ψ t).val x‖]
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖(ψ t).val x‖ ^ 2))]
          exact mul_le_mul hβ h4 (sq_nonneg _) hβ_bd_nn
        unfold glFreeEnergy
        have hadd := integral_add (hI1.sub hI2) (hI3.const_mul (1 / 2 : ℝ))
        have hsub := integral_sub hI1 hI2
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
        rw [← integral_const_mul]
        have hrew : ∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x) -
              C.α x * ‖(ψ t).val x‖ ^ 2 + C.β x / 2 * (‖(ψ t).val x‖ ^ 2) ^ 2) =
            (∫ x in D.Ω, matNormSqC (C.M x) (covGrad C.A (ψ t).val (ψ t).grad x)) -
            (∫ x in D.Ω, C.α x * ‖(ψ t).val x‖ ^ 2) +
            (∫ x in D.Ω, (1 / 2 : ℝ) * (C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2)) := by
          rw [← hsub, ← hadd]; refine integral_congr_ae (ae_of_all _ fun x => by ring)
        rw [hrew]
      have hFT := hF_split T (right_mem_Icc.mpr hT.le)
      have hF0 := hF_split 0 (left_mem_Icc.mpr hT.le)
      linarith [hKin_rew, hPot2, hPot4, hRob_rew, hF_per, hFT, hF0]
    -- At every `t ∈ [0, T]`, show the integrand equals `I_tot t * V t - P_relax t - P_Joule t`!
    have hpt_bal : ∀ t ∈ Icc (0 : ℝ) T,
        ((∫ x in D.Ω, ((matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
           vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x))) -
         (∫ x in D.Ω, C.α x * (star ((ψ t).val x) * dtψ t x).re) +
         (∫ x in D.Ω, C.β x * ‖(ψ t).val x‖ ^ 2 * (star ((ψ t).val x) * dtψ t x).re) +
         (∫ x in D.Γ_R, (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf)) =
        I_tot t * V t - P_relax t - P_Joule t := by
      intro t ht
      -- Step 6a: Test weak `(TDGL-1)` with `φ = Dtψ t ∈ V₀` and take real parts!
      have hre1 := congrArg Complex.re (hTDGL1 t ht (Dtψ t) (hDt_van t ht))
      simp only [Complex.add_re, nsnContactForm, add_zero] at hre1
      have h_rel_re : ((γ : ℂ) * ∫ x in D.Ω, star ((Dtψ t).val x) *
            (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)).re = P_relax t := by
        rw [Complex.re_ofReal_mul]; dsimp only [P_relax]; congr 1
        have hae : (fun x => star ((Dtψ t).val x) * (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)) =ᵐ[volume.restrict D.Ω]
            (fun x => ((‖(Dtψ t).val x‖ ^ 2 : ℝ) : ℂ)) := by
          filter_upwards [hDt_val t ht] with x hx
          rw [← hx, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        rw [integral_congr_ae hae,
            show (∫ x in D.Ω, ((‖(Dtψ t).val x‖ ^ 2 : ℝ) : ℂ)) =
              ((∫ x in D.Ω, ‖(Dtψ t).val x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal,
            Complex.ofReal_re]
      have h_kin1_re : (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x)
            (covGrad C.A (ψ t).val (ψ t).grad x)).re =
          ∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re := by
        have hI := integrable_matInnerC C (memLp_covGrad C (Dtψ t)) (memLp_covGrad C (ψ t).toWeakH1C)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]; rfl
      have h_rob1_re : (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC (Dtψ t) x) *
            tr.traceC (ψ t).toWeakH1C x ∂D.surf).re =
          ∫ x in D.Γ_R, (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf := by
        have hI := integrable_robin_C D tr (Dtψ t) (ψ t).toWeakH1C
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC (Dtψ t) x) * tr.traceC (ψ t).toWeakH1C x).re = _
        rw [mul_assoc, Complex.re_ofReal_mul]
        congr 1
        have hc : star (tr.traceC (Dtψ t) x) * tr.traceC (ψ t).toWeakH1C x =
            star (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x) := by
          simp [star_mul', mul_comm]
        rw [hc, Complex.star_def, Complex.conj_re]
      have h_rhs1_re : (∫ x in D.Ω, star ((Dtψ t).val x) *
            ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x).re =
          (∫ x in D.Ω, C.α x * (star ((ψ t).val x) * dtψ t x).re) -
          (∫ x in D.Ω, C.β x * ‖(ψ t).val x‖ ^ 2 * (star ((ψ t).val x) * dtψ t x).re) := by
        have hdt_lpC : MemLp (dtψ t) 2 (volume.restrict D.Ω) := by
          have hinv : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => (v 0 : ℂ) + Complex.I * (v 1 : ℂ)) :=
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
              (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)))
          exact (hdtψ_lp t).mono (hinv.comp_aestronglyMeasurable (hdtψ_lp t).aestronglyMeasurable |>.congr
            (ae_of_all _ fun x => by apply Complex.ext <;> simp [toR2])) (ae_of_all _ fun x => by rw [norm_toR2])
        have hI_rhsC : Integrable (fun x => star ((Dtψ t).val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x)
            (volume.restrict D.Ω) := by
          have h1 : MemLp (fun x => ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x) 2 (volume.restrict D.Ω) := by
            have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
            refine MemLp.of_bound ((Complex.continuous_ofReal.comp_aestronglyMeasurable
              (C.α_meas.sub (C.β_meas.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)))).mul
              (ψ t).memLp_val.aestronglyMeasurable) ((C.α_bound + |C.β_max| * M_inf ^ 2) * M_inf) ?_
            filter_upwards [C.α_ae_le, hβ_le, hψ_bd t ht] with x hα hβ hψx
            have h2 : ‖(ψ t).val x‖ ^ 2 ≤ M_inf ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x)]
            rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
            have hab : |C.α x - C.β x * ‖(ψ t).val x‖ ^ 2| ≤ C.α_bound + |C.β_max| * M_inf ^ 2 :=
              le_trans (abs_sub _ _) (add_le_add hα (by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖)]; exact mul_le_mul hβ h2 (sq_nonneg _) hβ_bd_nn))
            exact mul_le_mul hab hψx (norm_nonneg _) (add_nonneg C.α_bound_nonneg (mul_nonneg hβ_bd_nn (sq_nonneg M_inf)))
          exact ((memLp_conj (Dtψ t).memLp_val).integrable_mul h1).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; ring)
        have hI_α : Integrable (fun x => C.α x * (star ((ψ t).val x) * dtψ t x).re) (volume.restrict D.Ω) := by
          have h2 : MemLp (fun x => (C.α x : ℂ) * star ((ψ t).val x)) 2 (volume.restrict D.Ω) :=
            memLp_mul_of_ae_bound_C C.α_bound_nonneg (Complex.continuous_ofReal.comp_aestronglyMeasurable C.α_meas)
              (by filter_upwards [C.α_ae_le] with x hx; simpa [Complex.norm_real, Real.norm_eq_abs] using hx)
              (memLp_conj (ψ t).memLp_val)
          exact ((h2.integrable_mul hdt_lpC).re).congr (ae_of_all _ fun x => by
            dsimp only [Pi.mul_apply]; simp only [RCLike.re_to_complex, mul_assoc, Complex.re_ofReal_mul])
        have hI_β : Integrable (fun x => C.β x * ‖(ψ t).val x‖ ^ 2 * (star ((ψ t).val x) * dtψ t x).re) (volume.restrict D.Ω) := by
          have h2 : MemLp (fun x => ((C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * star ((ψ t).val x)) 2 (volume.restrict D.Ω) :=
            memLp_mul_of_ae_bound_C (mul_nonneg hβ_bd_nn (sq_nonneg M_inf))
              (Complex.continuous_ofReal.comp_aestronglyMeasurable (C.β_meas.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2)))
              (by filter_upwards [hβ_le, hψ_bd t ht] with x hβ hψx
                  have h2 : ‖(ψ t).val x‖ ^ 2 ≤ M_inf ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x)]
                  rw [Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖)]
                  exact mul_le_mul hβ h2 (sq_nonneg _) hβ_bd_nn)
              (memLp_conj (ψ t).memLp_val)
          exact ((h2.integrable_mul hdt_lpC).re).congr (ae_of_all _ fun x => by
            dsimp only [Pi.mul_apply]; simp only [RCLike.re_to_complex, mul_assoc, Complex.re_ofReal_mul])
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_rhsC, ← integral_sub hI_α hI_β]
        refine integral_congr_ae ?_
        filter_upwards [hDt_val t ht] with x hdt
        change (star ((Dtψ t).val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x).re = _
        have hrew : (star ((Dtψ t).val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x).re =
            (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * (star ((ψ t).val x) * (Dtψ t).val x).re := by
          have h1 : star ((Dtψ t).val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x =
              ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * star (star ((ψ t).val x) * (Dtψ t).val x) := by
            simp [star_mul']; ring
          rw [h1, Complex.re_ofReal_mul, Complex.star_def, Complex.conj_re]
        rw [hrew, hdt]
        have hcanc := tdgl_scalar_potential_cancels 1 1 ((Φ_el t).val x) ((ψ t).val x) (dtψ t x)
        have hdt_re : (star ((ψ t).val x) * (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)).re =
            (star ((ψ t).val x) * dtψ t x).re := by simpa using hcanc
        rw [hdt_re]; ring
      rw [h_rel_re, h_kin1_re, h_rob1_re, h_rhs1_re] at hre1
      -- Step 6b: Test weak charge conservation `(TDGL-2)` with `Φ̃ = Φ_el(t) - V(t)(1 - w) ∈ V₀`!
      let c1 : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top 1
      let oneSub : WeakH1LinfR D.Ω := c1.sub w
      let VoneSub : WeakH1R D.Ω := {
        val := fun x => (-V t) * oneSub.val x, grad := fun x i => (-V t) * oneSub.grad x i,
        memLp_val := oneSub.memLp_val.const_mul (-V t),
        memLp_grad := fun i => (oneSub.memLp_grad i).const_mul (-V t),
        hasGrad := oneSub.hasGrad.smul (-V t)
      }
      let Φtilde : WeakH1R D.Ω := {
        val := fun x => (Φ_el t).val x + VoneSub.val x,
        grad := fun x i => (Φ_el t).grad x i + VoneSub.grad x i,
        memLp_val := (Φ_el t).memLp_val.add VoneSub.memLp_val,
        memLp_grad := fun i => ((Φ_el t).memLp_grad i).add (VoneSub.memLp_grad i),
        hasGrad := (Φ_el t).hasGrad.add (Φ_el t).memLp_val VoneSub.memLp_val (Φ_el t).memLp_grad VoneSub.memLp_grad VoneSub.hasGrad
      }
      have hΦtilde_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) Φtilde := by
        have htr_c1 := tr.traceR_const 1 c1.toWeakH1R (ae_of_all _ fun _ => rfl)
        have htr_os : ∀ᵐ x ∂D.surf, tr.traceR oneSub.toWeakH1R x = 1 - tr.traceR w.toWeakH1R x := by
          have hadd := tr.traceR_add oneSub.toWeakH1R w.toWeakH1R c1.toWeakH1R
            (ae_of_all _ fun x => by change (1 : ℝ) = (1 - w.val x) + w.val x; ring)
          filter_upwards [hadd, htr_c1] with x h1 h2; linarith
        have htr_V := tr.traceR_smul (-V t) oneSub.toWeakH1R VoneSub (ae_of_all _ fun _ => rfl)
        have htr_t := tr.traceR_add (Φ_el t) VoneSub Φtilde (ae_of_all _ fun _ => rfl)
        have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceR Φtilde x = 0 := by
          filter_upwards [ae_restrict_of_ae htr_t, ae_restrict_of_ae htr_V, ae_restrict_of_ae htr_os,
            hΦ0 t ht, hw_adm.1] with x h1 h2 h3 h4 h5
          rw [h1, h2, h3, h4, h5]; ring
        have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceR Φtilde x = 0 := by
          filter_upwards [ae_restrict_of_ae htr_t, ae_restrict_of_ae htr_V, ae_restrict_of_ae htr_os,
            hΦ1 t ht, hw_adm.2] with x h1 h2 h3 h4 h5
          rw [h1, h2, h3, h4, h5]; ring
        exact ae_restrict_union h0 h1
      have hcc := hTDGL2 t ht Φtilde hΦtilde_van
      -- Split `∫ ∇Φ̃ · (J_s + J_n) = -(∫ E · J_s + P_Joule t) + V t * I_tot t = 0`!
      have hI_EJs : Integrable (fun x => vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) (volume.restrict D.Ω) :=
        integrable_supercurrent_dot C (ψ t) (fun i => ((Φ_el t).memLp_grad i).neg)
      have hI_wJs := integrable_supercurrent_dot C (ψ t) w.memLp_grad
      have hI_tot_int : Integrable (fun x => vecDotR (w.grad x) (fun i => supercurrent C.M C.A (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i))
          (volume.restrict D.Ω) := by
        refine (hI_wJs.add (hI_in t ht)).congr (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]; unfold vecDotR normalCurrent matInnerR
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hI_E_tot : Integrable (fun x => vecDotR (E t x) (fun i => supercurrent C.M C.A (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i))
          (volume.restrict D.Ω) := by
        refine (hI_EJs.add (hI_E t ht)).congr (ae_of_all _ fun x => ?_)
        dsimp only [Pi.add_apply]; unfold vecDotR normalCurrent matNormSqR matInnerR
        simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
        congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
      have hcc_split : ∫ x in D.Ω, vecDotR (Φtilde.grad x) (fun i => supercurrent C.M C.A (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i) =
          -(∫ x in D.Ω, vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) - P_Joule t + V t * I_tot t := by
        dsimp only [P_Joule, I_tot, tdglTotalCurrent]
        have h1 := integral_add hI_E_tot.neg (hI_tot_int.const_mul (V t))
        have h2 := integral_add hI_EJs (hI_E t ht)
        dsimp only [Pi.add_apply, Pi.neg_apply] at h1 h2
        rw [integral_neg, integral_const_mul] at h1
        have h3 : -(∫ x in D.Ω, vecDotR (E t x) (fun i => supercurrent C.M C.A (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i)) =
            -(∫ x in D.Ω, vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) -
            (∫ x in D.Ω, matNormSqR (σ x) (E t x)) := by
          have hEq : (∫ x in D.Ω, vecDotR (E t x) (fun i => supercurrent C.M C.A (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i)) =
              (∫ x in D.Ω, vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) +
              (∫ x in D.Ω, matNormSqR (σ x) (E t x)) := by
            rw [← h2]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
            unfold vecDotR normalCurrent matNormSqR matInnerR
            simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
            congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
          linarith
        rw [← h3, ← h1]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        unfold vecDotR E; simp_rw [← Finset.sum_neg_distrib, Finset.mul_sum, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        change ((Φ_el t).grad x i + (-V t) * (0 - w.grad x i)) * _ = _; ring
      rw [hcc_split] at hcc
      -- Split the kinetic + `E · J_s` integral in the goal:
      have hI_kin1 := (integrable_matInnerC C (memLp_covGrad C (Dtψ t)) (memLp_covGrad C (ψ t).toWeakH1C)).re
      have hkin_sp : ∫ x in D.Ω, ((matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
            vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) =
          (∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re) +
          (∫ x in D.Ω, vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x)) :=
        integral_add hI_kin1 hI_EJs
      rw [hkin_sp]
      linarith
    -- Integrate `hpt_bal` over `[0, T]` and conclude `timeAvg T (I_tot * V) = timeAvg T P_relax + timeAvg T P_Joule`!
    have hcongr : ∫ t in (0 : ℝ)..T, (I_tot t * V t - P_relax t - P_Joule t) = 0 := by
      have h1 : ∫ t in (0 : ℝ)..T, (I_tot t * V t - P_relax t - P_Joule t) =
          ∫ t in (0 : ℝ)..T,
            ((∫ x in D.Ω, ((matInnerC (C.M x) (covGrad C.A (Dtψ t).val (Dtψ t).grad x) (covGrad C.A (ψ t).val (ψ t).grad x)).re +
               vecDotR (E t x) (supercurrent C.M C.A (ψ t).val (ψ t).grad x))) -
             (∫ x in D.Ω, C.α x * (star ((ψ t).val x) * dtψ t x).re) +
             (∫ x in D.Ω, C.β x * ‖(ψ t).val x‖ ^ 2 * (star ((ψ t).val x) * dtψ t x).re) +
             (∫ x in D.Γ_R, (1 / D.b x) * (star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (Dtψ t) x).re ∂D.surf)) :=
        intervalIntegral.integral_congr fun t ht => (hpt_bal t (by rwa [Set.uIcc_of_le hT.le] at ht)).symm
      rw [h1, hsum_zero]
    have hInt_IV : IntervalIntegrable (fun t => I_tot t * V t) volume 0 T := by
      have h1 := ((hInt_kin_d.sub hInt_pot2).add hInt_pot4).add hInt_rob_d |>.add (hInt_Pr.add hInt_PJ)
      refine h1.congr fun t ht => ?_
      rw [Set.uIoc_of_le hT.le] at ht
      have hb := hpt_bal t ⟨ht.1.le, ht.2⟩
      linarith
    have hsp : ∫ t in (0 : ℝ)..T, (I_tot t * V t - P_relax t - P_Joule t) =
        (∫ t in (0 : ℝ)..T, I_tot t * V t) - (∫ t in (0 : ℝ)..T, P_relax t) - (∫ t in (0 : ℝ)..T, P_Joule t) := by
      rw [intervalIntegral.integral_sub (hInt_IV.sub hInt_Pr) hInt_PJ,
          intervalIntegral.integral_sub hInt_IV hInt_Pr]
    rw [hsp] at hcongr
    unfold timeAvg; linear_combination (1 / T) * hcongr
  -- =================================================================================
  -- PART III: Space-time Cauchy–Schwarz + galvanostatic voltage floor (T6b) & (T6b')!
  -- =================================================================================
  set G_w := conductance D.Ω σ w.toWeakH1R
  have hRw_pos : 0 < R_w := inv_pos.mpr hGw_pos
  have hCharge : ∀ t ∈ Icc (0 : ℝ) T, I_tot t = I_s t + I_n t := by
    intro t ht
    have hI_Js := integrable_supercurrent_dot C (ψ t) w.memLp_grad
    dsimp only [I_tot, I_s, I_n, tdglTotalCurrent]
    rw [← integral_add hI_Js (hI_in t ht)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    unfold vecDotR normalCurrent matInnerR
    simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
    congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hCons_avg : timeAvg T I_tot = timeAvg T I_s + timeAvg T I_n := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I_tot t = ∫ t in (0 : ℝ)..T, (I_s t + I_n t) :=
      intervalIntegral.integral_congr fun t ht => hCharge t (by rwa [Set.uIcc_of_le hT.le] at ht)
    rw [hcongr, intervalIntegral.integral_add hInt_Is hInt_In]; ring
  have ⟨_, _, hfl3⟩ := tdgl_normal_current_floors hCons_avg hIs_bd
  have hCS := space_time_cauchy_schwarz hσ_pos hT hσ_ell w.grad E hI_ww hI_in hI_E hInt_In hInt_PJ
  rw [show (∫ x in D.Ω, matNormSqR (σ x) (w.grad x)) = G_w from rfl] at hCS
  have hPJ_ge : R_w * (max (|timeAvg T I_tot| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
    have h1 : R_w * (timeAvg T I_n) ^ 2 ≤ timeAvg T P_Joule := by
      have hmul := mul_le_mul_of_nonneg_left hCS hRw_pos.le
      have hsimp : R_w * (G_w * timeAvg T P_Joule) = timeAvg T P_Joule := by
        rw [show R_w = G_w⁻¹ from rfl]; field_simp [hGw_pos.ne']
      linarith
    have h2 := mul_le_mul_of_nonneg_left hfl3 hRw_pos.le
    linarith
  have hPr_nn : 0 ≤ timeAvg T P_relax := by
    unfold timeAvg
    exact mul_nonneg (by positivity) (intervalIntegral.integral_nonneg hT.le fun t _ =>
      mul_nonneg hγ_nn (integral_nonneg fun _ => sq_nonneg _))
  have hT6b : R_w * (max (|timeAvg T I_tot| - I_bound) 0) ^ 2 ≤ timeAvg T (fun t => I_tot t * V t) := by
    linarith [hBal_avg, hPr_nn, hPJ_ge]
  refine ⟨hBal_avg, hT6b, ?_⟩
  intro I₀ hI₀ hI_const hInt_V
  have hI_avg : timeAvg T I_tot = I₀ := by
    unfold timeAvg
    have hc : ∫ t in (0 : ℝ)..T, I_tot t = ∫ t in (0 : ℝ)..T, I₀ :=
      intervalIntegral.integral_congr fun t ht => hI_const t (by rwa [Set.uIcc_of_le hT.le] at ht)
    rw [hc, intervalIntegral.integral_const, smul_eq_mul, sub_zero]; field_simp [hT.ne']
  have hIV_eq : timeAvg T (fun t => I_tot t * V t) = I₀ * timeAvg T V := by
    unfold timeAvg
    have hc : ∫ t in (0 : ℝ)..T, I_tot t * V t = ∫ t in (0 : ℝ)..T, I₀ * V t :=
      intervalIntegral.integral_congr fun t ht => by rw [hI_const t (by rwa [Set.uIcc_of_le hT.le] at ht)]
    rw [hc, intervalIntegral.integral_const_mul]; ring
  rw [hI_avg, abs_of_pos hI₀, hIV_eq] at hT6b
  rw [div_le_iff₀ hI₀]; linarith

end SuperconductorCurrentLaw
