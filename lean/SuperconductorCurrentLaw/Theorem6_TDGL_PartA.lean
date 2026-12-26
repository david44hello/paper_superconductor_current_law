-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem6_Hilbert
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 6(a): Genuine 3D Weak TDGL NSN Voltage and Joule-Dissipation Floors (`thm:tdgl` (a))

Proves Theorem 6(a) (eq. (T6a)) directly from the genuine weak 3D gauge-invariant TDGL system
(`SatisfiesWeakTDGL1At`, `SatisfiesWeakChargeConsAt`), Bochner `H¹(0, T; L²)` weak time
derivatives (`HasWeakTimeDeriv` for `ψ` and `A`), `T`-periodicity up to global phase
`ψ(T) = e^{i α_T} ψ(0)` and `A(T) = A(0)`, and the proved bulk Sobolev calculus
(`provedSobolevCalculus D tr` via `TauCeti.W1p`):
- Zero assumed `hTDGL` mass identity (derived by testing `SatisfiesWeakTDGL1At` with `ψ(t)` and
  canceling `Φ_el` via `tdgl_scalar_potential_cancels` + `complex_L2_weight_energy_identity`).
- Zero assumed `hRR` (derived from the genuine `sInf` definitions `lambdaNSN` and `lambdaNSNInf`
  on the phase-shifted test state `e^{-i s q w} ψ(t)`).
- Zero assumed `HasDerivAt Mass` or `HasDerivAt F_A` (derived via `WeakTime` Bochner FTC).
- Infimal supercurrent ceiling `tdglNSNBound` over all `q > 0` (`sInf`).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. NSN Rayleigh–Ritz Lower Bounds (`lambdaNSN` & `lambdaNSNInf`) -/

theorem nsnContactEnergy_nonneg {d : ℕ} (D : GLDomain d) (tr : TraceOp D)
    (bc : NSNContactBC D) (φ : WeakH1C D.Ω) :
    0 ≤ nsnContactEnergy D tr bc φ := by
  cases bc with
  | dirichlet => exact le_rfl
  | robin b_c b_c_min hb_pos _ hb_ge =>
    unfold nsnContactEnergy
    refine integral_nonneg_of_ae ?_
    filter_upwards [hb_ge] with x hx
    have hbp : 0 < b_c x := lt_of_lt_of_le hb_pos hx
    positivity

theorem nsnContactForm_self_re {d : ℕ} (D : GLDomain d) (tr : TraceOp D)
    (bc : NSNContactBC D) (φ : WeakH1C D.Ω) :
    (nsnContactForm D tr bc φ φ).re = nsnContactEnergy D tr bc φ := by
  cases bc with
  | dirichlet => simp [nsnContactForm, nsnContactEnergy]
  | robin b_c b_c_min hb_pos hb_meas hb_ge =>
    unfold nsnContactForm nsnContactEnergy
    have hinv_bd : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖((1 / b_c x : ℝ) : ℂ)‖ ≤ 1 / b_c_min := by
      filter_upwards [hb_ge] with x hx
      have hbx : 0 < b_c x := lt_of_lt_of_le hb_pos hx
      rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (one_div_nonneg.mpr hbx.le)]
      exact one_div_le_one_div_of_le hb_pos hx
    have hpt : ∀ x : Ed d,
        (((1 / b_c x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC φ x) =
        (((1 / b_c x) * ‖tr.traceC φ x‖ ^ 2 : ℝ) : ℂ) := by
      intro x
      have hnorm : star (tr.traceC φ x) * tr.traceC φ x = ((‖tr.traceC φ x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      rw [mul_assoc, hnorm, ← Complex.ofReal_mul]
    simp_rw [hpt]
    rw [show (∫ x in D.Γ₀ ∪ D.Γ₁, (((1 / b_c x) * ‖tr.traceC φ x‖ ^ 2 : ℝ) : ℂ) ∂D.surf) =
        ((∫ x in D.Γ₀ ∪ D.Γ₁, (1 / b_c x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf : ℝ) : ℂ) from integral_ofReal,
      Complex.ofReal_re]

theorem lambdaNSN_mul_le {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {bc : NSNContactBC D} {A : Ed d → Fin d → ℝ}
    (φ : WeakH1C D.Ω) (hφ : nsnAdmissible tr bc φ) :
    lambdaNSN D C.M A tr bc * (∫ x in D.Ω, ‖φ.val x‖ ^ 2) ≤
    (∫ x in D.Ω, matNormSqC (C.M x) (covGrad A φ.val φ.grad x)) +
    (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) +
    nsnContactEnergy D tr bc φ := by
  have hnorm_nn : 0 ≤ ∫ x in D.Ω, ‖φ.val x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD_nn : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGrad A φ.val φ.grad x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [C.M_elliptic] with x hMx; exact matNormSqC_nonneg C.m_min_pos.le hMx _
  have hR_nn : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.b_ae_ge] with x hb
    have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
  have hC_nn : 0 ≤ nsnContactEnergy D tr bc φ := nsnContactEnergy_nonneg D tr bc φ
  rcases eq_or_lt_of_le hnorm_nn with h0 | hpos
  · rw [← h0, mul_zero]; linarith
  · have hbdd : BddBelow { r : ℝ | ∃ ψ : WeakH1C D.Ω, nsnAdmissible tr bc ψ ∧
        0 < ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 ∧
        r = ((∫ x in D.Ω, matNormSqC (C.M x) (covGrad A ψ.val ψ.grad x)) +
             (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf) +
             nsnContactEnergy D tr bc ψ) /
            (∫ x in D.Ω, ‖ψ.val x‖ ^ 2) } := by
      refine ⟨0, ?_⟩
      rintro r ⟨ψ, _, hψp, rfl⟩
      have h1 : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGrad A ψ.val ψ.grad x) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [C.M_elliptic] with x hMx; exact matNormSqC_nonneg C.m_min_pos.le hMx _
      have h2 : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [D.b_ae_ge] with x hb
        have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
      exact div_nonneg (add_nonneg (add_nonneg h1 h2) (nsnContactEnergy_nonneg D tr bc ψ)) hψp.le
    have hle : lambdaNSN D C.M A tr bc ≤
        ((∫ x in D.Ω, matNormSqC (C.M x) (covGrad A φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) +
         nsnContactEnergy D tr bc φ) / (∫ x in D.Ω, ‖φ.val x‖ ^ 2) :=
      csInf_le hbdd ⟨φ, hφ, hpos, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

theorem lambdaNSN_nonneg {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {bc : NSNContactBC D} {A : Ed d → Fin d → ℝ} :
    0 ≤ lambdaNSN D C.M A tr bc := by
  apply Real.sInf_nonneg
  rintro r ⟨ψ, _, hψp, rfl⟩
  have h1 : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGrad A ψ.val ψ.grad x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [C.M_elliptic] with x hMx; exact matNormSqC_nonneg C.m_min_pos.le hMx _
  have h2 : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.b_ae_ge] with x hb
    have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
  exact div_nonneg (add_nonneg (add_nonneg h1 h2) (nsnContactEnergy_nonneg D tr bc ψ)) hψp.le

theorem lambdaNSNInf_le {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {bc : NSNContactBC D} {T : ℝ} {A : ℝ → Ed d → Fin d → ℝ}
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) T) :
    lambdaNSNInf T D C.M A tr bc ≤ lambdaNSN D C.M (A t) tr bc := by
  have hbdd : BddBelow { r : ℝ | ∃ s ∈ Icc (0 : ℝ) T, r = lambdaNSN D C.M (A s) tr bc } := by
    refine ⟨0, ?_⟩
    rintro r ⟨s, _, rfl⟩
    exact lambdaNSN_nonneg (C := C)
  exact csInf_le hbdd ⟨t, ht, rfl⟩

/-! ## 2. Parabolic Stampacchia Maximum Principle (`lem_parabolic_maxp`) -/

/-- **Parabolic Stampacchia Maximum Principle for Weak 3D TDGL (`lem_parabolic_maxp`)**:
For any `T`-periodic (up to global phase) weak solution of `(TDGL-1)` (`SatisfiesWeakTDGL1At`)
with `γ ≥ 0`, homogeneous Dirichlet or Robin NSN contacts (`nsnAdmissible`), uniform bulk bound
`ψ ∈ L^∞(Ω × [0, T])`, Bochner `H¹(0, T; L²)` weak time derivative, and `α / β ≤ M_∞²` a.e.,
proves `‖ψ(t, x)‖² ≤ M_∞²` a.e. in `Ω` for EVERY `t ∈ [0, T]`! -/
theorem lem_parabolic_maxp {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {bc : NSNContactBC D} {T γ M_inf_sq : ℝ}
    (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (ψ : ℝ → WeakH1LinfC D.Ω) (dtψ : ℝ → Ed d → ℂ)
    (Φ_el : ℝ → WeakH1R D.Ω) (A : ℝ → Ed d → Fin d → ℝ)
    (hψ_Linf : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ≤ B)
    (hψ_adm : ∀ᵐ t ∂volume.restrict (Ioo 0 T), nsnAdmissible tr bc (ψ t).toWeakH1C)
    (hTDGL1 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), SatisfiesWeakTDGL1At D C tr bc γ (A t) (ψ t) (dtψ t) (Φ_el t))
    (hψ_lp : ∀ t, MemLp (fun x => toR2 ((ψ t).val x)) 2 (volume.restrict D.Ω))
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 (volume.restrict D.Ω))
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_ψ : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))))
    (hA_bd : ∀ t ∈ Icc (0 : ℝ) T, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A t x i| ≤ B)
    (hA_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin d, AEStronglyMeasurable (fun x => A t x i) (volume.restrict D.Ω))
    (hψ_per : ∃ α_T : ℝ, ∀ᵐ x ∂volume.restrict D.Ω, (ψ T).val x = Complex.exp (Complex.I * (α_T : ℂ)) * (ψ 0).val x) :
    ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq := by
  have hSob := provedSobolevCalculus D tr
  have hfin : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
  obtain ⟨B, hB_nn, hψ_bd⟩ := hψ_Linf
  let u : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict D.Ω) :=
    fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x))
  let f1 : ℝ → ℝ := fun t =>
    ∫ x in D.Ω, max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 * (star ((ψ t).val x) * dtψ t x).re
  let G : ℝ → ℝ := fun t =>
    ∫ x in D.Ω, (max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0) ^ 3
  -- Step 1: Excess-modulus $W^{1,1}(0, T)$ energy identity gives `Integrable f1` and `∫_{Ioo 0 T} f1 = 0`!
  obtain ⟨hI_f1, hf1_id⟩ := complex_L2_excess_energy_identity D.vol_ne_top hM0 hB_nn hT
    (fun t x => (ψ t).val x) dtψ hψ_bd hψ_lp hdtψ_lp hψ_cont hdtψ_mem hw_ψ
  have hf1_zero : ∫ t in Ioo (0 : ℝ) T, f1 t = 0 := by
    obtain ⟨α_T, hαT⟩ := hψ_per
    have hnorm_eq : (∫ x in D.Ω, (max (‖(ψ T).val x‖ ^ 2 - M_inf_sq) 0) ^ 2) =
        ∫ x in D.Ω, (max (‖(ψ 0).val x‖ ^ 2 - M_inf_sq) 0) ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hαT] with x hx
      rw [hx, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm_eq, sub_self] at hf1_id
    change 4 * ∫ t in Ioo (0 : ℝ) T, f1 t = 0 at hf1_id
    linarith
  -- Step 2: For a.e. `t ∈ Ioo 0 T`, test weak (TDGL-1) with `φ = max(‖ψ(t)‖² - M_inf_sq, 0) * ψ(t)`!
  have hI_G_x : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => (max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0) ^ 3)
      (volume.restrict D.Ω) := by
    intro t ht
    have hm : AEStronglyMeasurable (fun x => max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0) (volume.restrict D.Ω) :=
      (((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
    refine MemLp.integrable one_le_two (MemLp.of_bound (hm.pow 3) ((B ^ 2) ^ 3) ?_)
    filter_upwards [hψ_bd t ht] with x hx
    have hnn : 0 ≤ max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 := le_max_right _ _
    have hle : max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 ≤ B ^ 2 :=
      max_le (by nlinarith [norm_nonneg ((ψ t).val x)]) (sq_nonneg B)
    rw [Real.norm_eq_abs, abs_of_nonneg (pow_nonneg hnn 3)]
    exact pow_le_pow_left₀ hnn hle 3
  have hpt_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), γ * f1 t + C.β_min * G t ≤ 0 := by
    filter_upwards [hψ_adm, hTDGL1, ae_restrict_mem measurableSet_Ioo] with t hadm htdgl hmem
    have htI : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2.le⟩
    obtain ⟨B_A, hBA_nn, hBA_le⟩ := hA_bd t htI
    let Ct : GLCoeffs d D.Ω := {
      C with
      A := A t, A_bound := B_A, A_bound_nonneg := hBA_nn,
      A_meas := hA_meas t htI, A_ae_le := hBA_le
    }
    obtain ⟨ns, hns_val, hns_grad, hns_tr⟩ := normSq_exists hSob (ψ t)
    let cM : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top M_inf_sq
    let diff : WeakH1LinfR D.Ω := ns.sub cM
    obtain ⟨v, hv_val, hv_grad, hv_tr⟩ := posPartLinf_exists hSob diff
    obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := mulRC_exists hSob v (ψ t)
    have hv_eq : ∀ x, v.val x = max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 := fun x => by
      rw [hv_val x]; change max (ns.val x - M_inf_sq) 0 = _; rw [hns_val x]
    have htr_diff : ∀ᵐ x ∂D.surf, tr.traceR diff.toWeakH1R x = ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 - M_inf_sq := by
      have hadd := tr.traceR_add diff.toWeakH1R cM.toWeakH1R ns.toWeakH1R
        (ae_of_all _ fun x => by change ns.val x = (ns.val x - M_inf_sq) + M_inf_sq; ring)
      have hc := tr.traceR_const M_inf_sq cM.toWeakH1R (ae_of_all _ fun _ => rfl)
      filter_upwards [hadd, hc, hns_tr] with x h1 h2 h3; linarith
    have hv_tr_nn : ∀ᵐ x ∂D.surf, 0 ≤ tr.traceR v.toWeakH1R x := by
      filter_upwards [hv_tr] with x hx; rw [hx]; exact le_max_right _ _
    have hφ_adm : nsnAdmissible tr bc φ.toWeakH1C := by
      cases bc with
      | dirichlet =>
        filter_upwards [ae_restrict_of_ae hφ_tr, hadm] with x h1 h2
        rw [h1, h2, mul_zero]
      | robin _ _ _ _ _ => trivial
    have hre := congrArg Complex.re (htdgl φ.toWeakH1C hφ_adm)
    simp only [Complex.add_re] at hre
    -- Term 1: Time derivative `= γ * f1 t`
    have h_time_re : ((γ : ℂ) * ∫ x in D.Ω, star (φ.val x) *
          (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)).re = γ * f1 t := by
      rw [Complex.re_ofReal_mul]; congr 1
      have hI_dt : Integrable (fun x => star (φ.val x) * dtψ t x) (volume.restrict D.Ω) := by
        have h1 : MemLp (fun x => star (φ.val x)) 2 (volume.restrict D.Ω) := memLp_conj φ.memLp_val
        have h2 : MemLp (fun x => dtψ t x) 2 (volume.restrict D.Ω) := by
          refine (hdtψ_lp t).mono ?_ (ae_of_all _ fun x => by rw [norm_toR2])
          have hinv : Continuous (fun w : EuclideanSpace ℝ (Fin 2) => (w 0 : ℂ) + Complex.I * (w 1 : ℂ)) :=
            (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
              (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)))
          refine (hinv.comp_aestronglyMeasurable (hdtψ_lp t).aestronglyMeasurable).congr (ae_of_all _ fun x => ?_)
          apply Complex.ext <;> simp [toR2]
        exact h1.integrable_mul h2
      have hI_Φ : Integrable (fun x => star (φ.val x) * (Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x))
          (volume.restrict D.Ω) := by
        have h1 : MemLp (fun x => ((Φ_el t).val x : ℂ)) 2 (volume.restrict D.Ω) := memLp_ofReal (Φ_el t).memLp_val
        have h2 : MemLp (fun x => Complex.I * (ψ t).val x * star (φ.val x)) 2 (volume.restrict D.Ω) := by
          refine MemLp.of_bound
            ((continuous_const.aestronglyMeasurable.mul (ψ t).memLp_val.aestronglyMeasurable).mul
              (memLp_conj φ.memLp_val).aestronglyMeasurable)
            ((ψ t).bound * φ.bound) ?_
          filter_upwards [(ψ t).ae_le, φ.ae_le] with x h1x h2x
          rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_star]
          exact mul_le_mul h1x h2x (norm_nonneg _) (ψ t).bound_nonneg
        refine (h2.integrable_mul h1).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; ring)
      have hI_tot : Integrable (fun x => star (φ.val x) * (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x))
          (volume.restrict D.Ω) := (hI_dt.add hI_Φ).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_tot]
      dsimp only [f1]; refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hφ_val x, hv_eq x]
      have hstar : star (((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 : ℝ) : ℂ) * (ψ t).val x) =
          ((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 : ℝ) : ℂ) * star ((ψ t).val x) := by
        simp
      change (star (((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 : ℝ) : ℂ) * (ψ t).val x) *
          (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)).re = _
      rw [hstar, mul_assoc, Complex.re_ofReal_mul]
      congr 1
      simpa using tdgl_scalar_potential_cancels 1 1 ((Φ_el t).val x) ((ψ t).val x) (dtψ t x)
    -- Term 2: Spatial covariant gradient term `≥ 0` (exact same Stampacchia calculation as `lem_maxp`)
    have h_kin_nn : 0 ≤ (∫ x in D.Ω, matInnerC (C.M x) (covGrad (A t) φ.val φ.grad x)
        (covGrad (A t) (ψ t).val (ψ t).grad x)).re := by
      have hI := integrable_matInnerC Ct (memLp_covGrad Ct φ.toWeakH1C) (memLp_covGrad Ct (ψ t).toWeakH1C)
      rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]
      refine integral_nonneg_of_ae ?_
      have hφg := ae_all_iff.mpr hφ_grad
      have hvg := ae_all_iff.mpr hv_grad
      have hnsg := ae_all_iff.mpr hns_grad
      filter_upwards [C.M_elliptic, hφg, hvg, hnsg] with x hMx h1 h2 h3
      change 0 ≤ (matInnerC (C.M x) (covGrad (A t) φ.val φ.grad x) (covGrad (A t) (ψ t).val (ψ t).grad x)).re
      have hDφ : covGrad (A t) φ.val φ.grad x =
          fun i => (v.val x : ℂ) * covGrad (A t) (ψ t).val (ψ t).grad x i + (v.grad x i : ℂ) * (ψ t).val x := by
        ext i; unfold covGrad; rw [h1 i, hφ_val x]; ring
      rw [hDφ, matInnerC_add_left, Complex.add_re]
      have ht1 : 0 ≤ (matInnerC (C.M x) (fun i => (v.val x : ℂ) * covGrad (A t) (ψ t).val (ψ t).grad x i)
          (covGrad (A t) (ψ t).val (ψ t).grad x)).re := by
        rw [matInnerC_smul_left]
        have : (star (v.val x : ℂ) * matInnerC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x)
            (covGrad (A t) (ψ t).val (ψ t).grad x)).re =
            v.val x * matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x) := by
          rw [Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl
        rw [this]
        exact mul_nonneg (by rw [hv_eq x]; exact le_max_right _ _) (matNormSqC_nonneg C.m_min_pos.le hMx _)
      have ht2 : 0 ≤ (matInnerC (C.M x) (fun i => (v.grad x i : ℂ) * (ψ t).val x)
          (covGrad (A t) (ψ t).val (ψ t).grad x)).re := by
        have heq : (matInnerC (C.M x) (fun i => (v.grad x i : ℂ) * (ψ t).val x)
            (covGrad (A t) (ψ t).val (ψ t).grad x)).re =
            (1 / 2 : ℝ) * matInnerR (C.M x) (v.grad x) (ns.grad x) := by
          unfold matInnerC matInnerR
          simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => ?_
          rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j _ => ?_
          have hre_eq := re_star_grad_eq_re_star_covGrad (A := A t) ((ψ t).val x) ((ψ t).grad x) x j
          have hnsj : ns.grad x j = 2 * ((starRingEnd ℂ) ((ψ t).val x) * covGrad (A t) (ψ t).val (ψ t).grad x j).re := by
            rw [h3 j]; exact congrArg (2 * ·) hre_eq
          have hterm : ((v.grad x i : ℂ) * (starRingEnd ℂ) ((ψ t).val x) * (C.M x i j : ℂ) *
                covGrad (A t) (ψ t).val (ψ t).grad x j).re =
              v.grad x i * C.M x i j * ((starRingEnd ℂ) ((ψ t).val x) * covGrad (A t) (ψ t).val (ψ t).grad x j).re := by
            have : (v.grad x i : ℂ) * (starRingEnd ℂ) ((ψ t).val x) * (C.M x i j : ℂ) *
                  covGrad (A t) (ψ t).val (ψ t).grad x j =
                ((v.grad x i * C.M x i j : ℝ) : ℂ) *
                  ((starRingEnd ℂ) ((ψ t).val x) * covGrad (A t) (ψ t).val (ψ t).grad x j) := by push_cast; ring
            rw [this, Complex.re_ofReal_mul]
          rw [hterm, hnsj]; ring
        rw [heq]
        by_cases hpos : 0 < diff.val x
        · have hvg_eq : v.grad x = ns.grad x := by
            ext i; rw [h2 i, if_pos hpos]; change ns.grad x i - 0 = ns.grad x i; ring
          rw [hvg_eq]; exact mul_nonneg (by norm_num) (matNormSqR_nonneg C.m_min_pos.le hMx _)
        · have hvg_eq : v.grad x = 0 := by ext i; rw [h2 i, if_neg hpos]; rfl
          rw [hvg_eq]; unfold matInnerR; simp
      linarith
    -- Term 3: Robin boundary integral on `Γ_R` `≥ 0`
    have h_rob_nn : 0 ≤ (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) *
        tr.traceC (ψ t).toWeakH1C x ∂D.surf).re := by
      have hae : (fun x => ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x)
          =ᵐ[D.surf.restrict D.Γ_R]
          fun x => (((1 / D.b x) * tr.traceR v.toWeakH1R x * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
        filter_upwards [ae_restrict_of_ae hφ_tr] with x hx
        rw [hx, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hn : (starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x =
            ((‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc ((1 / D.b x : ℝ) : ℂ) * ((tr.traceR v.toWeakH1R x : ℂ) * (starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x)) *
              tr.traceC (ψ t).toWeakH1C x
            = ((1 / D.b x : ℝ) : ℂ) * (tr.traceR v.toWeakH1R x : ℂ) *
              ((starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x) := by ring
          _ = _ := by rw [hn]; push_cast; ring
      rw [integral_congr_ae hae,
          show (∫ x in D.Γ_R, (((1 / D.b x) * tr.traceR v.toWeakH1R x * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) ∂D.surf) =
            ((∫ x in D.Γ_R, (1 / D.b x) * tr.traceR v.toWeakH1R x * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]
      refine integral_nonneg_of_ae ?_
      filter_upwards [D.b_ae_ge, ae_restrict_of_ae hv_tr_nn] with x hb hvx
      have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
    -- Term 4: NSN contact boundary form `≥ 0`
    have h_bc_nn : 0 ≤ (nsnContactForm D tr bc φ.toWeakH1C (ψ t).toWeakH1C).re := by
      cases bc with
      | dirichlet => simp [nsnContactForm]
      | robin b_c b_c_min hb_pos _ hb_ge =>
        dsimp only [nsnContactForm]
        have hae : (fun x => ((1 / b_c x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x)
            =ᵐ[D.surf.restrict (D.Γ₀ ∪ D.Γ₁)]
            fun x => (((1 / b_c x) * tr.traceR v.toWeakH1R x * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
          filter_upwards [ae_restrict_of_ae hφ_tr] with x hx
          rw [hx, Complex.star_def, map_mul, Complex.conj_ofReal]
          have hn : (starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x =
              ((‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc ((1 / b_c x : ℝ) : ℂ) * ((tr.traceR v.toWeakH1R x : ℂ) * (starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x)) *
                tr.traceC (ψ t).toWeakH1C x
              = ((1 / b_c x : ℝ) : ℂ) * (tr.traceR v.toWeakH1R x : ℂ) *
                ((starRingEnd ℂ) (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x) := by ring
            _ = _ := by rw [hn]; push_cast; ring
        rw [integral_congr_ae hae,
            show (∫ x in D.Γ₀ ∪ D.Γ₁, (((1 / b_c x) * tr.traceR v.toWeakH1R x * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) ∂D.surf) =
              ((∫ x in D.Γ₀ ∪ D.Γ₁, (1 / b_c x) * tr.traceR v.toWeakH1R x * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf : ℝ) : ℂ) from integral_ofReal,
            Complex.ofReal_re]
        refine integral_nonneg_of_ae ?_
        filter_upwards [hb_ge, ae_restrict_of_ae hv_tr_nn] with x hb hvx
        have hbp : 0 < b_c x := lt_of_lt_of_le hb_pos hb; positivity
    -- Term 5: RHS `≤ - C.β_min * G t`
    have h_rhs_le : (∫ x in D.Ω, star (φ.val x) *
          ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x).re ≤ -(C.β_min * G t) := by
      have hpt_c : ∀ x : Ed d, star (φ.val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x =
          (((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ)) : ℂ) := by
        intro x; rw [hφ_val x, hv_eq x, Complex.star_def, map_mul, Complex.conj_ofReal]
        have hn : (starRingEnd ℂ) ((ψ t).val x) * (ψ t).val x = ((‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) := by
          rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
        calc ((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 : ℝ) : ℂ) * (starRingEnd ℂ) ((ψ t).val x) *
              ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x
            = ((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 : ℝ) : ℂ) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) *
              ((starRingEnd ℂ) ((ψ t).val x) * (ψ t).val x) := by ring
          _ = _ := by rw [hn]; push_cast; ring
      simp_rw [hpt_c]
      rw [show (∫ x in D.Ω, (((max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ)) : ℂ)) =
            ((∫ x in D.Ω, max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]
      dsimp only [G]; rw [← neg_mul, ← integral_const_mul]
      have hI_lhs : Integrable (fun x => max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 *
          (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) := by
        have hm1 : AEStronglyMeasurable (fun x => max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0) (volume.restrict D.Ω) :=
          (((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2).sub aestronglyMeasurable_const).sup aestronglyMeasurable_const
        have hm2 : AEStronglyMeasurable (fun x => C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) :=
          C.α_meas.sub (C.β_meas.mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2))
        refine MemLp.integrable one_le_two (MemLp.of_bound
          ((hm1.mul hm2).mul ((ψ t).memLp_val.aestronglyMeasurable.norm.pow 2))
          (B ^ 2 * (C.α_bound + |C.β_max| * B ^ 2) * B ^ 2) ?_)
        filter_upwards [hψ_bd t htI, C.α_ae_le, C.β_ae_bounds] with x hψx hαx hβx
        have hψ2 : ‖(ψ t).val x‖ ^ 2 ≤ B ^ 2 := by nlinarith [norm_nonneg ((ψ t).val x)]
        have hmx : max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 ≤ B ^ 2 := max_le (by linarith) (sq_nonneg B)
        have hβabs : |C.β x| ≤ |C.β_max| := by
          rw [abs_of_nonneg (le_trans C.β_min_pos.le hβx.1)]; exact le_trans hβx.2 (le_abs_self _)
        have hmid : |C.α x - C.β x * ‖(ψ t).val x‖ ^ 2| ≤ C.α_bound + |C.β_max| * B ^ 2 := by
          calc |C.α x - C.β x * ‖(ψ t).val x‖ ^ 2| ≤ |C.α x| + |C.β x * ‖(ψ t).val x‖ ^ 2| := abs_sub _ _
            _ = |C.α x| + |C.β x| * ‖(ψ t).val x‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖)]
            _ ≤ C.α_bound + |C.β_max| * B ^ 2 :=
                add_le_add hαx (mul_le_mul hβabs hψ2 (sq_nonneg _) (abs_nonneg _))
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (le_max_right _ _), abs_of_nonneg (sq_nonneg ‖(ψ t).val x‖)]
        exact mul_le_mul (mul_le_mul hmx hmid (abs_nonneg _) (sq_nonneg B)) hψ2 (sq_nonneg _)
          (mul_nonneg (sq_nonneg B) (add_nonneg C.α_bound_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg B))))
      refine integral_mono_ae hI_lhs ((hI_G_x t htI).const_mul (-C.β_min)) ?_
      filter_upwards [hBulk, C.β_ae_bounds] with x hαβ hβx
      have hβp : 0 < C.β x := lt_of_lt_of_le C.β_min_pos hβx.1
      have hα_le : C.α x ≤ C.β x * M_inf_sq := by have := (div_le_iff₀ hβp).mp hαβ; linarith
      rcases le_or_gt (‖(ψ t).val x‖ ^ 2) M_inf_sq with hle | hgt
      · rw [max_eq_right (by linarith : ‖(ψ t).val x‖ ^ 2 - M_inf_sq ≤ 0)]; simp
      · have hpos : 0 < ‖(ψ t).val x‖ ^ 2 - M_inf_sq := by linarith
        rw [max_eq_left hpos.le]
        set z := ‖(ψ t).val x‖ ^ 2 - M_inf_sq
        have hψ2_eq : ‖(ψ t).val x‖ ^ 2 = M_inf_sq + z := by dsimp only [z]; ring
        have h1 : C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 ≤ -(C.β x * z) := by rw [hψ2_eq]; linarith
        have h2 : z * (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 ≤
            -(C.β x * z ^ 2 * ‖(ψ t).val x‖ ^ 2) := by
          have := mul_le_mul_of_nonneg_left h1 hpos.le
          have := mul_le_mul_of_nonneg_right this (sq_nonneg ‖(ψ t).val x‖)
          linarith
        have h3 : C.β_min * z ^ 3 ≤ C.β x * z ^ 2 * ‖(ψ t).val x‖ ^ 2 := by
          have hge : z ≤ ‖(ψ t).val x‖ ^ 2 := by rw [hψ2_eq]; linarith
          calc C.β_min * z ^ 3 = (C.β_min * z ^ 2) * z := by ring
            _ ≤ (C.β x * z ^ 2) * ‖(ψ t).val x‖ ^ 2 :=
                mul_le_mul (mul_le_mul_of_nonneg_right hβx.1 (sq_nonneg z)) hge hpos.le
                  (mul_nonneg hβp.le (sq_nonneg z))
        linarith
    linarith
  -- Step 3: Show `ContinuousOn G (Icc 0 T)` via `|G a - G b| ≤ K_G * ‖u a - u b‖`, integrate to get `G ≡ 0`!
  let K_G : ℝ := 6 * B ^ 5 * Real.sqrt (volume D.Ω).toReal
  have hG_lip : ∀ a ∈ Icc (0 : ℝ) T, ∀ b ∈ Icc (0 : ℝ) T, |G a - G b| ≤ K_G * ‖u a - u b‖ := by
    intro a ha b hb
    have hsub_int : G a - G b = ∫ x in D.Ω,
        ((max (‖(ψ a).val x‖ ^ 2 - M_inf_sq) 0) ^ 3 - (max (‖(ψ b).val x‖ ^ 2 - M_inf_sq) 0) ^ 3) := by
      dsimp only [G]; rw [← integral_sub (hI_G_x a ha) (hI_G_x b hb)]
    rw [hsub_int]
    have hpt : ∀ᵐ x ∂volume.restrict D.Ω,
        ‖(max (‖(ψ a).val x‖ ^ 2 - M_inf_sq) 0) ^ 3 - (max (‖(ψ b).val x‖ ^ 2 - M_inf_sq) 0) ^ 3‖ ≤
        (6 * B ^ 5) * ‖(u a - u b) x‖ := by
      filter_upwards [hψ_bd a ha, hψ_bd b hb, (hψ_lp a).coeFn_toLp, (hψ_lp b).coeFn_toLp,
        Lp.coeFn_sub (u a) (u b)] with x hψa hψb hua hub hsub
      rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hua, hub, ← toR2_sub, norm_toR2]
      set ma := max (‖(ψ a).val x‖ ^ 2 - M_inf_sq) 0
      set mb := max (‖(ψ b).val x‖ ^ 2 - M_inf_sq) 0
      have hfac : ma ^ 3 - mb ^ 3 = (ma ^ 2 + ma * mb + mb ^ 2) * (ma - mb) := by ring
      have hma_nn : 0 ≤ ma := le_max_right _ _
      have hmb_nn : 0 ≤ mb := le_max_right _ _
      have hma_le : ma ≤ B ^ 2 := max_le (by nlinarith [norm_nonneg ((ψ a).val x)]) (sq_nonneg B)
      have hmb_le : mb ≤ B ^ 2 := max_le (by nlinarith [norm_nonneg ((ψ b).val x)]) (sq_nonneg B)
      rw [hfac, abs_mul, abs_of_nonneg (by positivity)]
      have hsum_le : ma ^ 2 + ma * mb + mb ^ 2 ≤ 3 * B ^ 4 := by nlinarith
      have hdiff_le : |ma - mb| ≤ 2 * B * ‖(ψ a).val x - (ψ b).val x‖ := by
        have h1 : |ma - mb| ≤ |(‖(ψ a).val x‖ ^ 2 - M_inf_sq) - (‖(ψ b).val x‖ ^ 2 - M_inf_sq)| :=
          abs_max_sub_max_le_abs _ _ 0
        have h2 : (‖(ψ a).val x‖ ^ 2 - M_inf_sq) - (‖(ψ b).val x‖ ^ 2 - M_inf_sq) =
            (‖(ψ a).val x‖ + ‖(ψ b).val x‖) * (‖(ψ a).val x‖ - ‖(ψ b).val x‖) := by ring
        rw [h2, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
        exact le_trans h1 (mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity))
      calc (ma ^ 2 + ma * mb + mb ^ 2) * |ma - mb| ≤ (3 * B ^ 4) * (2 * B * ‖(ψ a).val x - (ψ b).val x‖) :=
            mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)
        _ = (6 * B ^ 5) * ‖(ψ a).val x - (ψ b).val x‖ := by ring
    have hL1 : ∫ x in D.Ω, ‖(u a - u b) x‖ ≤ Real.sqrt (volume D.Ω).toReal * ‖u a - u b‖ := by
      have hcs := abs_real_inner_le_norm
        (memLp_const (1 : ℝ) |>.toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict D.Ω))
        ((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))
      have hin : inner ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict D.Ω))
          ((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖)) = ∫ x in D.Ω, ‖(u a - u b) x‖ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (Lp.memLp (u a - u b)).norm.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp
      have hn1 : ‖((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict D.Ω))‖ =
          Real.sqrt (volume D.Ω).toReal := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        have hae : (fun x : Ed d => inner ℝ (((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict D.Ω)) x)
            (((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict D.Ω)) x)) =ᵐ[volume.restrict D.Ω]
            fun _ => (1 : ℝ) := by
          filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x h1; rw [h1]; simp
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, mul_one]
      have hn2 : ‖((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))‖ = ‖u a - u b‖ := by
        have hsq : ‖((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))‖ ^ 2 = ‖u a - u b‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (u a - u b)).norm.coeFn_toLp] with x h1
          rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ((Lp.memLp (u a - u b)).norm.toLp _), norm_nonneg (u a - u b)]
      rw [hin, hn1, hn2, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hcs
      exact hcs
    calc |∫ x in D.Ω, _| ≤ ∫ x in D.Ω, ‖(max (‖(ψ a).val x‖ ^ 2 - M_inf_sq) 0) ^ 3 - (max (‖(ψ b).val x‖ ^ 2 - M_inf_sq) 0) ^ 3‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in D.Ω, (6 * B ^ 5) * ‖(u a - u b) x‖ :=
          integral_mono_ae ((hI_G_x a ha).sub (hI_G_x b hb)).norm (((Lp.memLp (u a - u b)).norm.integrable one_le_two).const_mul _) hpt
      _ = (6 * B ^ 5) * ∫ x in D.Ω, ‖(u a - u b) x‖ := integral_const_mul _ _
      _ ≤ (6 * B ^ 5) * (Real.sqrt (volume D.Ω).toReal * ‖u a - u b‖) := mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = K_G * ‖u a - u b‖ := by dsimp only [K_G]; ring
  have hG_cont : ContinuousOn G (Icc 0 T) := by
    rw [Metric.continuousOn_iff]
    intro t ht ε hε
    have hu_c := Metric.continuousOn_iff.mp hψ_cont t ht (ε / (K_G + 1)) (by positivity)
    obtain ⟨δ, hδ, hball⟩ := hu_c
    refine ⟨δ, hδ, fun s hs hst => ?_⟩
    rw [Real.dist_eq]
    have h1 := hG_lip s hs t ht
    have h2 : ‖u s - u t‖ < ε / (K_G + 1) := by simpa only [dist_eq_norm] using hball s hs hst
    have hKG_nn : 0 ≤ K_G := by positivity
    calc |G s - G t| ≤ K_G * ‖u s - u t‖ := h1
      _ ≤ (K_G + 1) * ‖u s - u t‖ := by nlinarith [norm_nonneg (u s - u t)]
      _ < (K_G + 1) * (ε / (K_G + 1)) := mul_lt_mul_of_pos_left h2 (by linarith)
      _ = ε := by field_simp [(by linarith : K_G + 1 ≠ 0)]
  have hI_G_t : Integrable G (volume.restrict (Ioo 0 T)) :=
    (hG_cont.integrableOn_Icc).mono_set Ioo_subset_Icc_self
  have hint_le : ∫ t in Ioo (0 : ℝ) T, (γ * f1 t + C.β_min * G t) ≤ 0 := by
    have h0 := integral_mono_ae ((hI_f1.const_mul γ).add (hI_G_t.const_mul C.β_min)) (integrable_zero _ _ _) hpt_ae
    simpa only [Pi.add_apply, Pi.zero_apply, integral_zero] using h0
  rw [integral_add (hI_f1.const_mul γ) (hI_G_t.const_mul C.β_min), integral_const_mul, integral_const_mul,
      hf1_zero, mul_zero, zero_add] at hint_le
  have hG_nn : ∀ t : ℝ, 0 ≤ G t := fun t => integral_nonneg fun x => pow_nonneg (le_max_right _ _) 3
  have hIntG_zero : ∫ t in Ioo (0 : ℝ) T, G t = 0 := by
    have hnn : 0 ≤ ∫ t in Ioo (0 : ℝ) T, G t := integral_nonneg hG_nn
    nlinarith [C.β_min_pos]
  have hG_ae0 : G =ᵐ[volume.restrict (Ioo 0 T)] (fun _ => (0 : ℝ)) :=
    (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ hG_nn) hI_G_t).mp hIntG_zero
  have hG_ae0_Icc : G =ᵐ[volume.restrict (Icc 0 T)] (fun _ => (0 : ℝ)) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hG_ae0
  have hG_zero_all : EqOn G (fun _ => (0 : ℝ)) (Icc 0 T) :=
    Measure.eqOn_Icc_of_ae_eq volume hT.ne hG_ae0_Icc hG_cont continuousOn_const
  intro t ht
  have hGt0 : ∫ x in D.Ω, (max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0) ^ 3 = 0 := hG_zero_all ht
  have hae3 := (integral_eq_zero_iff_of_nonneg_ae
    (ae_of_all _ fun x => pow_nonneg (le_max_right _ _) 3) (hI_G_x t ht)).mp hGt0
  filter_upwards [hae3] with x hx
  have hmax0 : max (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0 = 0 := eq_zero_of_pow_eq_zero hx
  have hle : ‖(ψ t).val x‖ ^ 2 - M_inf_sq ≤ 0 := by
    have := le_max_left (‖(ψ t).val x‖ ^ 2 - M_inf_sq) 0; linarith
  linarith

/-! ## 3. Genuine Theorem 6(a) (`thm:tdgl` (a), eq. (T6a)) -/

/-- **Theorem 6(a) (`thm:tdgl` (a), eq. (T6a)) — Genuine Weak 3D TDGL Proof**:
From the genuine weak 3D gauge-invariant TDGL system `(TDGL-1)` (`SatisfiesWeakTDGL1At`, a.e. `t`)
and weak charge conservation `(TDGL-2)` (`SatisfiesWeakChargeConsAt`, a.e. `t`), Bochner
`H¹(0, T; L²)` weak time derivatives for `ψ` and `A`, uniform bulk bound `ψ ∈ L^∞(Ω × [0, T])`,
`T`-periodicity up to global phase `ψ(T) = e^{i α_T} ψ(0)` and `A(T) = A(0)`, weak `σ`-harmonic
potential `w = ψ_harm^(σ)`, equipotential contacts `Φ_el(t)|_{Γ₀} = V(t)`, `Φ_el(t)|_{Γ₁} = 0`,
and ANY admissible ramp potential `w_any` (`IsAdmissiblePotential tr w_any`):
1. Proves the parabolic Stampacchia maximum principle `‖ψ(t)‖² ≤ M_∞²` a.e. for EVERY `t ∈ [0, T]`
   directly from `α / β ≤ M_∞²` (`hBulk`) and `γ ≥ 0` (`hγ`) — ZERO assumed `hψ_le`;
2. Proves ramp-invariance of the total current `I_tot(t)` via `(TDGL-2)`;
3. Proves ALL FOUR voltage and Joule-dissipation floors of `(T6a)` with the genuine infimal
   supercurrent ceiling `I_bound^NSN = inf_{q > 0} ...` and `λ₁^NSN = inf_{t ∈ [0, T]} λ₁^NSN(A(t))`! -/
theorem thm_tdgl_a_genuine {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {bc : NSNContactBC D}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T γ M_inf_sq : ℝ}
    (hσ_pos : 0 < σ_min) (hσ_le : σ_min ≤ σ_max) (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hσ_m : ∀ i j : Fin d, AEStronglyMeasurable (fun x => σ x i j) (volume.restrict D.Ω))
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    {w : WeakH1LinfR D.Ω} (hw_harm : IsHarmonicPotential D σ tr w)
    (hG_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (w_any : WeakH1LinfR D.Ω) (hw_any : IsAdmissiblePotential tr w_any)
    (ψ : ℝ → WeakH1LinfC D.Ω) (dtψ : ℝ → Ed d → ℂ)
    (Φ_el : ℝ → WeakH1R D.Ω) (A dA : ℝ → Ed d → Fin d → ℝ) (V : ℝ → ℝ)
    -- Uniform `L^∞(Ω × [0, T])` bound, admissibility, and genuine weak `(TDGL-1)` & `(TDGL-2)` a.e. `t`
    (hψ_Linf : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ≤ B)
    (hψ_adm : ∀ᵐ t ∂volume.restrict (Ioo 0 T), nsnAdmissible tr bc (ψ t).toWeakH1C)
    (hTDGL1 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), SatisfiesWeakTDGL1At D C tr bc γ (A t) (ψ t) (dtψ t) (Φ_el t))
    (hTDGL2 : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      SatisfiesWeakChargeConsAt D C.M σ tr (A t) (fun x i => -((Φ_el t).grad x i) - dA t x i) (ψ t).toWeakH1C)
    -- Genuine Bochner `H¹(0, T; L²)` regularity for `ψ` and `A`
    (hψ_lp : ∀ t, MemLp (fun x => toR2 ((ψ t).val x)) 2 (volume.restrict D.Ω))
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 (volume.restrict D.Ω))
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_ψ : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))))
    (hA_lp : ∀ t, MemLp (fun x => WithLp.toLp 2 (A t x) : Ed d → Ed d) 2 (volume.restrict D.Ω))
    (hdA_lp : ∀ t, MemLp (fun x => WithLp.toLp 2 (dA t x) : Ed d → Ed d) 2 (volume.restrict D.Ω))
    (hA_cont : ContinuousOn (fun t => (hA_lp t).toLp (fun x => WithLp.toLp 2 (A t x))) (Icc 0 T))
    (hdA_mem : MemLp (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_A : HasWeakTimeDeriv T
      (fun t => (hA_lp t).toLp (fun x => WithLp.toLp 2 (A t x)))
      (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))))
    (hA_bd : ∀ t ∈ Icc (0 : ℝ) T, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A t x i| ≤ B)
    (hA_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin d, AEStronglyMeasurable (fun x => A t x i) (volume.restrict D.Ω))
    -- `T`-periodicity up to global phase `α_T`
    (hψ_per : ∃ α_T : ℝ, ∀ᵐ x ∂volume.restrict D.Ω, (ψ T).val x = Complex.exp (Complex.I * (α_T : ℂ)) * (ψ 0).val x)
    (hA_per : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, A T x i = A 0 x i)
    -- Equipotential contacts and time-integrability of macroscopic observables
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₀ (Φ_el t) (V t))
    (hΦ1 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₁ (Φ_el t) 0)
    (hI_wΦ : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) ((Φ_el t).grad x)) (volume.restrict D.Ω))
    (hI_wdA : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (dA t x)) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) (volume.restrict D.Ω))
    (hInt_dA : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) volume 0 T)
    (hInt_V : IntervalIntegrable V volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)) volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) volume 0 T)
    (hInt_dtMass : IntervalIntegrable (fun t => ∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re) volume 0 T) :
    let E : ℝ → Ed d → Fin d → ℝ := fun t x i => -((Φ_el t).grad x i) - dA t x i
    let lam_nsn := lambdaNSNInf T D C.M A tr bc
    let I_bound := tdglNSNBound D C M_inf_sq lam_nsn w
    let R_n := (conductance D.Ω σ w.toWeakH1R)⁻¹
    let I_tot : ℝ → ℝ := fun t => tdglTotalCurrent D.Ω C.M σ (A t) (E t) (ψ t).toWeakH1C w_any.toWeakH1R
    let P_Joule : ℝ → ℝ := fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)
    (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq) ∧
    R_n * (timeAvg T I_tot - I_bound) ≤ timeAvg T V ∧
    R_n * max (|timeAvg T I_tot| - I_bound) 0 ≤ |timeAvg T V| ∧
    (timeAvg T V) ^ 2 / R_n ≤ timeAvg T P_Joule ∧
    R_n * (max (|timeAvg T I_tot| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
  intro E lam_nsn I_bound R_n I_tot P_Joule
  have hψ_le := lem_parabolic_maxp hT hM0 hBulk ψ dtψ Φ_el A hψ_Linf hψ_adm hTDGL1
    hψ_lp hdtψ_lp hψ_cont hdtψ_mem hw_ψ hA_bd hA_meas hψ_per
  let hSob := provedSobolevCalculus D tr
  let I_s : ℝ → ℝ := fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)
  let I_n : ℝ → ℝ := fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (E t x)
  -- Step 1: Time-energy identity for `Mass(t) = ∫ |ψ(t)|²` via `complex_L2_weight_energy_identity` (`W = 1`)!
  have hMass_zero : ∫ t in (0 : ℝ)..T, ∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re = 0 := by
    have hE := complex_L2_weight_energy_identity hT (fun _ : Ed d => (1 : ℝ)) zero_le_one
      aestronglyMeasurable_const (ae_of_all _ fun _ => by norm_num)
      (fun t x => (ψ t).val x) dtψ hψ_lp hdtψ_lp hψ_cont hdtψ_mem hw_ψ
    simp only [one_mul] at hE
    obtain ⟨α_T, hαT⟩ := hψ_per
    have hnorm_eq : (∫ x in D.Ω, ‖(ψ T).val x‖ ^ 2) = ∫ x in D.Ω, ‖(ψ 0).val x‖ ^ 2 := by
      refine integral_congr_ae ?_
      filter_upwards [hαT] with x hx
      rw [hx, norm_mul, mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, one_mul]
    rw [hnorm_eq, sub_self] at hE
    linarith
  -- Step 2: For EVERY `q > 0`, prove `|timeAvg T I_s| ≤ (1 / (2 q)) ∫_Ω Φ_{M_∞²}(α - lam_nsn + q² |∇w|_M², β)`!
  have hIs_q : ∀ q : ℝ, 0 < q →
      |timeAvg T I_s| ≤
      (1 / (2 * q)) * ∫ x in D.Ω,
        phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x) := by
    intro q hq
    let B_val : ℝ := ∫ x in D.Ω,
      phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x)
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
    have hpt_ae : ∀ (s : ℝ), s ^ 2 = 1 → ∀ᵐ t ∂volume.restrict (Ioo 0 T),
        γ * (∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re) + 2 * q * (s * I_s t) ≤ B_val := by
      intro s hs2
      filter_upwards [hψ_adm, hTDGL1, ae_restrict_mem measurableSet_Ioo] with t hadm htdgl hmem
      have ht : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2.le⟩
      -- Step 2a: Take real part of genuine weak (TDGL-1) tested with `φ = ψ(t)`!
      have hre_tdgl := congrArg Complex.re (htdgl (ψ t).toWeakH1C hadm)
      simp only [Complex.add_re] at hre_tdgl
      -- Evaluate each real part:
      have h_time_re : ((γ : ℂ) * ∫ x in D.Ω, star ((ψ t).val x) *
            (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x)).re =
          γ * ∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re := by
        rw [Complex.re_ofReal_mul]
        congr 1
        have hI_dt : Integrable (fun x => star ((ψ t).val x) * dtψ t x) (volume.restrict D.Ω) := by
          have h1 : MemLp (fun x => star ((ψ t).val x)) 2 (volume.restrict D.Ω) := memLp_conj (ψ t).memLp_val
          have h2 : MemLp (fun x => dtψ t x) 2 (volume.restrict D.Ω) := by
            have := (hdtψ_lp t).norm
            refine (hdtψ_lp t).mono ?_ (ae_of_all _ fun x => by rw [norm_toR2])
            -- Note: `toR2` has continuous inverse `v ↦ v 0 + I * v 1`!
            have hinv : Continuous (fun v : EuclideanSpace ℝ (Fin 2) => (v 0 : ℂ) + Complex.I * (v 1 : ℂ)) :=
              (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 0)).add
                (continuous_const.mul (Complex.continuous_ofReal.comp (PiLp.continuous_apply 2 _ 1)))
            refine (hinv.comp_aestronglyMeasurable (hdtψ_lp t).aestronglyMeasurable).congr (ae_of_all _ fun x => ?_)
            apply Complex.ext <;> simp [toR2]
          exact h1.integrable_mul h2
        have hI_Φ : Integrable (fun x => star ((ψ t).val x) * (Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x))
            (volume.restrict D.Ω) := by
          have h1 : MemLp (fun x => ((Φ_el t).val x : ℂ)) 2 (volume.restrict D.Ω) := memLp_ofReal (Φ_el t).memLp_val
          have h2 : MemLp (fun x => Complex.I * (ψ t).val x * star ((ψ t).val x)) 2 (volume.restrict D.Ω) := by
            have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
            refine MemLp.of_bound
              ((continuous_const.aestronglyMeasurable.mul (ψ t).memLp_val.aestronglyMeasurable).mul
                (memLp_conj (ψ t).memLp_val).aestronglyMeasurable)
              ((ψ t).bound ^ 2) ?_
            filter_upwards [(ψ t).ae_le] with x hx
            rw [norm_mul, norm_mul, Complex.norm_I, one_mul, norm_star]
            nlinarith [norm_nonneg ((ψ t).val x), (ψ t).bound_nonneg]
          refine (h2.integrable_mul h1).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; ring)
        have hI_tot : Integrable (fun x => star ((ψ t).val x) * (dtψ t x + Complex.I * ((Φ_el t).val x : ℂ) * (ψ t).val x))
            (volume.restrict D.Ω) := (hI_dt.add hI_Φ).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI_tot]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        have hcanc := tdgl_scalar_potential_cancels 1 1 ((Φ_el t).val x) ((ψ t).val x) (dtψ t x)
        simpa [Complex.reCLM_apply] using hcanc
      obtain ⟨B_A, hBA_nn, hBA_le⟩ := hA_bd t ht
      let Ct : GLCoeffs d D.Ω := {
        C with
        A := A t, A_bound := B_A, A_bound_nonneg := hBA_nn,
        A_meas := hA_meas t ht, A_ae_le := hBA_le
      }
      have h_kin_re : (∫ x in D.Ω, matInnerC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x)
            (covGrad (A t) (ψ t).val (ψ t).grad x)).re =
          ∫ x in D.Ω, matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x) := by
        have hI := integrable_matInnerC Ct (memLp_covGrad Ct (ψ t).toWeakH1C) (memLp_covGrad Ct (ψ t).toWeakH1C)
        rw [← Complex.reCLM_apply, ← Complex.reCLM.integral_comp_comm hI]; rfl
      have h_rob_re : (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC (ψ t).toWeakH1C x) *
            tr.traceC (ψ t).toWeakH1C x ∂D.surf).re =
          ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf := by
        have hpt : ∀ x : Ed d, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x =
            (((1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          have hn : star (tr.traceC (ψ t).toWeakH1C x) * tr.traceC (ψ t).toWeakH1C x = ((‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          rw [mul_assoc, hn, ← Complex.ofReal_mul]
        simp_rw [hpt]
        rw [show (∫ x in D.Γ_R, (((1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 : ℝ) : ℂ) ∂D.surf) =
            ((∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]
      have h_rhs_re : (∫ x in D.Ω, star ((ψ t).val x) *
            ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x).re =
          ∫ x in D.Ω, (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 := by
        have hpt : ∀ x : Ed d, star ((ψ t).val x) * ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (ψ t).val x =
            (((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) := fun x => by
          have hn : star ((ψ t).val x) * (ψ t).val x = ((‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
          calc _ = ((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) * (star ((ψ t).val x) * (ψ t).val x) := by ring
            _ = _ := by rw [hn, ← Complex.ofReal_mul]
        simp_rw [hpt]
        rw [show (∫ x in D.Ω, (((C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ)) =
            ((∫ x in D.Ω, (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2 : ℝ) : ℂ) from integral_ofReal,
          Complex.ofReal_re]
      rw [h_time_re, h_kin_re, h_rob_re, nsnContactForm_self_re, h_rhs_re] at hre_tdgl
      -- Step 2b: Construct gauge-shifted NSN test state `φ = e^{-i s q w} ψ(t)` using `provedSobolevCalculus`!
      let neg_sqw : WeakH1LinfR D.Ω := {
        val := fun x => (-(s * q)) * w.val x
        grad := fun x i => (-(s * q)) * w.grad x i
        memLp_val := w.memLp_val.const_mul (-(s * q))
        memLp_grad := fun i => (w.memLp_grad i).const_mul (-(s * q))
        hasGrad := w.hasGrad.smul (-(s * q))
        bound := |-(s * q)| * w.bound
        bound_nonneg := mul_nonneg (abs_nonneg _) w.bound_nonneg
        ae_le := by filter_upwards [w.ae_le] with x hx; rw [abs_mul]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
      }
      obtain ⟨ew, hew_val, hew_grad, hew_tr⟩ := expI_exists hSob neg_sqw
      obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := hSob.mulCC (ψ t) ew
      have hnorm_e : ∀ r : ℝ, ‖Complex.exp (Complex.I * (r : ℂ))‖ = 1 := fun r => by
        rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
      have hφ_adm : nsnAdmissible tr bc φ.toWeakH1C := by
        cases bc with
        | dirichlet =>
          filter_upwards [ae_restrict_of_ae hφ_tr, hadm] with x h1 h2
          rw [h1, h2, zero_mul]
        | robin _ _ _ _ _ => trivial
      have hRR0 := lambdaNSN_mul_le (C := Ct) (A := A t) φ.toWeakH1C hφ_adm
      have hlam_le : lam_nsn ≤ lambdaNSN D C.M (A t) tr bc := lambdaNSNInf_le (C := C) ht
      have hRR_lam : lam_nsn * (∫ x in D.Ω, ‖(ψ t).val x‖ ^ 2) ≤
          (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift (A t) (fun x i => (s * q) * w.grad x i) (ψ t).val (ψ t).grad x)) +
          (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf) +
          nsnContactEnergy D tr bc (ψ t).toWeakH1C := by
        have hφ_norm : ∫ x in D.Ω, ‖φ.val x‖ ^ 2 = ∫ x in D.Ω, ‖(ψ t).val x‖ ^ 2 :=
          integral_congr_ae (ae_of_all _ fun x => by dsimp only; rw [hφ_val x, hew_val x, norm_mul, hnorm_e, mul_one])
        have hφ_rob : ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ.toWeakH1C x‖ ^ 2 ∂D.surf =
            ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC (ψ t).toWeakH1C x‖ ^ 2 ∂D.surf := by
          refine integral_congr_ae ?_
          filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hew_tr] with x h1 h2
          rw [h1, h2, norm_mul, hnorm_e, mul_one]
        have hφ_bc : nsnContactEnergy D tr bc φ.toWeakH1C = nsnContactEnergy D tr bc (ψ t).toWeakH1C := by
          cases bc with
          | dirichlet => rfl
          | robin b_c _ _ _ _ =>
            unfold nsnContactEnergy
            refine integral_congr_ae ?_
            filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hew_tr] with x h1 h2
            rw [h1, h2, norm_mul, hnorm_e, mul_one]
        have hφ_kin : ∫ x in D.Ω, matNormSqC (C.M x) (covGrad (A t) φ.val φ.grad x) =
            ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift (A t) (fun x i => (s * q) * w.grad x i) (ψ t).val (ψ t).grad x) := by
          refine integral_congr_ae ?_
          filter_upwards [ae_all_iff.mpr hφ_grad, ae_all_iff.mpr hew_grad] with x h1 h2
          have hD : covGrad (A t) φ.val φ.grad x =
              fun i => Complex.exp (Complex.I * (neg_sqw.val x : ℂ)) *
                covGradShift (A t) (fun x i => (s * q) * w.grad x i) (ψ t).val (ψ t).grad x i := by
            ext i; unfold covGrad covGradShift; rw [h1 i, h2 i, hφ_val x, hew_val x]
            change (ψ t).grad x i * Complex.exp (Complex.I * ↑(neg_sqw.val x)) +
              (ψ t).val x * (Complex.I * ↑(-(s * q) * w.grad x i) * Complex.exp (Complex.I * ↑(neg_sqw.val x))) -
              Complex.I * ↑(A t x i) * ((ψ t).val x * Complex.exp (Complex.I * ↑(neg_sqw.val x))) = _
            push_cast; ring
          rw [hD]; unfold matNormSqC; rw [matInnerC_smul_left, matInnerC_smul_right, ← mul_assoc]
          have hunit : star (Complex.exp (Complex.I * (neg_sqw.val x : ℂ))) * Complex.exp (Complex.I * (neg_sqw.val x : ℂ)) = 1 := by
            rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, hnorm_e]; norm_num
          rw [hunit, one_mul]
        rw [hφ_norm, hφ_rob, hφ_bc, hφ_kin] at hRR0
        have hmul := mul_le_mul_of_nonneg_right hlam_le
          (integral_nonneg (μ := volume.restrict D.Ω) fun x => sq_nonneg ‖(ψ t).val x‖)
        exact le_trans hmul hRR0
      -- Step 2c: Expand shifted kinetic energy via `covGradShift_expand` and maximize via `phiM`!
      let ω : Ed d → Fin d → ℝ := fun x i => (s * q) * w.grad x i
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
      have hInt_shift : ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift (A t) ω (ψ t).val (ψ t).grad x) =
          (∫ x in D.Ω, matNormSqC (C.M x) (covGrad (A t) (ψ t).val (ψ t).grad x)) +
          (∫ x in D.Ω, q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2) -
          2 * q * (s * I_s t) := by
        have hsub := integral_sub (hI_D.add hI_wψ) (hI_J.const_mul (2 * q * s))
        have hadd := integral_add hI_D hI_wψ
        dsimp only [Pi.add_apply, Pi.sub_apply, Ct] at hsub hadd
        rw [integral_congr_ae hexp_ae, hsub, hadd, integral_const_mul]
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
      have hI_rhs : Integrable (fun x => (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) (volume.restrict D.Ω) :=
        ((hI_quad.sub hI_wψ).add (hI_ψ2.const_mul lam_nsn)).congr (ae_of_all _ fun x => by
          dsimp only [Pi.add_apply, Pi.sub_apply]; ring)
      have hquad_eq : ∫ x in D.Ω, ((C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) * ‖(ψ t).val x‖ ^ 2 -
            C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) =
          (∫ x in D.Ω, (C.α x - C.β x * ‖(ψ t).val x‖ ^ 2) * ‖(ψ t).val x‖ ^ 2) +
          (∫ x in D.Ω, q ^ 2 * matNormSqR (C.M x) (w.grad x) * ‖(ψ t).val x‖ ^ 2) -
          lam_nsn * ∫ x in D.Ω, ‖(ψ t).val x‖ ^ 2 := by
        have hadd := integral_add hI_rhs hI_wψ
        have hsub := integral_sub (hI_rhs.add hI_wψ) (hI_ψ2.const_mul lam_nsn)
        dsimp only [Pi.add_apply, Pi.sub_apply] at hadd hsub
        rw [← integral_const_mul, ← hadd, ← hsub]
        refine integral_congr_ae (ae_of_all _ fun x => by dsimp only; ring)
      have hstep1 : γ * (∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re) + 2 * q * (s * I_s t) ≤
          ∫ x in D.Ω, ((C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) * ‖(ψ t).val x‖ ^ 2 -
            C.β x * (‖(ψ t).val x‖ ^ 2) ^ 2) := by
        linarith [hre_tdgl, hRR_lam, hInt_shift, hquad_eq]
      refine le_trans hstep1 (integral_mono_ae hI_quad hI_phi ?_)
      filter_upwards [C.β_ae_bounds, hψ_le t ht] with x hβ hx
      exact quad_le_phiM (le_trans C.β_min_pos.le hβ.1) (sq_nonneg _) hx
    -- Time-average over `[0, T]` — `hMass_zero` kills the `γ * Re ∫ ψ* dtψ` term!
    have hsign_avg : ∀ s : ℝ, s ^ 2 = 1 → 2 * q * (s * timeAvg T I_s) ≤ B_val := by
      intro s hs2
      have hI_lhs : Integrable (fun t => γ * (∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re) + 2 * q * (s * I_s t))
          (volume.restrict (Ioo 0 T)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp
          ((hInt_dtMass.const_mul γ).add ((hInt_Is.const_mul s).const_mul (2 * q)))
      have hI_rhs : Integrable (fun _ : ℝ => B_val) (volume.restrict (Ioo 0 T)) :=
        (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mp intervalIntegrable_const
      have hint0 := integral_mono_ae hI_lhs hI_rhs (hpt_ae s hs2)
      rw [restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le,
          ← intervalIntegral.integral_of_le hT.le] at hint0
      rw [intervalIntegral.integral_add (hInt_dtMass.const_mul γ) ((hInt_Is.const_mul s).const_mul (2 * q)),
          intervalIntegral.integral_const_mul, hMass_zero, mul_zero, zero_add,
          intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
          intervalIntegral.integral_const, smul_eq_mul, sub_zero] at hint0
      have hdiv := mul_le_mul_of_nonneg_left hint0 (one_div_nonneg.mpr hT.le)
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
  -- Step 3: Take `inf_{q > 0}` to obtain `|timeAvg T I_s| ≤ tdglNSNBound`!
  have hIs_bd : |timeAvg T I_s| ≤ I_bound := by
    refine le_csInf ⟨_, 1, zero_lt_one, rfl⟩ ?_
    rintro r ⟨q, hq, rfl⟩
    exact hIs_q q hq
  -- Step 4: Ramp invariance `I_tot(t) = I_w(t) = I_s(t) + I_n(t)` via `(TDGL-2)` (`hTDGL2`),
  -- Ohmic projection `I_n(t) = V(t) * G - ∫ ∇w · σ ∂_t A`, kill `∫_0^T ∫ ∇w · σ ∂_t A = 0`, and Cauchy–Schwarz!
  set G := conductance D.Ω σ w.toWeakH1R
  have hRn_pos : 0 < R_n := inv_pos.mpr hG_pos
  have hζ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) (w_any.sub w).toWeakH1R := by
    have htr_sub : ∀ᵐ x ∂D.surf, tr.traceR (w_any.sub w).toWeakH1R x =
        tr.traceR w_any.toWeakH1R x - tr.traceR w.toWeakH1R x := by
      have hadd := tr.traceR_add (w_any.sub w).toWeakH1R w.toWeakH1R w_any.toWeakH1R
        (ae_of_all _ fun x => by change w_any.val x = (w_any.val x - w.val x) + w.val x; ring)
      filter_upwards [hadd] with x hx; linarith
    have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceR (w_any.sub w).toWeakH1R x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_sub, hw_any.1, hw_harm.1.1] with x h1 h2 h3; linarith
    have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceR (w_any.sub w).toWeakH1R x = 0 := by
      filter_upwards [ae_restrict_of_ae htr_sub, hw_any.2, hw_harm.1.2] with x h1 h2 h3; linarith
    exact ae_restrict_union h0 h1
  have hI_wany_σ : Integrable (fun x => matNormSqR (σ x) (w_any.grad x)) (volume.restrict D.Ω) := by
    have hσ_max_nn : 0 ≤ σ_max := le_trans hσ_pos.le hσ_le
    have hsum_int : Integrable (fun x => σ_max * ∑ i : Fin d, w_any.grad x i ^ 2) (volume.restrict D.Ω) := by
      have hterm : ∀ i : Fin d, Integrable (fun x => w_any.grad x i ^ 2) (volume.restrict D.Ω) := fun i =>
        (integrable_norm_sq_of_memLp (w_any.memLp_grad i)).congr (ae_of_all _ fun x => by simp [Real.norm_eq_abs, sq_abs])
      have hsum : ∀ s : Finset (Fin d), Integrable (fun x => ∑ i ∈ s, w_any.grad x i ^ 2) (volume.restrict D.Ω) := by
        intro s; induction s using Finset.induction_on with
        | empty => simp
        | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
      exact (hsum Finset.univ).const_mul σ_max
    have hm : AEStronglyMeasurable (fun x => matNormSqR (σ x) (w_any.grad x)) (volume.restrict D.Ω) := by
      unfold matNormSqR matInnerR
      refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
        Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
          ((w_any.memLp_grad i).aestronglyMeasurable.mul (hσ_m i j)).mul (w_any.memLp_grad j).aestronglyMeasurable
    refine hsum_int.mono' hm ?_
    filter_upwards [hσ_ell] with x hσx
    rw [Real.norm_eq_abs, abs_of_nonneg (matNormSqR_nonneg hσ_pos.le hσx _)]
    exact (hσx.2 (w_any.grad x)).2
  have hCharge_ae : ∀ᵐ t ∂volume.restrict (Ioo 0 T), I_tot t = I_s t + I_n t := by
    filter_upwards [hTDGL2, ae_restrict_mem measurableSet_Ioo] with t htdgl2 hmem
    have ht : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2.le⟩
    obtain ⟨B_A, hBA_nn, hBA_le⟩ := hA_bd t ht
    let Ct : GLCoeffs d D.Ω := {
      C with
      A := A t, A_bound := B_A, A_bound_nonneg := hBA_nn,
      A_meas := hA_meas t ht, A_ae_le := hBA_le
    }
    have hI_Js := integrable_supercurrent_dot Ct (ψ t) w.memLp_grad
    have hI_Jn : Integrable (fun x => matInnerR (σ x) (w.grad x) (E t x)) (volume.restrict D.Ω) := by
      refine ((hI_wΦ t ht).neg.sub (hI_wdA t ht)).congr (ae_of_all _ fun x => ?_)
      dsimp only [E, Pi.neg_apply, Pi.sub_apply]
      have hv : (fun i => -((Φ_el t).grad x i) - dA t x i) =
          fun i => (-1 : ℝ) * (Φ_el t).grad x i + (-1 : ℝ) * dA t x i := by ext i; ring
      rw [hv, matInnerR_add_right, matInnerR_smul_right, matInnerR_smul_right]; ring
    have hI_Js_any := integrable_supercurrent_dot Ct (ψ t) w_any.memLp_grad
    have hI_Jn_any : Integrable (fun x => matInnerR (σ x) (w_any.grad x) (E t x)) (volume.restrict D.Ω) := by
      have hE_meas : ∀ j : Fin d, AEStronglyMeasurable (fun x => E t x j) (volume.restrict D.Ω) := by
        intro j
        have hdAj : AEStronglyMeasurable (fun x => dA t x j) (volume.restrict D.Ω) :=
          ((PiLp.continuous_apply 2 _ j).comp_aestronglyMeasurable (hdA_lp t).aestronglyMeasurable)
        exact ((Φ_el t).memLp_grad j).aestronglyMeasurable.neg.sub hdAj
      have hm : AEStronglyMeasurable (fun x => matInnerR (σ x) (w_any.grad x) (E t x)) (volume.restrict D.Ω) := by
        unfold matInnerR
        refine Finset.aestronglyMeasurable_fun_sum Finset.univ fun i _ =>
          Finset.aestronglyMeasurable_fun_sum Finset.univ fun j _ =>
            ((w_any.memLp_grad i).aestronglyMeasurable.mul (hσ_m i j)).mul (hE_meas j)
      refine ((hI_wany_σ.add (hI_E t ht)).const_mul (1 / 2 : ℝ)).mono' hm ?_
      filter_upwards [hσ_ell] with x hσx
      rw [Real.norm_eq_abs]
      have hcs := matInnerR_sq_le hσ_pos.le hσx (w_any.grad x) (E t x)
      have h1 := matNormSqR_nonneg hσ_pos.le hσx (w_any.grad x)
      have h2 := matNormSqR_nonneg hσ_pos.le hσx (E t x)
      have hsq : |matInnerR (σ x) (w_any.grad x) (E t x)| ^ 2 ≤
          ((1 / 2 : ℝ) * (matNormSqR (σ x) (w_any.grad x) + matNormSqR (σ x) (E t x))) ^ 2 := by
        rw [sq_abs]
        nlinarith [sq_nonneg (matNormSqR (σ x) (w_any.grad x) - matNormSqR (σ x) (E t x))]
      dsimp only [Pi.add_apply]
      nlinarith [abs_nonneg (matInnerR (σ x) (w_any.grad x) (E t x))]
    have hI_w_tot : Integrable (fun x => vecDotR (w.grad x) (fun i => supercurrent C.M (A t) (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i))
        (volume.restrict D.Ω) := by
      refine (hI_Js.add hI_Jn).congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; unfold vecDotR normalCurrent matInnerR
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hI_any_tot : Integrable (fun x => vecDotR (w_any.grad x) (fun i => supercurrent C.M (A t) (ψ t).val (ψ t).grad x i + normalCurrent σ (E t) x i))
        (volume.restrict D.Ω) := by
      refine (hI_Js_any.add hI_Jn_any).congr (ae_of_all _ fun x => ?_)
      dsimp only [Pi.add_apply]; unfold vecDotR normalCurrent matInnerR
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    have hcc := htdgl2 (w_any.sub w).toWeakH1R hζ_van
    have hdiff_eq : tdglTotalCurrent D.Ω C.M σ (A t) (E t) (ψ t).toWeakH1C w_any.toWeakH1R -
        tdglTotalCurrent D.Ω C.M σ (A t) (E t) (ψ t).toWeakH1C w.toWeakH1R = 0 := by
      unfold tdglTotalCurrent
      rw [← integral_sub hI_any_tot hI_w_tot]
      convert hcc using 1
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold vecDotR
      change (∑ i, w_any.grad x i * _) - (∑ i, w.grad x i * _) = ∑ i, (w_any.grad x i - w.grad x i) * _
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring
    have hIw_eq : tdglTotalCurrent D.Ω C.M σ (A t) (E t) (ψ t).toWeakH1C w.toWeakH1R = I_s t + I_n t := by
      dsimp only [I_s, I_n, tdglTotalCurrent]
      rw [← integral_add hI_Js hI_Jn]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      unfold vecDotR normalCurrent matInnerR
      simp_rw [mul_add, Finset.sum_add_distrib, Finset.mul_sum]
      congr 1; refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
    dsimp only [I_tot]; linarith
  have hIn_eq : ∀ t ∈ Icc (0 : ℝ) T, I_n t = V t * G - ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x) := by
    intro t ht
    have hohm := tdgl_ohmic_potential_identity hσ_ell hw_harm (Φ_el t) (hΦ0 t ht) (hΦ1 t ht) (hI_wΦ t ht) hI_ww
    have hsplit : I_n t = -(∫ x in D.Ω, matInnerR (σ x) (w.grad x) ((Φ_el t).grad x)) -
        (∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) := by
      dsimp only [I_n, E]
      have hsub := integral_sub (hI_wΦ t ht).neg (hI_wdA t ht)
      dsimp only [Pi.neg_apply, Pi.sub_apply] at hsub
      rw [← integral_neg, ← hsub]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      have hv : (fun i => -((Φ_el t).grad x i) - dA t x i) =
          fun i => (-1 : ℝ) * (Φ_el t).grad x i + (-1 : ℝ) * dA t x i := by ext i; ring
      rw [hv, matInnerR_add_right, matInnerR_smul_right, matInnerR_smul_right]; ring
    linarith
  have hInt_In : IntervalIntegrable I_n volume 0 T := by
    refine ((hInt_V.mul_const G).sub hInt_dA).congr fun t ht => ?_
    rw [Set.uIoc_of_le hT.le] at ht
    exact (hIn_eq t ⟨ht.1.le, ht.2⟩).symm
  have hFA_zero := magnetic_flux_integral_eq_zero hσ_pos hσ_le hT hσ_m hσ_ell w.grad w.memLp_grad
    A dA hA_lp hdA_lp hA_cont hdA_mem hw_A hA_per
  have hIn_avg : timeAvg T I_n = timeAvg T V * G := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I_n t =
        ∫ t in (0 : ℝ)..T, (V t * G - ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) :=
      intervalIntegral.integral_congr fun t ht => hIn_eq t (by rwa [Set.uIcc_of_le hT.le] at ht)
    rw [hcongr, intervalIntegral.integral_sub (hInt_V.mul_const G) hInt_dA, hFA_zero, sub_zero,
        intervalIntegral.integral_mul_const]; ring
  have hCons_avg : timeAvg T I_tot = timeAvg T I_s + timeAvg T I_n := by
    unfold timeAvg
    have hcongr : ∫ t in (0 : ℝ)..T, I_tot t = ∫ t in (0 : ℝ)..T, (I_s t + I_n t) := by
      rw [intervalIntegral.integral_of_le hT.le, intervalIntegral.integral_of_le hT.le,
          ← restrict_Ioo_eq_restrict_Ioc]
      exact integral_congr_ae hCharge_ae
    rw [hcongr, intervalIntegral.integral_add hInt_Is hInt_In]; ring
  have ⟨hfl1, hfl2, hfl3⟩ := tdgl_normal_current_floors hCons_avg hIs_bd
  rw [hIn_avg] at hfl1 hfl2 hfl3
  have hV1 : R_n * (timeAvg T I_tot - I_bound) ≤ timeAvg T V := by
    have := mul_le_mul_of_nonneg_left hfl1 hRn_pos.le
    have h1 : R_n * (timeAvg T V * G) = timeAvg T V := by
      rw [show R_n = G⁻¹ from rfl]; field_simp [hG_pos.ne']
    linarith
  have hV2 : R_n * max (|timeAvg T I_tot| - I_bound) 0 ≤ |timeAvg T V| := by
    have := mul_le_mul_of_nonneg_left hfl2 hRn_pos.le
    have h1 : R_n * |timeAvg T V * G| = |timeAvg T V| := by
      rw [abs_mul, abs_of_pos hG_pos, show R_n = G⁻¹ from rfl]; field_simp [hG_pos.ne']
    linarith
  have hI_in : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (E t x)) (volume.restrict D.Ω) := by
    intro t ht
    refine ((hI_wΦ t ht).neg.sub (hI_wdA t ht)).congr (ae_of_all _ fun x => ?_)
    dsimp only [E, Pi.neg_apply, Pi.sub_apply]
    have hv : (fun i => -((Φ_el t).grad x i) - dA t x i) =
        fun i => (-1 : ℝ) * (Φ_el t).grad x i + (-1 : ℝ) * dA t x i := by ext i; ring
    rw [hv, matInnerR_add_right, matInnerR_smul_right, matInnerR_smul_right]; ring
  have hCS := space_time_cauchy_schwarz hσ_pos hT hσ_ell w.grad E hI_ww hI_in hI_E hInt_In hInt_PJ
  rw [show (∫ x in D.Ω, matNormSqR (σ x) (w.grad x)) = G from rfl, hIn_avg] at hCS
  have hJ1 : (timeAvg T V) ^ 2 / R_n ≤ timeAvg T P_Joule := by
    have h1 : (timeAvg T V * G) ^ 2 = G * ((timeAvg T V) ^ 2 / R_n) := by
      rw [show R_n = G⁻¹ from rfl]; field_simp [hG_pos.ne']
    rw [h1] at hCS; exact le_of_mul_le_mul_left hCS hG_pos
  have hJ2 : R_n * (max (|timeAvg T I_tot| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
    have h1 : R_n * (timeAvg T V * G) ^ 2 = (timeAvg T V) ^ 2 / R_n := by
      rw [show R_n = G⁻¹ from rfl]; field_simp [hG_pos.ne']
    have h2 := mul_le_mul_of_nonneg_left hfl3 hRn_pos.le
    linarith
  exact ⟨hψ_le, hV1, hV2, hJ1, hJ2⟩

end SuperconductorCurrentLaw
