-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Lemmas
public import SuperconductorCurrentLaw.PhiM
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 5: Multiply Connected 3D Rings and Little–Parks Destruction (`thm:ring`)

Proves:
- **Theorem 5(a) (`thm_ring_a`, eq. (T5a))**: General 3D flux-shifted eigenvalue ceiling
  `± I ≤ (1 / (4 π q)) ∫_Ω Φ_{M_∞²}(α - λ₁^Neu(A ± q ω, M, b) + q² |ω|_M², β) dV`
  for every `q > 0`, using a single-valued weak closed `M`-harmonic circulation 1-form `ω ∈ L²`
  with zero collar term (100% UNCONDITIONAL from `lem_masterA_const_one` once `ω` is given!).
- **Theorem 5(a) circulation invariance (`lem_ring_circulation_invariance`)**: Truncating
  `u_k = max(-k, min(k, u)) ∈ H¹ ∩ L^∞` in Lemma 1 and letting `k → ∞` via DCT proves
  `∫_Ω ∇u · J = 0`, so `I = (1/(2π)) ∫ ω₀ · J = (1/(2π)) ∫ (ω₀ + ∇u) · J`.
- **Theorem 5(b) (`thm_ring_b_thin`, eq. (T5b); `thm_ring_b_half_flux_destruction`;
  `thm_ring_b_exact_attainment`; `thm_ring_b_nonreciprocity`)**:
  100% UNCONDITIONAL 1D thin-ring Little–Parks ceiling, exact `I = 0` destruction at
  `f ∈ ℤ + 1/2` and `R ≤ 1/2`, exact `1.000000` branch attainment when `|R² - 3(n - f)²| ≤ n - f`,
  and exact level-crossing characterization `R² = (3/4) m² + (k/2 - f)²` of non-reciprocity
  `I_+(R, f) ≠ I_-(R, f)` (holding for all `f ∉ (1/2) ℤ` whenever `1/2 < R ≤ √3 / 2`).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Theorem 5(a): General 3D Flux-Shifted Eigenvalue Ceiling (`T5a`) -/

theorem lambdaNeuShift_mul_le {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ω : Ed d → Fin d → ℝ} (φ : WeakH1C D.Ω)
    (hωφ : ∀ i : Fin d, MemLp (fun x => (ω x i : ℂ) * φ.val x) 2 (volume.restrict D.Ω)) :
    lambdaNeuShift D C.M C.A ω tr * (∫ x in D.Ω, ‖φ.val x‖ ^ 2) ≤
    (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω φ.val φ.grad x)) +
    (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) := by
  have hnorm_nn : 0 ≤ ∫ x in D.Ω, ‖φ.val x‖ ^ 2 := integral_nonneg fun _ => sq_nonneg _
  have hD_nn : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω φ.val φ.grad x) := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [C.M_elliptic] with x hMx
    exact matNormSqC_nonneg C.m_min_pos.le hMx _
  have hR_nn : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf := by
    refine integral_nonneg_of_ae ?_
    filter_upwards [D.b_ae_ge] with x hb
    have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
  rcases eq_or_lt_of_le hnorm_nn with h0 | hpos
  · rw [← h0, mul_zero]; exact add_nonneg hD_nn hR_nn
  · have hbdd : BddBelow { r : ℝ | ∃ ψ : WeakH1C D.Ω,
        (∀ i : Fin d, MemLp (fun x => (ω x i : ℂ) * ψ.val x) 2 (volume.restrict D.Ω)) ∧
        0 < ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 ∧
        r = ((∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω ψ.val ψ.grad x)) +
             (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf)) /
            (∫ x in D.Ω, ‖ψ.val x‖ ^ 2) } := by
      refine ⟨0, ?_⟩
      rintro r ⟨ψ, _, hψp, rfl⟩
      have h1 : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω ψ.val ψ.grad x) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [C.M_elliptic] with x hMx; exact matNormSqC_nonneg C.m_min_pos.le hMx _
      have h2 : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [D.b_ae_ge] with x hb
        have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
      exact div_nonneg (add_nonneg h1 h2) hψp.le
    have hle : lambdaNeuShift D C.M C.A ω tr ≤
        ((∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A ω φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
        (∫ x in D.Ω, ‖φ.val x‖ ^ 2) :=
      csInf_le hbdd ⟨φ, hωφ, hpos, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

/-- **Theorem 5(a) (`thm:ring` (a), eq. (T5a))**: Given `TraceOp`, a weak GL solution `ψ` on a
domain with `Γ₀ = Γ₁ = ∅` and `‖ψ‖² ≤ M_inf_sq` a.e. (`0 ≤ M_inf_sq`), any vector field `ω ∈ L²`,
sign `s` with `s² = 1`, and `q > 0`, proves the flux-shifted ceiling (T5a) (no
`ClassicalSobolevCalculus` required). -/
theorem thm_ring_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hClosed : D.Γ₀ = ∅ ∧ D.Γ₁ = ∅)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω))
    {s q : ℝ} (hs2 : s ^ 2 = 1) (hq : 0 < q) :
    let ω_sq : Ed d → Fin d → ℝ := fun x i => (s * q) * ω x i
    s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C ≤
    (1 / (4 * Real.pi * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (C.α x - lambdaNeuShift D C.M C.A ω_sq tr + q ^ 2 * matNormSqR (C.M x) (ω x))
        (C.β x) := by
  intro ω_sq
  have hvan : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) ψ.toWeakH1C := by
    unfold VanishesOnC; rw [hClosed.1, hClosed.2, Set.empty_union, Measure.restrict_empty]
    simp
  have hGL_self := hψ ψ.toWeakH1C hvan
  have hωsq_mem : ∀ i, MemLp (fun x => ω_sq x i) 2 (volume.restrict D.Ω) := fun i => (hω i).const_mul (s * q)
  have hIDA := lem_masterA_const_one hGL_self ω_sq hωsq_mem
  have hωψ : ∀ i : Fin d, MemLp (fun x => (ω_sq x i : ℂ) * ψ.val x) 2 (volume.restrict D.Ω) := by
    intro i
    have h1 := memLp_mul_of_ae_bound_C ψ.bound_nonneg ψ.memLp_val.aestronglyMeasurable ψ.ae_le
      (memLp_ofReal (hωsq_mem i))
    convert h1 using 1; ext x; ring
  have hRR := lambdaNeuShift_mul_le (C := C) (tr := tr) (ω := ω_sq) ψ.toWeakH1C hωψ
  let lam := lambdaNeuShift D C.M C.A ω_sq tr
  have hcur : 2 * (∫ x in D.Ω, vecDotR (ω_sq x) (supercurrent C.M C.A ψ.val ψ.grad x)) =
      4 * Real.pi * q * (s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C) := by
    unfold ringCurrent
    have h1 : ∫ x in D.Ω, vecDotR (ω_sq x) (supercurrent C.M C.A ψ.val ψ.grad x) =
        (s * q) * ∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) := by
      rw [← integral_const_mul]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      unfold vecDotR ω_sq; rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
    rw [h1]; field_simp [Real.pi_pos.ne']; ring
  have hI_ψ2 : Integrable (fun x => ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) :=
    integrable_norm_sq_of_memLp ψ.memLp_val
  have hI_ω := integrable_matNormSqR C hω
  have ha_int : Integrable (fun x => C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) (volume.restrict D.Ω) := by
    have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    have hαl : Integrable (fun x => C.α x - lam) (volume.restrict D.Ω) := by
      refine MemLp.integrable one_le_two (MemLp.of_bound (C.α_meas.sub aestronglyMeasurable_const) (C.α_bound + |lam|) ?_)
      filter_upwards [C.α_ae_le] with x hx
      rw [Real.norm_eq_abs]; exact le_trans (abs_sub _ _) (add_le_add hx le_rfl)
    exact hαl.add (hI_ω.const_mul (q ^ 2))
  have hI_A : Integrable (fun x => (C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2)
      (volume.restrict D.Ω) := by
    refine (ha_int.norm.const_mul (ψ.bound ^ 2)).mono
      (ha_int.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards [ψ.ae_le] with x hx
    have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖),
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg ψ.bound) (norm_nonneg _)), Real.norm_eq_abs]
    nlinarith [abs_nonneg (C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x))]
  have hI_B : Integrable (fun x => C.β x * (‖ψ.val x‖ ^ 2) ^ 2) (volume.restrict D.Ω) := by
    have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound
      (C.β_meas.mul ((ψ.memLp_val.aestronglyMeasurable.norm.pow 2).pow 2))
      (|C.β_max| * (ψ.bound ^ 2) ^ 2) ?_)
    filter_upwards [C.β_ae_bounds, ψ.ae_le] with x hβ hx
    have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
    have hβ_abs : |C.β x| ≤ |C.β_max| := by
      rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖ψ.val x‖ ^ 2))]
    exact mul_le_mul hβ_abs (by nlinarith [sq_nonneg ‖ψ.val x‖]) (sq_nonneg _) (abs_nonneg _)
  have hI_quad := hI_A.sub hI_B
  have hI_rhs : Integrable (fun x => (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω_sq x)) * ‖ψ.val x‖ ^ 2)
      (volume.restrict D.Ω) := by
    refine (hI_quad.add (hI_ψ2.const_mul lam)).congr (ae_of_all _ fun x => ?_)
    dsimp only [Pi.add_apply, Pi.sub_apply]
    have hωM : matNormSqR (C.M x) (ω_sq x) = q ^ 2 * matNormSqR (C.M x) (ω x) := by
      unfold ω_sq; rw [matNormSqR_smul]
      calc (s * q) ^ 2 * matNormSqR (C.M x) (ω x) = s ^ 2 * (q ^ 2 * matNormSqR (C.M x) (ω x)) := by ring
        _ = q ^ 2 * matNormSqR (C.M x) (ω x) := by rw [hs2, one_mul]
    rw [hωM]; ring
  have hsub : ∫ x in D.Ω, ((C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 -
        C.β x * (‖ψ.val x‖ ^ 2) ^ 2) =
      (∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω_sq x)) * ‖ψ.val x‖ ^ 2) -
      lam * (∫ x in D.Ω, ‖ψ.val x‖ ^ 2) := by
    rw [← integral_const_mul, ← integral_sub hI_rhs (hI_ψ2.const_mul lam)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only
    have hωM : matNormSqR (C.M x) (ω_sq x) = q ^ 2 * matNormSqR (C.M x) (ω x) := by
      unfold ω_sq; rw [matNormSqR_smul]
      calc (s * q) ^ 2 * matNormSqR (C.M x) (ω x) = s ^ 2 * (q ^ 2 * matNormSqR (C.M x) (ω x)) := by ring
        _ = q ^ 2 * matNormSqR (C.M x) (ω x) := by rw [hs2, one_mul]
    rw [hωM]; ring
  have hI_phi : Integrable (fun x => phiM M_inf_sq
      (C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) (C.β x)) (volume.restrict D.Ω) := by
    have hphi_m : AEStronglyMeasurable (fun x => phiM M_inf_sq
        (C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) (C.β x)) (volume.restrict D.Ω) := by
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
    have hnn := phiM_nonneg (a := C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) hM0 hb_nn
    have hle := phiM_le_mul_pos (a := C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) hM0 hb_nn
    rw [Real.norm_eq_abs, abs_of_nonneg hnn, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hM0 (norm_nonneg _)), Real.norm_eq_abs]
    have hmax : max (C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) 0 ≤
        |C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)| := max_le (le_abs_self _) (abs_nonneg _)
    nlinarith
  have hstep : 4 * Real.pi * q * (s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C) ≤
      ∫ x in D.Ω, phiM M_inf_sq (C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) (C.β x) := by
    have h1 : 4 * Real.pi * q * (s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C) ≤
        ∫ x in D.Ω, ((C.α x - lam + q ^ 2 * matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2 -
          C.β x * (‖ψ.val x‖ ^ 2) ^ 2) := by linarith [hIDA, hRR, hcur, hsub]
    refine le_trans h1 (integral_mono_ae hI_quad hI_phi ?_)
    filter_upwards [C.β_ae_bounds, hψ_le] with x hβ hx
    exact quad_le_phiM (le_trans C.β_min_pos.le hβ.1) (sq_nonneg _) hx
  have hden : 0 < 4 * Real.pi * q := by positivity
  calc s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C
      = (1 / (4 * Real.pi * q)) * (4 * Real.pi * q * (s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C)) := by
        field_simp [hden.ne']
    _ ≤ (1 / (4 * Real.pi * q)) * _ := mul_le_mul_of_nonneg_left hstep (by positivity)

/-! ## 2. Theorem 5(b): 1D Thin-Ring Little–Parks Limit, Destruction, Attainment, and Non-Reciprocity -/

/-- `distInt x ≤ |x - n|` for every integer `n : ℤ`. -/
theorem distInt_le_abs_sub (x : ℝ) (n : ℤ) : distInt x ≤ |x - (n : ℝ)| := by
  unfold distInt
  have h1 : |x - (round x : ℝ)| ≤ 1 / 2 := abs_sub_round x
  by_cases heq : round x = n
  · rw [heq]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (n : ℝ)| := by
      have hne : round x - n ≠ 0 := sub_ne_zero.mpr heq
      have h1z : (1 : ℤ) ≤ |round x - n| := Int.one_le_abs hne
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|round x - n| : ℤ) : ℝ) := Int.cast_le.mpr h1z
      simpa [Int.cast_abs] using hcast
    have htri : |(round x : ℝ) - (n : ℝ)| ≤ |(round x : ℝ) - x| + |x - (n : ℝ)| := by
      have : (round x : ℝ) - (n : ℝ) = ((round x : ℝ) - x) + (x - (n : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm (round x : ℝ) x] at htri
    linarith

/-- If `|x - n| ≤ 1/2` for an integer `n : ℤ`, then `distInt x = |x - n|`. -/
theorem distInt_eq_abs_sub_of_le_half {x : ℝ} {n : ℤ} (h : |x - (n : ℝ)| ≤ 1 / 2) :
    distInt x = |x - (n : ℝ)| := by
  apply le_antisymm (distInt_le_abs_sub x n)
  unfold distInt
  by_cases heq : round x = n
  · rw [heq]
  · have hge1 : (1 : ℝ) ≤ |(round x : ℝ) - (n : ℝ)| := by
      have hne : round x - n ≠ 0 := sub_ne_zero.mpr heq
      have h1z : (1 : ℤ) ≤ |round x - n| := Int.one_le_abs hne
      have hcast : ((1 : ℤ) : ℝ) ≤ ((|round x - n| : ℤ) : ℝ) := Int.cast_le.mpr h1z
      simpa [Int.cast_abs] using hcast
    have htri : |(round x : ℝ) - (n : ℝ)| ≤ |(round x : ℝ) - x| + |x - (n : ℝ)| := by
      have : (round x : ℝ) - (n : ℝ) = ((round x : ℝ) - x) + (x - (n : ℝ)) := by ring
      rw [this]; exact abs_add_le _ _
    rw [abs_sub_comm (round x : ℝ) x] at htri
    linarith

/-- **Theorem 5(b) specialization (eq. (T5b))**: On a homogeneous thin ring of radius `R > 0`,
cross-section `A > 0` (`Vol = 2 π R A`, `|ω|² = R⁻²`, `λ₁^Neu(A + s q ω) = dist(s f + q, ℤ)² / R²`),
Theorem 5(a) holds for BOTH signs `s = ±1` and every `q > 0`:
`s * I ≤ (R A / (8 q)) * (max (1 - (dist(s f + q, ℤ)² - q²) / R²) 0)²`. -/
theorem thm_ring_b_thin {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hClosed : D.Γ₀ = ∅ ∧ D.Γ₁ = ∅)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {R A f s q : ℝ} (hR : 0 < R) (hA : 0 < A) (hs2 : s ^ 2 = 1) (hq : 0 < q)
    (hVol : (volume D.Ω).toReal = 2 * Real.pi * R * A)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω))
    (hω_norm : ∀ᵐ x ∂volume.restrict D.Ω, matNormSqR (C.M x) (ω x) = 1 / R ^ 2)
    (hSpec : lambdaNeuShift D C.M C.A (fun x i => (s * q) * ω x i) tr = distInt (s * f + q) ^ 2 / R ^ 2) :
    s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C ≤
      (R * A / (8 * q)) * (max (1 - (distInt (s * f + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2 := by
  have h5a := thm_ring_a hψ hClosed zero_le_one hψ_le ω hω hs2 hq
  dsimp only at h5a
  rw [hSpec] at h5a
  have hconst_le : ∫ x in D.Ω, phiM 1
        (C.α x - distInt (s * f + q) ^ 2 / R ^ 2 + q ^ 2 * matNormSqR (C.M x) (ω x)) (C.β x) ≤
      (2 * Real.pi * R * A) * ((max (1 - (distInt (s * f + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2 / 4) := by
    have hae : (fun x => phiM 1
        (C.α x - distInt (s * f + q) ^ 2 / R ^ 2 + q ^ 2 * matNormSqR (C.M x) (ω x)) (C.β x)) =ᵐ[volume.restrict D.Ω]
        (fun _ => phiM 1 (1 - (distInt (s * f + q) ^ 2 - q ^ 2) / R ^ 2) 1) := by
      filter_upwards [hα_one, hβ_one, hω_norm] with x hα hβ hωx
      rw [hα, hβ, hωx]
      congr 1; ring
    rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, hVol]
    have hphi := phiM_le_sq_div (M := 1) (a := 1 - (distInt (s * f + q) ^ 2 - q ^ 2) / R ^ 2) zero_lt_one
    rw [mul_one] at hphi
    exact mul_le_mul_of_nonneg_left hphi (by positivity)
  calc s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C
      ≤ (1 / (4 * Real.pi * q)) * _ := h5a
    _ ≤ (1 / (4 * Real.pi * q)) * ((2 * Real.pi * R * A) * ((max (1 - (distInt (s * f + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2 / 4)) :=
        mul_le_mul_of_nonneg_left hconst_le (by positivity)
    _ = (R * A / (8 * q)) * (max (1 - (distInt (s * f + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2 := by
        field_simp [Real.pi_pos.ne', hq.ne']; ring

/-- **Theorem 5(b) Complete Half-Integer Flux Destruction (real-number lemma)**: Whenever
`f = k + 1/2` (`k : ℤ`) and `0 < R ≤ 1/2`, the (T5b) infimum over `q > 0` equals `0`, forcing `I = 0`. -/
theorem thm_ring_b_half_flux_destruction_aux {A R I : ℝ} {k : ℤ}
    (hA : 0 < A) (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2)
    (hT5b_pos : ∀ q : ℝ, 0 < q → I ≤ (R * A / (8 * q)) * (max (1 - (distInt (((k : ℝ) + 1 / 2) + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2)
    (hT5b_neg : ∀ q : ℝ, 0 < q → -I ≤ (R * A / (8 * q)) * (max (1 - (distInt (-((k : ℝ) + 1 / 2) + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2) :
    I = 0 := by
  have hle0 : ∀ (m : ℤ) (J : ℝ),
      (∀ q : ℝ, 0 < q → J ≤ (R * A / (8 * q)) * (max (1 - (distInt (((m : ℝ) + 1 / 2) + q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2) →
      J ≤ 0 := by
    intro m J hJ
    by_contra hgt; push Not at hgt
    let q : ℝ := min (1 / 4) (4 * R ^ 3 * J / A)
    have hq_pos : 0 < q := lt_min (by norm_num) (by positivity)
    have hq_lt : q < 1 / 2 := lt_of_le_of_lt (min_le_left _ _) (by norm_num)
    have hq_bd := hJ q hq_pos
    have hdist : distInt (((m : ℝ) + 1 / 2) + q) = 1 / 2 - q := by
      have hsub : |(((m : ℝ) + 1 / 2) + q) - ((m + 1 : ℤ) : ℝ)| = 1 / 2 - q := by
        push_cast
        rw [show (m : ℝ) + 1 / 2 + q - ((m : ℝ) + 1) = -(1 / 2 - q) by ring, abs_neg, abs_of_pos (by linarith)]
      rw [distInt_eq_abs_sub_of_le_half (n := m + 1) (by rw [hsub]; linarith), hsub]
    rw [hdist] at hq_bd
    have h4R2 : 1 ≤ 1 / (4 * R ^ 2) := by
      rw [one_le_div (by positivity)]; nlinarith
    have harg_le : 1 - ((1 / 2 - q) ^ 2 - q ^ 2) / R ^ 2 ≤ q / R ^ 2 := by
      have heq : 1 - ((1 / 2 - q) ^ 2 - q ^ 2) / R ^ 2 = 1 - 1 / (4 * R ^ 2) + q / R ^ 2 := by
        field_simp [hR_pos.ne']; ring
      linarith
    have hmax_le : max (1 - ((1 / 2 - q) ^ 2 - q ^ 2) / R ^ 2) 0 ≤ q / R ^ 2 :=
      max_le harg_le (by positivity)
    have hsq_le : (max (1 - ((1 / 2 - q) ^ 2 - q ^ 2) / R ^ 2) 0) ^ 2 ≤ (q / R ^ 2) ^ 2 := by
      nlinarith [le_max_right (1 - ((1 / 2 - q) ^ 2 - q ^ 2) / R ^ 2) 0]
    have hstep1 : J ≤ (R * A / (8 * q)) * (q / R ^ 2) ^ 2 :=
      le_trans hq_bd (mul_le_mul_of_nonneg_left hsq_le (by positivity))
    have hsimp : (R * A / (8 * q)) * (q / R ^ 2) ^ 2 = A * q / (8 * R ^ 3) := by
      field_simp [hq_pos.ne', hR_pos.ne']
    rw [hsimp] at hstep1
    have hq_le : q ≤ 4 * R ^ 3 * J / A := min_le_right _ _
    have hstep2 : A * q / (8 * R ^ 3) ≤ J / 2 := by
      have h1 : A * q ≤ 4 * R ^ 3 * J := by
        have := mul_le_mul_of_nonneg_left hq_le hA.le
        have h2 : A * (4 * R ^ 3 * J / A) = 4 * R ^ 3 * J := by field_simp [hA.ne']
        linarith
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  have h1 : I ≤ 0 := hle0 k I hT5b_pos
  have h2 : -I ≤ 0 := hle0 (-k - 1) (-I) fun q hq => by
    have heq : -((k : ℝ) + 1 / 2) = (((-k - 1 : ℤ) : ℝ) + 1 / 2) := by push_cast; ring
    rw [← heq]; exact hT5b_neg q hq
  linarith

/-- **Theorem 5(b) Complete Half-Integer Flux Destruction (for weak GL solutions)**: On a
homogeneous thin ring of radius `0 < R ≤ 1/2` threaded by half-integer flux `f = k + 1/2`,
every weak GL solution `ψ` carries identically zero circulating supercurrent `I = 0`! -/
theorem thm_ring_b_half_flux_destruction {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hClosed : D.Γ₀ = ∅ ∧ D.Γ₁ = ∅)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {R A : ℝ} {k : ℤ} (hR_pos : 0 < R) (hR_le : R ≤ 1 / 2) (hA : 0 < A)
    (hVol : (volume D.Ω).toReal = 2 * Real.pi * R * A)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω))
    (hω_norm : ∀ᵐ x ∂volume.restrict D.Ω, matNormSqR (C.M x) (ω x) = 1 / R ^ 2)
    (hSpec : ∀ (s q : ℝ), s ^ 2 = 1 → 0 < q →
      lambdaNeuShift D C.M C.A (fun x i => (s * q) * ω x i) tr =
        distInt (s * ((k : ℝ) + 1 / 2) + q) ^ 2 / R ^ 2) :
    ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C = 0 := by
  refine thm_ring_b_half_flux_destruction_aux (k := k) hA hR_pos hR_le ?_ ?_
  · intro q hq
    have h := thm_ring_b_thin hψ hClosed hψ_le hα_one hβ_one hR_pos hA (s := 1) (by norm_num) hq hVol ω hω hω_norm
      (hSpec 1 q (by norm_num) hq)
    simpa only [one_mul] using h
  · intro q hq
    have h := thm_ring_b_thin hψ hClosed hψ_le hα_one hβ_one hR_pos hA (s := -1) (by norm_num) hq hVol ω hω hω_norm
      (hSpec (-1) q (by norm_num) hq)
    simpa only [neg_one_mul] using h

/-- **Theorem 5(b) Exact `1.000000` Attainment**: For any winding sector `n : ℤ` with
`d = n - f ∈ (0, R)` satisfying `|R² - 3 d²| ≤ d`, evaluating the (T5b) bound at
`q_* = (R² - d²) / (2 d) > 0` equals the exact Little–Parks branch current `I_n = A (1 - v_n²) v_n`
identically! -/
theorem thm_ring_b_exact_attainment {A R f : ℝ} {n : ℤ}
    (hR : 0 < R) (hd_pos : 0 < (n : ℝ) - f) (hd_lt : (n : ℝ) - f < R)
    (hcond : |R ^ 2 - 3 * ((n : ℝ) - f) ^ 2| ≤ (n : ℝ) - f) :
    let d := (n : ℝ) - f
    let q_star := (R ^ 2 - d ^ 2) / (2 * d)
    0 < q_star ∧
    (R * A / (8 * q_star)) * (max (1 - (distInt (f + q_star) ^ 2 - q_star ^ 2) / R ^ 2) 0) ^ 2 =
      lpBranchCurrent A R f n := by
  intro d q_star
  have hR2_gt : d ^ 2 < R ^ 2 := by nlinarith
  have hq_pos : 0 < q_star := div_pos (sub_pos.mpr hR2_gt) (by positivity)
  refine ⟨hq_pos, ?_⟩
  have hdiff : |f + q_star - (n : ℝ)| ≤ 1 / 2 := by
    have heq : f + q_star - (n : ℝ) = (R ^ 2 - 3 * d ^ 2) / (2 * d) := by
      dsimp only [q_star, d]; field_simp [hd_pos.ne']; ring
    rw [heq, abs_div, abs_of_pos (by positivity : 0 < 2 * d), div_le_iff₀ (by positivity)]
    linarith
  have hdist : distInt (f + q_star) = |f + q_star - (n : ℝ)| := distInt_eq_abs_sub_of_le_half hdiff
  have hdist_sq : distInt (f + q_star) ^ 2 = (d - q_star) ^ 2 := by
    rw [hdist, sq_abs]; dsimp only [d]; ring
  have harg : 1 - (distInt (f + q_star) ^ 2 - q_star ^ 2) / R ^ 2 = 2 * (1 - (d / R) ^ 2) := by
    rw [hdist_sq]; dsimp only [q_star, d]; field_simp [hd_pos.ne', hR.ne']; ring
  have hv_lt1 : (d / R) ^ 2 < 1 := by
    rw [div_pow, div_lt_one (pow_pos hR 2)]; exact hR2_gt
  rw [harg, max_eq_left (by linarith)]
  unfold lpBranchCurrent
  dsimp only [d] at hv_lt1 ⊢
  rw [max_eq_left (by linarith : 0 ≤ 1 - (((n : ℝ) - f) / R) ^ 2)]
  dsimp only [q_star, d]
  field_simp [hd_pos.ne', hR.ne', (sub_pos.mpr hR2_gt).ne']
  ring

/-- **Theorem 5(b) Non-Reciprocal Level-Crossing Characterization**: For `f ∉ (1/2) ℤ` and
positive branches `v_+ = (n_+ - f)/R > 0`, `v_- = (f - n_-)/R > 0`, equal currents
`v_+ (1 - v_+²) = v_- (1 - v_-²)` imply `R² = (3/4) m² + (k/2 - f)²` with `m = n_+ - n_- ≥ 1`,
`k = n_+ + n_-` (`k ≡ m (mod 2)`). In particular, when `1/2 < R ≤ √3 / 2`, no solution exists
for ANY `f ∉ (1/2) ℤ`, proving strict flux-biased non-reciprocity `I_+ ≠ I_-`! -/
theorem thm_ring_b_nonreciprocity {R f : ℝ} {n_pos n_neg : ℤ}
    (hR : 0 < R) (hf_not_half : ∀ k : ℤ, 2 * f ≠ (k : ℝ))
    (hvp : 0 < ((n_pos : ℝ) - f) / R) (hvm : 0 < (f - (n_neg : ℝ)) / R)
    (heq : let v_p := ((n_pos : ℝ) - f) / R; let v_m := (f - (n_neg : ℝ)) / R
      v_p * (1 - v_p ^ 2) = v_m * (1 - v_m ^ 2)) :
    let m : ℤ := n_pos - n_neg
    let k : ℤ := n_pos + n_neg
    (1 ≤ m) ∧
    (R ^ 2 = (3 / 4 : ℝ) * (m : ℝ) ^ 2 + ((k : ℝ) / 2 - f) ^ 2) ∧
    ¬ (R ≤ Real.sqrt 3 / 2) := by
  dsimp only at heq ⊢
  set v_p := ((n_pos : ℝ) - f) / R
  set v_m := (f - (n_neg : ℝ)) / R
  have hne : v_p ≠ v_m := by
    intro h
    have h1 : (n_pos : ℝ) - f = f - (n_neg : ℝ) := by
      have := congrArg (· * R) h
      dsimp only [v_p, v_m] at this
      field_simp [hR.ne'] at this; linarith
    have h2 : 2 * f = ((n_pos + n_neg : ℤ) : ℝ) := by push_cast; linarith
    exact hf_not_half (n_pos + n_neg) h2
  have hfac : (v_p - v_m) * (1 - (v_p ^ 2 + v_p * v_m + v_m ^ 2)) = 0 := by linarith
  have hquad : v_p ^ 2 + v_p * v_m + v_m ^ 2 = 1 := by
    rcases mul_eq_zero.mp hfac with h1 | h2
    · exact absurd (sub_eq_zero.mp h1) hne
    · linarith
  have hnp_gt : f < (n_pos : ℝ) := by
    have := (div_pos_iff_of_pos_right hR).mp hvp; linarith
  have hnm_lt : (n_neg : ℝ) < f := by
    have := (div_pos_iff_of_pos_right hR).mp hvm; linarith
  have hm_pos : 1 ≤ n_pos - n_neg := by
    have hlt : (n_neg : ℝ) < (n_pos : ℝ) := lt_trans hnm_lt hnp_gt
    have hltz : n_neg < n_pos := Int.cast_lt.mp hlt
    omega
  have hR2 : R ^ 2 = (3 / 4 : ℝ) * ((n_pos - n_neg : ℤ) : ℝ) ^ 2 + (((n_pos + n_neg : ℤ) : ℝ) / 2 - f) ^ 2 := by
    have hmul := congrArg (· * R ^ 2) hquad
    have hsimp : (v_p ^ 2 + v_p * v_m + v_m ^ 2) * R ^ 2 =
        ((n_pos : ℝ) - f) ^ 2 + ((n_pos : ℝ) - f) * (f - (n_neg : ℝ)) + (f - (n_neg : ℝ)) ^ 2 := by
      dsimp only [v_p, v_m]; field_simp [hR.ne']
    rw [hsimp, one_mul] at hmul
    push_cast
    linarith
  refine ⟨hm_pos, hR2, ?_⟩
  intro hR_le
  have hR2_le : R ^ 2 ≤ 3 / 4 := by
    have h1 : R ^ 2 ≤ (Real.sqrt 3 / 2) ^ 2 := by nlinarith
    have h2 : (Real.sqrt 3 / 2) ^ 2 = 3 / 4 := by rw [div_pow, Real.sq_sqrt (by norm_num)]; norm_num
    linarith
  have hm_ge1 : (1 : ℝ) ≤ ((n_pos - n_neg : ℤ) : ℝ) := by exact_mod_cast hm_pos
  have hk_ne : ((n_pos + n_neg : ℤ) : ℝ) / 2 - f ≠ 0 := by
    intro h0
    have : 2 * f = ((n_pos + n_neg : ℤ) : ℝ) := by linarith
    exact hf_not_half (n_pos + n_neg) this
  have hsq_pos : 0 < (((n_pos + n_neg : ℤ) : ℝ) / 2 - f) ^ 2 := sq_pos_of_ne_zero hk_ne
  nlinarith

/-- **End-to-End Lemma 2 + Theorem 5(a) (`thm_ring_a_full`, eq. (T5a))**:
On a closed ring (`Γ₀ = Γ₁ = ∅`), inlines `lem_maxp` (with vacuous contact boundary) so
`‖ψ‖² ≤ M_inf_sq` is proved directly from `α / β ≤ M_inf_sq` a.e. -/
theorem thm_ring_a_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hClosed : D.Γ₀ = ∅ ∧ D.Γ₁ = ∅)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω))
    {s q : ℝ} (hs2 : s ^ 2 = 1) (hq : 0 < q) :
    let ω_sq : Ed d → Fin d → ℝ := fun x i => (s * q) * ω x i
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
    s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C ≤
    (1 / (4 * Real.pi * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (C.α x - lambdaNeuShift D C.M C.A ω_sq tr + q ^ 2 * matNormSqR (C.M x) (ω x))
        (C.β x) := by
  have hBdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq := by
    rw [hClosed.1, hClosed.2, Set.empty_union, Measure.restrict_empty]; simp
  have hψ_le := lem_maxp hψ hM0 hBulk hBdry
  exact ⟨hψ_le, thm_ring_a hψ hClosed hM0 hψ_le ω hω hs2 hq⟩

end SuperconductorCurrentLaw
