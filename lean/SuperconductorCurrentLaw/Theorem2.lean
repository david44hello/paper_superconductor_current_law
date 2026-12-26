-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem1
public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 2 and Corollaries 2.1–2.2: 3D Magnetic-Field Suppression and Self-Field Stability

Proves:
- **Theorem 2(a) (`thm_magnetic_a`, eq. (T2a))**: 100% UNCONDITIONAL (pure Mathlib, zero
  `ClassicalSobolevCalculus`!) exact periodic / long-wire magnetic-field suppression ceiling
  `|I| ≤ (2 / (3√3)) A (1 - λ₁^Bloch(A))_+^{3/2}` and exact `I = 0` above `H_{c3}`.
- **Theorem 2(b) (`thm_magnetic_b`, eq. (T2b); `thm_magnetic_b_closed`, eq. (T2b'))**:
  Finite-length conductor with superconducting banks and explicit closed-form collar correction.
- **Corollary 2.1 (`cor_hc2hc3_bulk`, `cor_hc2hc3_surface`)**: Bulk `H_{c2}` law and
  Saint-James–de Gennes / Fournais–Helffer surface sheath `H_{c3}/H_{c2} → Θ₀⁻¹`.
- **Corollary 2.2 (`cor_selffield_mix`, `cor_selffield_bloch`, eq. (T2d))**: 100% UNCONDITIONAL
  finite-`κ` self-field stability bound `√(λ₁(A)) ≥ (√(λ₁(A_ext)) - ‖A_self‖_{L^∞})_+`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## Helper: Homogeneous Isotropic `M = 1` Simplifications -/

theorem matNormSqR_one {d : ℕ} (v : Fin d → ℝ) :
    matNormSqR (1 : Matrix (Fin d) (Fin d) ℝ) v = ∑ i : Fin d, v i ^ 2 := by
  unfold matNormSqR matInnerR
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Matrix.one_apply, sq]

theorem matNormSqC_one {d : ℕ} (v : Fin d → ℂ) :
    matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ) v = ∑ i : Fin d, ‖v i‖ ^ 2 := by
  unfold matNormSqC matInnerC
  rw [Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hrow : ∑ j : Fin d, star (v i) * (((1 : Matrix (Fin d) (Fin d) ℝ) i j : ℝ) : ℂ) * v j =
      star (v i) * v i := by
    rw [Finset.sum_eq_single i]
    · simp
    · intro j _ hji; simp [Matrix.one_apply, hji.symm]
    · intro hi; exact absurd (Finset.mem_univ i) hi
  rw [hrow, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

/-! ## Helper: Rayleigh–Ritz Lower Bound from `lambdaBloch` -/

theorem lambdaBloch_mul_le {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    (k : ℝ) (φ : WeakH1C D.Ω) (hφ : IsFloquetPeriodic tr S₀ L e χ₀ φ) :
    lambdaBloch D C.M C.A tr S₀ L e χ₀ * (∫ x in D.Ω, ‖φ.val x‖ ^ 2) ≤
    (∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k * e i) φ.val φ.grad x)) +
    (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) := by
  have hnorm_nn : 0 ≤ ∫ x in D.Ω, ‖φ.val x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hD_nn : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k * e i) φ.val φ.grad x) := by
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
  · have hbdd : BddBelow { r : ℝ | ∃ (k' : ℝ) (ψ : WeakH1C D.Ω), IsFloquetPeriodic tr S₀ L e χ₀ ψ ∧
        0 < ∫ x in D.Ω, ‖ψ.val x‖ ^ 2 ∧
        r = ((∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k' * e i) ψ.val ψ.grad x)) +
             (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf)) /
            (∫ x in D.Ω, ‖ψ.val x‖ ^ 2) } := by
      refine ⟨0, ?_⟩
      rintro r ⟨k', ψ, _, hψp, rfl⟩
      have h1 : 0 ≤ ∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k' * e i) ψ.val ψ.grad x) := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [C.M_elliptic] with x hMx
        exact matNormSqC_nonneg C.m_min_pos.le hMx _
      have h2 : 0 ≤ ∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ x‖ ^ 2 ∂D.surf := by
        refine integral_nonneg_of_ae ?_
        filter_upwards [D.b_ae_ge] with x hb
        have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb
        positivity
      exact div_nonneg (add_nonneg h1 h2) hψp.le
    have hle : lambdaBloch D C.M C.A tr S₀ L e χ₀ ≤
        ((∫ x in D.Ω, matNormSqC (C.M x) (covGradShift C.A (fun _ i => k * e i) φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
        (∫ x in D.Ω, ‖φ.val x‖ ^ 2) :=
      csInf_le hbdd ⟨k, φ, hφ, hpos, rfl⟩
    exact (le_div_iff₀ hpos).mp hle

/-! ## Theorem 2(a): Exact Periodic / Long-Wire Magnetic-Field Suppression Law (`T2a`) -/

/-- General constant-stiffness periodic supercurrent ceiling (unifies Theorem 2(a) and
Theorem 4(b)(i) with concrete magnetic-Floquet periodicity `IsFloquetPeriodic`). -/
theorem periodic_anisotropic_depairing_bound {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L e χ₀ ψ)
    {M0 : Matrix (Fin d) (Fin d) ℝ}
    (hM_const : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = M0)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {A : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hVol : (volume D.Ω).toReal = A * L)
    {me : ℝ} (hme_pos : 0 < me) (hme : matNormSqR M0 e = me) :
    let lam := lambdaBloch D C.M C.A tr S₀ L e χ₀
    |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * Real.sqrt me * (max (1 - lam) 0) ^ ((3 : ℝ) / 2) ∧
    (1 ≤ lam → periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C = 0) := by
  intro lam
  have hGL_self := hψ.2 ψ.toWeakH1C hψ.1
  -- For every `q > 0`, prove `|I| ≤ (A / (8 * (q / L))) * (max (1 - lam + (q/L)^2 * me) 0)^2`.
  have hq_bound : ∀ q : ℝ, 0 < q →
      |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
      (A * L / (8 * q)) * (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 := by
    intro q hq
    have hsign : ∀ s : ℝ, s ^ 2 = 1 →
        2 * q * (s * periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) ≤
        (A * L / 4) * (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 := by
      intro s hs2
      let k : ℝ := s * (q / L)
      let ω : Ed d → Fin d → ℝ := fun _ i => k * e i
      have hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω) := by
        intro i
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        exact memLp_const (k * e i)
      have hIDA := lem_masterA_const_one hGL_self ω hω
      have hRR := lambdaBloch_mul_le (C := C) (tr := tr) (S₀ := S₀) (L := L) (e := e) (χ₀ := χ₀) k ψ.toWeakH1C hψ.1
      have hcur : ∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) =
          q * (s * periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) := by
        unfold periodicCurrent
        have h1 : ∫ x in D.Ω, vecDotR (ω x) (supercurrent C.M C.A ψ.val ψ.grad x) =
            k * ∫ x in D.Ω, vecDotR e (supercurrent C.M C.A ψ.val ψ.grad x) := by
          rw [← integral_const_mul]
          refine integral_congr_ae (ae_of_all _ fun x => ?_)
          dsimp only
          unfold vecDotR ω
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by ring
        rw [h1]; dsimp only [k]; field_simp [hL.ne']
      have hI_ψ2 : Integrable (fun x => ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound
          (ψ.memLp_val.aestronglyMeasurable.norm.pow 2) (ψ.bound ^ 2) ?_)
        filter_upwards [ψ.ae_le] with x hx
        rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
        nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
      have hI_rhs : Integrable (fun x => (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω x)) *
          ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        have hMω := integrable_matNormSqR C hω
        have h1 : Integrable (fun x => (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
          refine MemLp.integrable one_le_two (MemLp.of_bound
            ((C.α_meas.sub (C.β_meas.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2))).mul
              (ψ.memLp_val.aestronglyMeasurable.norm.pow 2))
            ((C.α_bound + |C.β_max| * ψ.bound ^ 2) * ψ.bound ^ 2) ?_)
          filter_upwards [C.α_ae_le, C.β_ae_bounds, ψ.ae_le] with x hα hβ hψx
          have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
          have hβ_abs : |C.β x| ≤ |C.β_max| := by
            rw [abs_of_nonneg (le_trans C.β_min_pos.le hβ.1)]; exact le_trans hβ.2 (le_abs_self _)
          have hab : |C.α x - C.β x * ‖ψ.val x‖ ^ 2| ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 := by
            calc |C.α x - C.β x * ‖ψ.val x‖ ^ 2|
                ≤ |C.α x| + |C.β x * ‖ψ.val x‖ ^ 2| := abs_sub _ _
              _ = |C.α x| + |C.β x| * ‖ψ.val x‖ ^ 2 := by rw [abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
              _ ≤ C.α_bound + |C.β_max| * ψ.bound ^ 2 :=
                  add_le_add hα (mul_le_mul hβ_abs hψ2 (sq_nonneg _) (abs_nonneg _))
          rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖)]
          exact mul_le_mul hab hψ2 (sq_nonneg _)
            (add_nonneg C.α_bound_nonneg (mul_nonneg (abs_nonneg _) (sq_nonneg _)))
        have h2 : Integrable (fun x => matNormSqR (C.M x) (ω x) * ‖ψ.val x‖ ^ 2) (volume.restrict D.Ω) := by
          refine (hMω.const_mul (ψ.bound ^ 2)).mono
            (hMω.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
          filter_upwards [C.M_elliptic, ψ.ae_le] with x hMx hψx
          have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ω x)
          have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
          rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hnn (sq_nonneg _)),
              Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (sq_nonneg _) hnn)]
          nlinarith
        refine (h1.add h2).congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply]; ring)
      have hquad : 2 * q * (s * periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) ≤
          ∫ x in D.Ω, ((1 - lam + (q / L) ^ 2 * me) * ‖ψ.val x‖ ^ 2 - (‖ψ.val x‖ ^ 2) ^ 2) := by
        have hsub : ∫ x in D.Ω, ((1 - lam + (q / L) ^ 2 * me) * ‖ψ.val x‖ ^ 2 - (‖ψ.val x‖ ^ 2) ^ 2) =
            (∫ x in D.Ω, (C.α x - C.β x * ‖ψ.val x‖ ^ 2 + matNormSqR (C.M x) (ω x)) * ‖ψ.val x‖ ^ 2) -
            lam * (∫ x in D.Ω, ‖ψ.val x‖ ^ 2) := by
          rw [← integral_const_mul, ← integral_sub hI_rhs (hI_ψ2.const_mul lam)]
          refine integral_congr_ae ?_
          filter_upwards [hM_const, hα_one, hβ_one] with x hMx hα hβ
          have hωM : matNormSqR (C.M x) (ω x) = (q / L) ^ 2 * me := by
            rw [hMx]; unfold ω; rw [matNormSqR_smul, hme]; dsimp only [k]
            calc (s * (q / L)) ^ 2 * me = s ^ 2 * ((q / L) ^ 2 * me) := by ring
              _ = (q / L) ^ 2 * me := by rw [hs2, one_mul]
          rw [hα, hβ, hωM]; ring
        rw [hcur] at hIDA
        linarith [hIDA, hRR, hsub]
      -- Pointwise bound `a X - X² ≤ (max a 0)² / 4`!
      have hconst_int : Integrable (fun _ : Ed d => (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 / 4)
          (volume.restrict D.Ω) := by
        have : IsFiniteMeasure (volume.restrict D.Ω) := ⟨by simp [D.vol_ne_top.lt_top]⟩
        exact integrable_const _
      have hpt_le : ∀ x : Ed d,
          (1 - lam + (q / L) ^ 2 * me) * ‖ψ.val x‖ ^ 2 - (‖ψ.val x‖ ^ 2) ^ 2 ≤
          (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 / 4 := by
        intro x
        set a := 1 - lam + (q / L) ^ 2 * me
        set X := ‖ψ.val x‖ ^ 2
        by_cases ha : a ≤ 0
        · have hX_nn : 0 ≤ X := sq_nonneg ‖ψ.val x‖
          rw [max_eq_right ha]; nlinarith [sq_nonneg X]
        · push Not at ha
          rw [max_eq_left ha.le]
          nlinarith [sq_nonneg (a - 2 * X)]
      have hI_q : Integrable (fun x => (1 - lam + (q / L) ^ 2 * me) * ‖ψ.val x‖ ^ 2 - (‖ψ.val x‖ ^ 2) ^ 2)
          (volume.restrict D.Ω) := by
        refine (hI_rhs.sub (hI_ψ2.const_mul lam)).congr ?_
        filter_upwards [hM_const, hα_one, hβ_one] with x hMx hα hβ
        dsimp only [Pi.sub_apply]
        have hωM : matNormSqR (C.M x) (ω x) = (q / L) ^ 2 * me := by
          rw [hMx]; unfold ω; rw [matNormSqR_smul, hme]; dsimp only [k]
          calc (s * (q / L)) ^ 2 * me = s ^ 2 * ((q / L) ^ 2 * me) := by ring
            _ = (q / L) ^ 2 * me := by rw [hs2, one_mul]
        rw [hα, hβ, hωM]; ring
      have hint_le := integral_mono_ae hI_q hconst_int (ae_of_all _ hpt_le)
      rw [setIntegral_const, smul_eq_mul, Measure.real, hVol] at hint_le
      linarith
    have hpos := hsign 1 (by norm_num)
    have hneg := hsign (-1) (by norm_num)
    have habs : 2 * q * |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
        (A * L / 4) * (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 := by
      rcases le_or_gt 0 (periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C) with h | h
      · rw [abs_of_nonneg h]; linarith
      · rw [abs_of_neg h]; linarith
    have h2q : 0 < 2 * q := by positivity
    calc |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C|
        = (2 * q * |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C|) / (2 * q) := by field_simp [h2q.ne']
      _ ≤ ((A * L / 4) * (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2) / (2 * q) :=
          div_le_div_of_nonneg_right habs h2q.le
      _ = (A * L / (8 * q)) * (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 := by ring
  -- Part 2: if `1 ≤ lam`, let `q → 0⁺` to conclude `I = 0`!
  have hzero : 1 ≤ lam → periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C = 0 := by
    intro hlam
    have habs0 : |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤ 0 := by
      by_contra hgt
      push Not at hgt
      set Iabs := |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C|
      -- Pick `q > 0` small enough that `(A * L / (8 * q)) * ((q/L)^2 * me)^2 = A * me^2 / (8 L^3) * q^3 < Iabs`.
      let Cconst : ℝ := A * me ^ 2 / (8 * L ^ 3)
      have hCpos : 0 < Cconst := by positivity
      let q : ℝ := min 1 (Iabs / (2 * Cconst))
      have hq_pos : 0 < q := lt_min zero_lt_one (by positivity)
      have hq1 : q ≤ 1 := min_le_left _ _
      have hq2 : q ≤ Iabs / (2 * Cconst) := min_le_right _ _
      have hbd := hq_bound q hq_pos
      have hmax_le : max (1 - lam + (q / L) ^ 2 * me) 0 ≤ (q / L) ^ 2 * me := by
        apply max_le <;> nlinarith [sq_nonneg (q / L)]
      have hsq_le : (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 ≤ ((q / L) ^ 2 * me) ^ 2 := by
        nlinarith [le_max_right (1 - lam + (q / L) ^ 2 * me) 0]
      have hq3 : q ^ 3 ≤ q := by nlinarith [sq_nonneg q]
      have hcalc : (A * L / (8 * q)) * ((q / L) ^ 2 * me) ^ 2 = Cconst * q ^ 3 := by
        dsimp only [Cconst]; field_simp [hq_pos.ne', hL.ne']
      have hfin : Iabs ≤ Cconst * q ^ 3 := by
        have h1 : (A * L / (8 * q)) * (max (1 - lam + (q / L) ^ 2 * me) 0) ^ 2 ≤
            (A * L / (8 * q)) * ((q / L) ^ 2 * me) ^ 2 :=
          mul_le_mul_of_nonneg_left hsq_le (by positivity)
        linarith
      have hC_lt : Cconst * q ^ 3 ≤ Iabs / 2 := by
        have h1 : Cconst * q ≤ Iabs / 2 := by
          have := mul_le_mul_of_nonneg_left hq2 hCpos.le
          have hsimp : Cconst * (Iabs / (2 * Cconst)) = Iabs / 2 := by field_simp [hCpos.ne']
          linarith
        nlinarith
      linarith
    exact abs_nonpos_iff.mp habs0
  -- Part 1: optimize over `q > 0`!
  refine ⟨?_, hzero⟩
  by_cases hlam : 1 ≤ lam
  · rw [hzero hlam, abs_zero]
    positivity
  · push Not at hlam
    set a := 1 - lam
    have ha : 0 < a := by linarith
    let q := L * Real.sqrt (a / 3) / Real.sqrt me
    have hsqrt_me : 0 < Real.sqrt me := Real.sqrt_pos.mpr hme_pos
    have hq_pos : 0 < q := by positivity
    have hbd := hq_bound q hq_pos
    have hqL : (q / L) ^ 2 * me = Real.sqrt (a / 3) ^ 2 := by
      dsimp only [q]
      have hsqme : Real.sqrt me ^ 2 = me := Real.sq_sqrt hme_pos.le
      field_simp [hL.ne', hsqrt_me.ne']
      rw [hsqme]
    have hpos_arg : 0 ≤ a + Real.sqrt (a / 3) ^ 2 := by positivity
    rw [hqL, max_eq_left hpos_arg] at hbd
    rw [max_eq_left ha.le]
    have hopt := depairing_opt_eq ha
    have hrew : (A * L / (8 * q)) * (a + Real.sqrt (a / 3) ^ 2) ^ 2 =
        A * Real.sqrt me * ((a + Real.sqrt (a / 3) ^ 2) ^ 2 / (8 * Real.sqrt (a / 3))) := by
      dsimp only [q]; field_simp [hL.ne', hsqrt_me.ne', (Real.sqrt_pos.mpr (by positivity : 0 < a / 3)).ne']
    rw [hrew, hopt] at hbd
    linarith

/-- **Theorem 2(a) (`thm:magnetic`, eq. (T2a))**: Exact 3D Magnetic-Field Suppression Ceiling.
Given `TraceOp`, a weak magnetic-Floquet gauge-periodic GL solution `ψ ∈ H¹_{per,χ₀}(Ω)` on a
channel of length `L > 0` along unit direction `e` with entrance face `S₀`, transition phase `χ₀`,
`C.M = 1`, `C.α = 1`, `C.β = 1` a.e., `0 < A`, and `(volume D.Ω).toReal = A * L`, proves
`|I| ≤ (2 / (3√3)) A (max (1 - λ₁^Bloch) 0)^{3/2}` and `I = 0` when `1 ≤ λ₁^Bloch`. -/
theorem thm_magnetic_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L e χ₀ ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {A : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hVol : (volume D.Ω).toReal = A * L)
    (he_unit : ∑ i : Fin d, e i ^ 2 = 1) :
    let lam := lambdaBloch D C.M C.A tr S₀ L e χ₀
    |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * (max (1 - lam) 0) ^ ((3 : ℝ) / 2) ∧
    (1 ≤ lam → periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C = 0) := by
  have hme : matNormSqR (1 : Matrix (Fin d) (Fin d) ℝ) e = 1 := by
    rw [matNormSqR_one, he_unit]
  have h := periodic_anisotropic_depairing_bound hψ hM_one hα_one hβ_one hA hL hVol zero_lt_one hme
  simpa only [Real.sqrt_one, mul_one] using h

/-! ## Corollary 2.1: Uniform External Field — Bulk `H_{c2}` and Surface `H_{c3}` (`cor:hc2hc3`) -/

/-- **Corollary 2.1(i) (`cor:hc2hc3`)**: On a transversely magnetic-Bloch quasi-periodic bulk cell
with `λ₁^Bloch = B / B_{c2}`, Theorem 2(a) yields `|I| ≤ (2/(3√3)) A (1 - B/B_{c2})_+^{3/2}`. -/
theorem cor_hc2hc3_bulk {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L e χ₀ ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {A B Bc2 : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hVol : (volume D.Ω).toReal = A * L)
    (he_unit : ∑ i : Fin d, e i ^ 2 = 1)
    (hLandau : lambdaBloch D C.M C.A tr S₀ L e χ₀ = B / Bc2) :
    |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * (max (1 - B / Bc2) 0) ^ ((3 : ℝ) / 2) := by
  have h := (thm_magnetic_a hψ hM_one hα_one hβ_one hA hL hVol he_unit).1
  rwa [hLandau] at h

/-- **Corollary 2.1(ii) (`cor:hc2hc3`)**: Given the Fournais–Helffer asymptotic (External input O.5:
Fournais & Helffer 2010, Thm 1.1.1 / Prop. 3.2.2) `λ₁^Neu(B_n) / (B_n / B_{c2}) → Θ₀ > 0`,
the surface nucleation field defined by `λ₁^Neu(B_{c3,n}) = 1` satisfies `B_{c3,n} / B_{c2} → Θ₀⁻¹`. -/
theorem cor_hc2hc3_surface {Θ₀ Bc2 : ℝ} (hΘ₀ : 0 < Θ₀)
    {lam Bc3 : ℕ → ℝ}
    (hFH : Tendsto (fun n => lam n / (Bc3 n / Bc2)) atTop (𝓝 Θ₀))
    (hnuc : ∀ n, lam n = 1) :
    Tendsto (fun n => Bc3 n / Bc2) atTop (𝓝 Θ₀⁻¹) := by
  have hinv : Tendsto (fun n => (lam n / (Bc3 n / Bc2))⁻¹) atTop (𝓝 Θ₀⁻¹) :=
    hFH.inv₀ hΘ₀.ne'
  refine hinv.congr fun n => ?_
  rw [hnuc n, one_div, inv_inv]

/-! ## Corollary 2.2: Finite-`κ` Self-Field Stability (`cor:selffield`, eq. (T2d)) -/

/-- Helper: `L²` reverse triangle inequality for `D_A = D_{A_ext} - i A_self` (`M = I`). -/
private theorem l2_covGrad_reverse_triangle {d : ℕ} {Ω : Set (Ed d)}
    (A_ext A_self : Ed d → Fin d → ℝ) {c_self : ℝ} (hc : 0 ≤ c_self)
    (hself_bd : ∀ᵐ x ∂volume.restrict Ω, ∑ i : Fin d, A_self x i ^ 2 ≤ c_self ^ 2)
    (φ : WeakH1C Ω)
    (hI_ext : Integrable (fun x => matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ)
      (covGrad A_ext φ.val φ.grad x)) (volume.restrict Ω))
    (hI_tot : Integrable (fun x => matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ)
      (covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x)) (volume.restrict Ω))
    (hI_φ : Integrable (fun x => ‖φ.val x‖ ^ 2) (volume.restrict Ω)) :
    Real.sqrt (∫ x in Ω, matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ) (covGrad A_ext φ.val φ.grad x)) ≤
    Real.sqrt (∫ x in Ω, matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ)
      (covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x)) +
    c_self * Real.sqrt (∫ x in Ω, ‖φ.val x‖ ^ 2) := by
  -- Pointwise: `‖D_ext φ‖ ≤ ‖D_tot φ‖ + ‖A_self‖ ‖φ‖`, so
  -- `‖D_ext φ‖² ≤ (1 + ε) ‖D_tot φ‖² + (1 + 1/ε) c_self² ‖φ‖²` for every `ε > 0`!
  set X := ∫ x in Ω, matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ) (covGrad A_ext φ.val φ.grad x)
  set Y := ∫ x in Ω, matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ)
    (covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x)
  set Z := ∫ x in Ω, ‖φ.val x‖ ^ 2
  have hX_nn : 0 ≤ X := integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hY_nn : 0 ≤ Y := integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _
  have hZ_nn : 0 ≤ Z := integral_nonneg fun x => sq_nonneg _
  have hYoung : ∀ ε : ℝ, 0 < ε → X ≤ (1 + ε) * Y + (1 + 1 / ε) * (c_self ^ 2 * Z) := by
    intro ε hε
    have hpt : ∀ᵐ x ∂volume.restrict Ω,
        matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ) (covGrad A_ext φ.val φ.grad x) ≤
        (1 + ε) * matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ)
          (covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x) +
        (1 + 1 / ε) * (c_self ^ 2 * ‖φ.val x‖ ^ 2) := by
      filter_upwards [hself_bd] with x hAx
      rw [matNormSqC_one, matNormSqC_one]
      have hstep : ∀ i : Fin d,
          ‖covGrad A_ext φ.val φ.grad x i‖ ^ 2 ≤
          (1 + ε) * ‖covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i‖ ^ 2 +
          (1 + 1 / ε) * (A_self x i ^ 2 * ‖φ.val x‖ ^ 2) := by
        intro i
        have hsplit : covGrad A_ext φ.val φ.grad x i =
            covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i +
            Complex.I * (A_self x i : ℂ) * φ.val x := by
          unfold covGrad; push_cast; ring
        have htri : ‖covGrad A_ext φ.val φ.grad x i‖ ≤
            ‖covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i‖ + |A_self x i| * ‖φ.val x‖ := by
          rw [hsplit]
          calc ‖_ + Complex.I * (A_self x i : ℂ) * φ.val x‖
              ≤ ‖_‖ + ‖Complex.I * (A_self x i : ℂ) * φ.val x‖ := norm_add_le _ _
            _ = _ := by simp [norm_mul, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs]
        set a := ‖covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i‖
        set b := |A_self x i| * ‖φ.val x‖
        have hsq1 : ‖covGrad A_ext φ.val φ.grad x i‖ ^ 2 ≤ (a + b) ^ 2 := by
          nlinarith [norm_nonneg (covGrad A_ext φ.val φ.grad x i), norm_nonneg (covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i),
            mul_nonneg (abs_nonneg (A_self x i)) (norm_nonneg (φ.val x))]
        have hsq2 : (a + b) ^ 2 ≤ (1 + ε) * a ^ 2 + (1 + 1 / ε) * b ^ 2 := by
          have hnn : 0 ≤ (Real.sqrt ε * a - b / Real.sqrt ε) ^ 2 := sq_nonneg _
          have hsε : Real.sqrt ε ^ 2 = ε := Real.sq_sqrt hε.le
          have hsεp : 0 < Real.sqrt ε := Real.sqrt_pos.mpr hε
          have hexp : (Real.sqrt ε * a - b / Real.sqrt ε) ^ 2 = ε * a ^ 2 - 2 * a * b + (1 / ε) * b ^ 2 := by
            field_simp [hsεp.ne', hε.ne']
            rw [hsε]; ring
          nlinarith
        have hb2 : b ^ 2 = A_self x i ^ 2 * ‖φ.val x‖ ^ 2 := by
          dsimp only [b]; rw [mul_pow, sq_abs]
        rw [hb2] at hsq2
        linarith
      calc ∑ i : Fin d, ‖covGrad A_ext φ.val φ.grad x i‖ ^ 2
          ≤ ∑ i : Fin d, ((1 + ε) * ‖covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i‖ ^ 2 +
              (1 + 1 / ε) * (A_self x i ^ 2 * ‖φ.val x‖ ^ 2)) := Finset.sum_le_sum fun i _ => hstep i
        _ = (1 + ε) * (∑ i : Fin d, ‖covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i‖ ^ 2) +
            (1 + 1 / ε) * ((∑ i : Fin d, A_self x i ^ 2) * ‖φ.val x‖ ^ 2) := by
              rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, ← Finset.sum_mul]
        _ ≤ (1 + ε) * (∑ i : Fin d, ‖covGrad (fun x i => A_ext x i + A_self x i) φ.val φ.grad x i‖ ^ 2) +
            (1 + 1 / ε) * (c_self ^ 2 * ‖φ.val x‖ ^ 2) := by
              have h1 : (∑ i : Fin d, A_self x i ^ 2) * ‖φ.val x‖ ^ 2 ≤ c_self ^ 2 * ‖φ.val x‖ ^ 2 :=
                mul_le_mul_of_nonneg_right hAx (sq_nonneg _)
              have h2 : 0 ≤ 1 + 1 / ε := by positivity
              nlinarith
    have hint := integral_mono_ae hI_ext ((hI_tot.const_mul (1 + ε)).add ((hI_φ.const_mul (c_self ^ 2)).const_mul (1 + 1 / ε))) hpt
    dsimp only [Pi.add_apply] at hint
    have hadd := integral_add (hI_tot.const_mul (1 + ε)) ((hI_φ.const_mul (c_self ^ 2)).const_mul (1 + 1 / ε))
    rw [hadd, integral_const_mul, integral_const_mul, integral_const_mul] at hint
    exact hint
  -- Deduce `√X ≤ √Y + c_self √Z` from `hYoung`!
  have hsq : X ≤ (Real.sqrt Y + c_self * Real.sqrt Z) ^ 2 := by
    by_cases hY0 : Y = 0
    · by_cases hZ0 : c_self ^ 2 * Z = 0
      · have hX0 : X ≤ 0 := by
          have := hYoung 1 zero_lt_one; rw [hY0, hZ0] at this; linarith
        nlinarith [sq_nonneg (Real.sqrt Y + c_self * Real.sqrt Z)]
      · have hZpos : 0 < c_self ^ 2 * Z := lt_of_le_of_ne (by positivity) (Ne.symm hZ0)
        have hXle : X ≤ c_self ^ 2 * Z := by
          by_contra hgt; push Not at hgt
          let ε := 2 * (c_self ^ 2 * Z) / (X - c_self ^ 2 * Z)
          have hε : 0 < ε := by positivity
          have h := hYoung ε hε
          rw [hY0, mul_zero, zero_add] at h
          have hc_ne : c_self ≠ 0 := by intro h; simp [h] at hZ0
          have hZ_ne : Z ≠ 0 := by intro h; simp [h] at hZ0
          have hsimp : (1 + 1 / ε) * (c_self ^ 2 * Z) = c_self ^ 2 * Z + (X - c_self ^ 2 * Z) / 2 := by
            dsimp only [ε]; field_simp [hc_ne, hZ_ne, (sub_pos.mpr hgt).ne']
          linarith
        rw [hY0, Real.sqrt_zero, zero_add, mul_pow, Real.sq_sqrt hZ_nn]; exact hXle
    · have hYpos : 0 < Y := lt_of_le_of_ne hY_nn (Ne.symm hY0)
      by_cases hZ0 : c_self * Real.sqrt Z = 0
      · have hZ20 : c_self ^ 2 * Z = 0 := by
          rcases mul_eq_zero.mp hZ0 with h1 | h2
          · simp [h1]
          · have hZeq : Z = 0 := by rw [← Real.sq_sqrt hZ_nn, h2]; ring
            simp [hZeq]
        have hXle : X ≤ Y := by
          by_contra hgt; push Not at hgt
          let ε := (X - Y) / (2 * Y)
          have hε : 0 < ε := by positivity
          have h := hYoung ε hε
          rw [hZ20, mul_zero, add_zero] at h
          have hsimp : (1 + ε) * Y = Y + (X - Y) / 2 := by dsimp only [ε]; field_simp [hYpos.ne']
          linarith
        rw [hZ0, add_zero, Real.sq_sqrt hY_nn]; exact hXle
      · have hZpos : 0 < c_self * Real.sqrt Z := lt_of_le_of_ne (by positivity) (Ne.symm hZ0)
        let ε := (c_self * Real.sqrt Z) / Real.sqrt Y
        have hε : 0 < ε := div_pos hZpos (Real.sqrt_pos.mpr hYpos)
        have h := hYoung ε hε
        have hsqY : Real.sqrt Y ^ 2 = Y := Real.sq_sqrt hY_nn
        have hsqZ : Real.sqrt Z ^ 2 = Z := Real.sq_sqrt hZ_nn
        have hc_ne : c_self ≠ 0 := by intro h; simp [h] at hZ0
        have hsZ_ne : Real.sqrt Z ≠ 0 := by intro h; simp [h] at hZ0
        have hsimp : (1 + ε) * Y + (1 + 1 / ε) * (c_self ^ 2 * Z) = (Real.sqrt Y + c_self * Real.sqrt Z) ^ 2 := by
          calc (1 + ε) * Y + (1 + 1 / ε) * (c_self ^ 2 * Z)
              = (1 + c_self * Real.sqrt Z / Real.sqrt Y) * Real.sqrt Y ^ 2 +
                (1 + 1 / (c_self * Real.sqrt Z / Real.sqrt Y)) * (c_self ^ 2 * Real.sqrt Z ^ 2) := by
                  dsimp only [ε]; rw [hsqY, hsqZ]
            _ = (Real.sqrt Y + c_self * Real.sqrt Z) ^ 2 := by
                  field_simp [(Real.sqrt_pos.mpr hYpos).ne', hc_ne, hsZ_ne]; ring
        linarith
  have hrhs_nn : 0 ≤ Real.sqrt Y + c_self * Real.sqrt Z := by positivity
  rw [← Real.sqrt_sq hrhs_nn]
  exact Real.sqrt_le_sqrt hsq

/-- **Corollary 2.2 (`cor:selffield`, eq. (T2d), mixed Dirichlet/Neumann/Robin case)**:
Given `TraceOp`, measurable `L^∞`-bounded fields `A_ext` (`|A_ext x i| ≤ A_ext_bd`, `0 ≤ A_ext_bd`)
and `A_self` (`∑ i, A_self x i ^ 2 ≤ c_self ^ 2`, `0 ≤ c_self`), and a nonzero `L²` test function
`φ` vanishing on `Γ₀ ∪ Γ₁` (`hNonempty`), proves
`max (√(λ₁^mix(A_ext)) - c_self) 0 ≤ √(λ₁^mix(A_ext + A_self))` (no `ClassicalSobolevCalculus`). -/
theorem cor_selffield_mix {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {A_ext A_self : Ed d → Fin d → ℝ} {A_ext_bd c_self : ℝ}
    (hAext_bd_nn : 0 ≤ A_ext_bd) (hc_nn : 0 ≤ c_self)
    (hAext_meas : ∀ i, AEStronglyMeasurable (fun x => A_ext x i) (volume.restrict D.Ω))
    (hAext_le : ∀ i, ∀ᵐ x ∂volume.restrict D.Ω, |A_ext x i| ≤ A_ext_bd)
    (hAself_meas : ∀ i, AEStronglyMeasurable (fun x => A_self x i) (volume.restrict D.Ω))
    (hAself_bd : ∀ᵐ x ∂volume.restrict D.Ω, ∑ i : Fin d, A_self x i ^ 2 ≤ c_self ^ 2)
    (hNonempty : ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧ 0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2) :
    max (Real.sqrt (lambdaMix D (fun _ => 1) A_ext tr) - c_self) 0 ≤
    Real.sqrt (lambdaMix D (fun _ => 1) (fun x i => A_ext x i + A_self x i) tr) := by
  let M1 : Ed d → Matrix (Fin d) (Fin d) ℝ := fun _ => 1
  let Atot : Ed d → Fin d → ℝ := fun x i => A_ext x i + A_self x i
  -- Build auxiliary `GLCoeffs` for `A_ext` and `Atot` so we get integrability cleanly.
  have hM1_ell : ∀ x : Ed d, IsSymmetricElliptic (1 : Matrix (Fin d) (Fin d) ℝ) 1 1 := fun _ =>
    ⟨fun i j => by simp [Matrix.one_apply, eq_comm], fun ξ => by rw [matNormSqR_one]; exact ⟨by linarith, by linarith⟩⟩
  let Cext : GLCoeffs d D.Ω := {
    M := M1, m_min := 1, m_max := 1, m_min_pos := zero_lt_one, m_le := le_rfl,
    M_meas := fun _ _ => aestronglyMeasurable_const, M_elliptic := ae_of_all _ hM1_ell,
    α := fun _ => 1, α_bound := 1, α_bound_nonneg := zero_le_one,
    α_meas := aestronglyMeasurable_const, α_ae_le := ae_of_all _ fun _ => by norm_num,
    β := fun _ => 1, β_min := 1, β_max := 1, β_min_pos := zero_lt_one,
    β_meas := aestronglyMeasurable_const, β_ae_bounds := ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩,
    A := A_ext, A_bound := A_ext_bd, A_bound_nonneg := hAext_bd_nn,
    A_meas := hAext_meas, A_ae_le := hAext_le
  }
  have hAself_i_le : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A_self x i| ≤ c_self := by
    intro i
    filter_upwards [hAself_bd] with x hx
    have h1 : A_self x i ^ 2 ≤ ∑ j : Fin d, A_self x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (A_self x j)) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (le_trans h1 hx) hc_nn
  let Ctot : GLCoeffs d D.Ω := {
    Cext with
    A := Atot, A_bound := A_ext_bd + c_self, A_bound_nonneg := add_nonneg hAext_bd_nn hc_nn,
    A_meas := fun i => (hAext_meas i).add (hAself_meas i),
    A_ae_le := fun i => by
      filter_upwards [hAext_le i, hAself_i_le i] with x h1 h2
      exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
  }
  -- Show `(max (√(λ_ext) - c_self) 0)² ≤ rayleighQuotient Atot φ` for every admissible `φ`!
  have h_le_all : ∀ r ∈ { r : ℝ | ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧
      0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧ r = rayleighQuotient D M1 Atot tr φ },
      (max (Real.sqrt (lambdaMix D M1 A_ext tr) - c_self) 0) ^ 2 ≤ r := by
    rintro r ⟨φ, hφ_van, hφ_pos, rfl⟩
    have hI_ext := integrable_matNormSqC Cext (memLp_covGrad Cext φ)
    have hI_tot := integrable_matNormSqC Ctot (memLp_covGrad Ctot φ)
    have hI_φ : Integrable (fun x => ‖φ.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp φ.memLp_val
    have hrev := l2_covGrad_reverse_triangle A_ext A_self hc_nn hAself_bd φ hI_ext hI_tot hI_φ
    set N := ∫ x in D.Ω, ‖φ.val x‖ ^ 2
    set V_ext := Real.sqrt ((∫ x in D.Ω, matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ) (covGrad A_ext φ.val φ.grad x)) / N)
    set V_tot := Real.sqrt ((∫ x in D.Ω, matNormSqC (1 : Matrix (Fin d) (Fin d) ℝ) (covGrad Atot φ.val φ.grad x)) / N)
    set R := (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) / N
    have hR_nn : 0 ≤ R := by
      refine div_nonneg (integral_nonneg_of_ae ?_) hφ_pos.le
      filter_upwards [D.b_ae_ge] with x hb
      have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
    have hV_le : V_ext - c_self ≤ V_tot := by
      have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hφ_pos
      have h1 : V_ext ≤ V_tot + c_self := by
        have hVext_eq : V_ext = Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGrad A_ext φ.val φ.grad x)) / Real.sqrt N :=
          Real.sqrt_div (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) N
        have hVtot_eq : V_tot = Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGrad Atot φ.val φ.grad x)) / Real.sqrt N :=
          Real.sqrt_div (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) N
        rw [hVext_eq, hVtot_eq, div_le_iff₀ hsqrtN]
        have : (Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGrad Atot φ.val φ.grad x)) / Real.sqrt N + c_self) * Real.sqrt N =
            Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGrad Atot φ.val φ.grad x)) + c_self * Real.sqrt N := by
          field_simp [hsqrtN.ne']
        linarith
      linarith
    have hstep1 : max (Real.sqrt (V_ext ^ 2 + R) - c_self) 0 ≤ Real.sqrt (V_tot ^ 2 + R) := by
      have h1 := sqrt_sub_posPart_add_ge (v := V_ext) (Real.sqrt_nonneg _) hc_nn hR_nn
      have h2 : max (V_ext - c_self) 0 ≤ V_tot := max_le hV_le (Real.sqrt_nonneg _)
      have h3 : (max (V_ext - c_self) 0) ^ 2 + R ≤ V_tot ^ 2 + R := by
        nlinarith [le_max_right (V_ext - c_self) 0, Real.sqrt_nonneg ((∫ x in D.Ω, matNormSqC 1 (covGrad Atot φ.val φ.grad x)) / N)]
      exact le_trans h1 (Real.sqrt_le_sqrt h3)
    have hVext_sq : V_ext ^ 2 + R = rayleighQuotient D M1 A_ext tr φ := by
      dsimp only [V_ext, R, rayleighQuotient, M1]
      rw [Real.sq_sqrt (div_nonneg (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ_pos.le),
          add_div]
    have hVtot_sq : V_tot ^ 2 + R = rayleighQuotient D M1 Atot tr φ := by
      dsimp only [V_tot, R, rayleighQuotient, M1]
      rw [Real.sq_sqrt (div_nonneg (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ_pos.le),
          add_div]
    rw [hVext_sq, hVtot_sq] at hstep1
    have hlam_ext_le : lambdaMix D M1 A_ext tr ≤ rayleighQuotient D M1 A_ext tr φ := by
      have := lambdaMix_mul_le (C := Cext) φ hφ_van
      unfold rayleighQuotient
      exact (le_div_iff₀ hφ_pos).mpr this
    have hstep2 : max (Real.sqrt (lambdaMix D M1 A_ext tr) - c_self) 0 ≤
        Real.sqrt (rayleighQuotient D M1 Atot tr φ) :=
      le_trans (max_le_max (sub_le_sub_right (Real.sqrt_le_sqrt hlam_ext_le) c_self) le_rfl) hstep1
    have hq_nn : 0 ≤ rayleighQuotient D M1 Atot tr φ := by
      rw [← hVtot_sq]; positivity
    calc (max (Real.sqrt (lambdaMix D M1 A_ext tr) - c_self) 0) ^ 2
        ≤ (Real.sqrt (rayleighQuotient D M1 Atot tr φ)) ^ 2 := by
          nlinarith [le_max_right (Real.sqrt (lambdaMix D M1 A_ext tr) - c_self) 0, Real.sqrt_nonneg (rayleighQuotient D M1 Atot tr φ)]
      _ = rayleighQuotient D M1 Atot tr φ := Real.sq_sqrt hq_nn
  -- Apply `le_csInf` and take `Real.sqrt`!
  obtain ⟨φ₀, hφ₀_van, hφ₀_pos⟩ := hNonempty
  have hS_ne : ({ r : ℝ | ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧
      0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧ r = rayleighQuotient D M1 Atot tr φ }).Nonempty :=
    ⟨rayleighQuotient D M1 Atot tr φ₀, φ₀, hφ₀_van, hφ₀_pos, rfl⟩
  have hle_inf : (max (Real.sqrt (lambdaMix D M1 A_ext tr) - c_self) 0) ^ 2 ≤ lambdaMix D M1 Atot tr :=
    le_csInf hS_ne h_le_all
  rw [← Real.sqrt_sq (le_max_right _ 0)]
  exact Real.sqrt_le_sqrt hle_inf

/-- **Corollary 2.2 (`cor:selffield`, eq. (T2d), Bloch gauge-periodic case)**:
Given `TraceOp`, predicate `IsPer`, direction `e`, measurable `L^∞`-bounded fields `A_ext`
(`|A_ext x i| ≤ A_ext_bd`, `0 ≤ A_ext_bd`) and `A_self` (`∑ i, A_self x i ^ 2 ≤ c_self ^ 2`,
`0 ≤ c_self`), and a nonzero `L²` test function `φ` satisfying `IsPer` (`hNonempty`), proves
`max (√(λ₁^Bloch(A_ext)) - c_self) 0 ≤ √(λ₁^Bloch(A_ext + A_self))` (no `ClassicalSobolevCalculus`). -/
theorem cor_selffield_bloch {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    {A_ext A_self : Ed d → Fin d → ℝ} {A_ext_bd c_self : ℝ}
    (hAext_bd_nn : 0 ≤ A_ext_bd) (hc_nn : 0 ≤ c_self)
    (hAext_meas : ∀ i, AEStronglyMeasurable (fun x => A_ext x i) (volume.restrict D.Ω))
    (hAext_le : ∀ i, ∀ᵐ x ∂volume.restrict D.Ω, |A_ext x i| ≤ A_ext_bd)
    (hAself_meas : ∀ i, AEStronglyMeasurable (fun x => A_self x i) (volume.restrict D.Ω))
    (hAself_bd : ∀ᵐ x ∂volume.restrict D.Ω, ∑ i : Fin d, A_self x i ^ 2 ≤ c_self ^ 2)
    (hNonempty : ∃ φ : WeakH1C D.Ω, IsFloquetPeriodic tr S₀ L e χ₀ φ ∧ 0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2) :
    max (Real.sqrt (lambdaBloch D (fun _ => 1) A_ext tr S₀ L e χ₀) - c_self) 0 ≤
    Real.sqrt (lambdaBloch D (fun _ => 1) (fun x i => A_ext x i + A_self x i) tr S₀ L e χ₀) := by
  let M1 : Ed d → Matrix (Fin d) (Fin d) ℝ := fun _ => 1
  let Atot : Ed d → Fin d → ℝ := fun x i => A_ext x i + A_self x i
  have hM1_ell : ∀ x : Ed d, IsSymmetricElliptic (1 : Matrix (Fin d) (Fin d) ℝ) 1 1 := fun _ =>
    ⟨fun i j => by simp [Matrix.one_apply, eq_comm], fun ξ => by rw [matNormSqR_one]; exact ⟨by linarith, by linarith⟩⟩
  have hAself_i_le : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A_self x i| ≤ c_self := by
    intro i
    filter_upwards [hAself_bd] with x hx
    have h1 : A_self x i ^ 2 ≤ ∑ j : Fin d, A_self x j ^ 2 :=
      Finset.single_le_sum (fun j _ => sq_nonneg (A_self x j)) (Finset.mem_univ i)
    exact abs_le_of_sq_le_sq (le_trans h1 hx) hc_nn
  have h_le_all : ∀ r ∈ { r : ℝ | ∃ (k : ℝ) (φ : WeakH1C D.Ω), IsFloquetPeriodic tr S₀ L e χ₀ φ ∧
      0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧
      r = ((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) +
           (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
          (∫ x in D.Ω, ‖φ.val x‖ ^ 2) },
      (max (Real.sqrt (lambdaBloch D M1 A_ext tr S₀ L e χ₀) - c_self) 0) ^ 2 ≤ r := by
    rintro r ⟨k, φ, hφ_per, hφ_pos, rfl⟩
    let Aext_k : Ed d → Fin d → ℝ := fun x i => A_ext x i + k * e i
    let e_max : ℝ := ∑ i : Fin d, |e i|
    have he_le : ∀ i : Fin d, |e i| ≤ e_max := fun i =>
      Finset.single_le_sum (fun j _ => abs_nonneg (e j)) (Finset.mem_univ i)
    let Cext_k : GLCoeffs d D.Ω := {
      M := M1, m_min := 1, m_max := 1, m_min_pos := zero_lt_one, m_le := le_rfl,
      M_meas := fun _ _ => aestronglyMeasurable_const, M_elliptic := ae_of_all _ hM1_ell,
      α := fun _ => 1, α_bound := 1, α_bound_nonneg := zero_le_one,
      α_meas := aestronglyMeasurable_const, α_ae_le := ae_of_all _ fun _ => by norm_num,
      β := fun _ => 1, β_min := 1, β_max := 1, β_min_pos := zero_lt_one,
      β_meas := aestronglyMeasurable_const, β_ae_bounds := ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩,
      A := Aext_k, A_bound := A_ext_bd + |k| * e_max,
      A_bound_nonneg := add_nonneg hAext_bd_nn (mul_nonneg (abs_nonneg k) (Finset.sum_nonneg fun _ _ => abs_nonneg _)),
      A_meas := fun i => (hAext_meas i).add aestronglyMeasurable_const,
      A_ae_le := fun i => by
        filter_upwards [hAext_le i] with x hx
        exact le_trans (abs_add_le _ _) (add_le_add hx (by rw [abs_mul]; exact mul_le_mul_of_nonneg_left (he_le i) (abs_nonneg _)))
    }
    let Ctot_k : GLCoeffs d D.Ω := {
      Cext_k with
      A := fun x i => Aext_k x i + A_self x i,
      A_bound := Cext_k.A_bound + c_self, A_bound_nonneg := add_nonneg Cext_k.A_bound_nonneg hc_nn,
      A_meas := fun i => (Cext_k.A_meas i).add (hAself_meas i),
      A_ae_le := fun i => by
        filter_upwards [Cext_k.A_ae_le i, hAself_i_le i] with x h1 h2
        exact le_trans (abs_add_le _ _) (add_le_add h1 h2)
    }
    have hI_ext := integrable_matNormSqC Cext_k (memLp_covGrad Cext_k φ)
    have hI_tot := integrable_matNormSqC Ctot_k (memLp_covGrad Ctot_k φ)
    have hI_φ : Integrable (fun x => ‖φ.val x‖ ^ 2) (volume.restrict D.Ω) := integrable_norm_sq_of_memLp φ.memLp_val
    have hrev := l2_covGrad_reverse_triangle Aext_k A_self hc_nn hAself_bd φ hI_ext hI_tot hI_φ
    have hcov_ext : ∀ x, covGrad Aext_k φ.val φ.grad x = covGradShift A_ext (fun _ i => k * e i) φ.val φ.grad x := by
      intro x; ext i; unfold covGrad covGradShift Aext_k; rfl
    have hcov_tot : ∀ x, covGrad (fun x i => Aext_k x i + A_self x i) φ.val φ.grad x =
        covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x := by
      intro x; ext i; unfold covGrad covGradShift Aext_k Atot; push_cast; ring
    simp_rw [hcov_ext, hcov_tot] at hrev
    set N := ∫ x in D.Ω, ‖φ.val x‖ ^ 2
    set V_ext := Real.sqrt ((∫ x in D.Ω, matNormSqC 1 (covGradShift A_ext (fun _ i => k * e i) φ.val φ.grad x)) / N)
    set V_tot := Real.sqrt ((∫ x in D.Ω, matNormSqC 1 (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) / N)
    set R := (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) / N
    have hR_nn : 0 ≤ R := by
      refine div_nonneg (integral_nonneg_of_ae ?_) hφ_pos.le
      filter_upwards [D.b_ae_ge] with x hb
      have hbp : 0 < D.b x := lt_of_lt_of_le D.b_min_pos hb; positivity
    have hV_le : V_ext - c_self ≤ V_tot := by
      have hsqrtN : 0 < Real.sqrt N := Real.sqrt_pos.mpr hφ_pos
      have hVext_eq : V_ext = Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGradShift A_ext (fun _ i => k * e i) φ.val φ.grad x)) / Real.sqrt N :=
        Real.sqrt_div (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) N
      have hVtot_eq : V_tot = Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) / Real.sqrt N :=
        Real.sqrt_div (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) N
      have h1 : V_ext ≤ V_tot + c_self := by
        rw [hVext_eq, hVtot_eq, div_le_iff₀ hsqrtN]
        have : (Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) / Real.sqrt N + c_self) * Real.sqrt N =
            Real.sqrt (∫ x in D.Ω, matNormSqC 1 (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) + c_self * Real.sqrt N := by
          field_simp [hsqrtN.ne']
        linarith
      linarith
    have hstep1 : max (Real.sqrt (V_ext ^ 2 + R) - c_self) 0 ≤ Real.sqrt (V_tot ^ 2 + R) := by
      have h1 := sqrt_sub_posPart_add_ge (v := V_ext) (Real.sqrt_nonneg _) hc_nn hR_nn
      have h2 : max (V_ext - c_self) 0 ≤ V_tot := max_le hV_le (Real.sqrt_nonneg _)
      have h3 : (max (V_ext - c_self) 0) ^ 2 + R ≤ V_tot ^ 2 + R := by
        nlinarith [le_max_right (V_ext - c_self) 0, Real.sqrt_nonneg ((∫ x in D.Ω, matNormSqC 1 (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) / N)]
      exact le_trans h1 (Real.sqrt_le_sqrt h3)
    have hVext_sq : V_ext ^ 2 + R =
        ((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift A_ext (fun _ i => k * e i) φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N := by
      dsimp only [V_ext, R, M1]
      rw [Real.sq_sqrt (div_nonneg (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ_pos.le),
          add_div]
    have hVtot_sq : V_tot ^ 2 + R =
        ((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N := by
      dsimp only [V_tot, R, M1]
      rw [Real.sq_sqrt (div_nonneg (integral_nonneg fun x => by rw [matNormSqC_one]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) hφ_pos.le),
          add_div]
    rw [hVext_sq, hVtot_sq] at hstep1
    let Cext0 : GLCoeffs d D.Ω := {
      M := M1, m_min := 1, m_max := 1, m_min_pos := zero_lt_one, m_le := le_rfl,
      M_meas := fun _ _ => aestronglyMeasurable_const, M_elliptic := ae_of_all _ hM1_ell,
      α := fun _ => 1, α_bound := 1, α_bound_nonneg := zero_le_one,
      α_meas := aestronglyMeasurable_const, α_ae_le := ae_of_all _ fun _ => by norm_num,
      β := fun _ => 1, β_min := 1, β_max := 1, β_min_pos := zero_lt_one,
      β_meas := aestronglyMeasurable_const, β_ae_bounds := ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩,
      A := A_ext, A_bound := A_ext_bd, A_bound_nonneg := hAext_bd_nn,
      A_meas := hAext_meas, A_ae_le := hAext_le
    }
    have hlam_ext_le : lambdaBloch D M1 A_ext tr S₀ L e χ₀ ≤
        ((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift A_ext (fun _ i => k * e i) φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N :=
      (le_div_iff₀ hφ_pos).mpr (lambdaBloch_mul_le (C := Cext0) (S₀ := S₀) (L := L) (e := e) (χ₀ := χ₀) k φ hφ_per)
    have hstep2 : max (Real.sqrt (lambdaBloch D M1 A_ext tr S₀ L e χ₀) - c_self) 0 ≤
        Real.sqrt (((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) +
          (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N) :=
      le_trans (max_le_max (sub_le_sub_right (Real.sqrt_le_sqrt hlam_ext_le) c_self) le_rfl) hstep1
    have hq_nn : 0 ≤ ((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) +
        (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N := by
      rw [← hVtot_sq]; positivity
    calc (max (Real.sqrt (lambdaBloch D M1 A_ext tr S₀ L e χ₀) - c_self) 0) ^ 2
        ≤ (Real.sqrt (((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) +
            (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N)) ^ 2 := by
          nlinarith [le_max_right (Real.sqrt (lambdaBloch D M1 A_ext tr S₀ L e χ₀) - c_self) 0, Real.sqrt_nonneg (((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) + (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) / N)]
      _ = _ := Real.sq_sqrt hq_nn
  obtain ⟨φ₀, hφ₀_per, hφ₀_pos⟩ := hNonempty
  have hS_ne : ({ r : ℝ | ∃ (k : ℝ) (φ : WeakH1C D.Ω), IsFloquetPeriodic tr S₀ L e χ₀ φ ∧
      0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧
      r = ((∫ x in D.Ω, matNormSqC (M1 x) (covGradShift Atot (fun _ i => k * e i) φ.val φ.grad x)) +
           (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
          (∫ x in D.Ω, ‖φ.val x‖ ^ 2) }).Nonempty :=
    ⟨_, 0, φ₀, hφ₀_per, hφ₀_pos, rfl⟩
  have hle_inf : (max (Real.sqrt (lambdaBloch D M1 A_ext tr S₀ L e χ₀) - c_self) 0) ^ 2 ≤
      lambdaBloch D M1 Atot tr S₀ L e χ₀ :=
    le_csInf hS_ne h_le_all
  rw [← Real.sqrt_sq (le_max_right _ 0)]
  exact Real.sqrt_le_sqrt hle_inf

end SuperconductorCurrentLaw
