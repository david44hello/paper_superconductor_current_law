-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Lemmas
public import Mathlib.Analysis.Calculus.Deriv.Add
public import Mathlib.Analysis.Calculus.Deriv.Mul
public import Mathlib.Analysis.Calculus.Deriv.Pow
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Lemma 4: Master Identity B — Weak Harmonic-Foliated `η`-Modulus Inequality (`lem:masterB`)

Proves Master Identity B (ID-B) on arbitrary bounded Lipschitz domains without any `C²`
boundary regularity on `∂Ω` or `ψ_harm`, using the `δ`-cutoff
`ζ_δ = ζ min(ψ_harm / δ, 1)` and Lebesgue Dominated Convergence (`δ → 0⁺`).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## Helper: `C¹`/`C²` Extension from `[0, 1]` to `ℝ` and Cutoff Key Estimate -/

/-- Step 5 of Lemma 4: for any `ψh` satisfying `IsHarmonicPotential`, and any nonnegative
`ζ ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)`, we have
`∫_Ω (1 - ψh) ∇ψh · M ∇ζ dV ≤ ∫_Ω ζ |∇ψh|_M² dV`. -/
theorem lem_masterB_step5_one_sub {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {ζ : WeakH1LinfR D.Ω} (hζ_nn : ∀ᵐ x ∂volume.restrict D.Ω, 0 ≤ ζ.val x) :
    ∫ x in D.Ω, (1 - ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) ≤
    ∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x) := by
  -- Define sequence `δ n = 1 / (n + 3) ∈ (0, 1/2)`.
  let δ : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 3)
  have hδ_pos : ∀ n : ℕ, 0 < δ n := fun n => by dsimp only [δ]; positivity
  have hδ_half : ∀ n : ℕ, δ n < 1 / 2 := fun n => by
    dsimp only [δ]
    rw [div_lt_div_iff₀ (by positivity) (by norm_num)]
    linarith [Nat.cast_nonneg (α := ℝ) n]
  -- For each `n`, prove the `δ n`-cutoff inequality using harmonicity of `ψh`.
  have hcut : ∀ n : ℕ,
      ∫ x in D.Ω, (1 - ψh.val x) * min (ψh.val x / δ n) 1 *
        matInnerR (C.M x) (ψh.grad x) (ζ.grad x) ≤
      ∫ x in D.Ω, (if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0) := by
    intro n
    let c1 : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top 1
    let oneSub : WeakH1LinfR D.Ω := c1.sub ψh
    let scaled : WeakH1LinfR D.Ω := {
      val := fun x => (1 / δ n) * ψh.val x
      grad := fun x i => (1 / δ n) * ψh.grad x i
      memLp_val := ψh.memLp_val.const_mul _
      memLp_grad := fun i => (ψh.memLp_grad i).const_mul _
      hasGrad := ψh.hasGrad.smul _
      bound := (1 / δ n) * ψh.bound
      bound_nonneg := mul_nonneg (by positivity) ψh.bound_nonneg
      ae_le := by
        filter_upwards [ψh.ae_le] with x hx
        rw [abs_mul, abs_of_nonneg (by positivity)]
        exact mul_le_mul_of_nonneg_left hx (by positivity)
    }
    -- `min(ψh / δ, 1) = 1 - max(1 - ψh / δ, 0)`
    let oneSubScaled : WeakH1LinfR D.Ω := c1.sub scaled
    obtain ⟨posPart1, hp1_val, hp1_grad, hp1_tr⟩ := posPartLinf_exists hSob oneSubScaled
    let mδ : WeakH1LinfR D.Ω := c1.sub posPart1
    obtain ⟨ζδ, hζδ_val, hζδ_grad, hζδ_tr⟩ := mulRR_exists hSob ζ mδ
    obtain ⟨test, htest_val, htest_grad, htest_tr⟩ := mulRR_exists hSob oneSub ζδ
    -- Show `mδ.val x = min (ψh.val x / δ n) 1` everywhere
    have hmδ_eq : ∀ x, mδ.val x = min (ψh.val x / δ n) 1 := by
      intro x
      change 1 - posPart1.val x = _
      rw [hp1_val x]
      change 1 - max (1 - (1 / δ n) * ψh.val x) 0 = min (ψh.val x / δ n) 1
      have hdiv : (1 / δ n) * ψh.val x = ψh.val x / δ n := by ring
      rw [hdiv]
      rcases le_or_gt (ψh.val x / δ n) 1 with hle | hgt
      · rw [min_eq_left hle, max_eq_left (by linarith)]; ring
      · rw [min_eq_right hgt.le, max_eq_right (by linarith)]; ring
    -- Show `test` vanishes in trace on `Γ₀ ∪ Γ₁`
    have htest_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) test.toWeakH1R := by
      have htr_c1 := tr.traceR_const 1 c1.toWeakH1R (ae_of_all _ fun _ => rfl)
      have htr_oneSub : ∀ᵐ x ∂D.surf, tr.traceR oneSub.toWeakH1R x = 1 - tr.traceR ψh.toWeakH1R x := by
        have hadd := tr.traceR_add oneSub.toWeakH1R ψh.toWeakH1R c1.toWeakH1R
          (ae_of_all _ fun x => by change (1 : ℝ) = (1 - ψh.val x) + ψh.val x; ring)
        filter_upwards [hadd, htr_c1] with x h1 h2; linarith
      have htr_scaled := tr.traceR_smul (1 / δ n) ψh.toWeakH1R scaled.toWeakH1R (ae_of_all _ fun _ => rfl)
      have htr_oneSubScaled : ∀ᵐ x ∂D.surf,
          tr.traceR oneSubScaled.toWeakH1R x = 1 - (1 / δ n) * tr.traceR ψh.toWeakH1R x := by
        have hadd := tr.traceR_add oneSubScaled.toWeakH1R scaled.toWeakH1R c1.toWeakH1R
          (ae_of_all _ fun x => by change (1 : ℝ) = (1 - (1 / δ n) * ψh.val x) + (1 / δ n) * ψh.val x; ring)
        filter_upwards [hadd, htr_c1, htr_scaled] with x h1 h2 h3; linarith
      have htr_mδ : ∀ᵐ x ∂D.surf, tr.traceR mδ.toWeakH1R x = 1 - max (1 - (1 / δ n) * tr.traceR ψh.toWeakH1R x) 0 := by
        have hadd := tr.traceR_add mδ.toWeakH1R posPart1.toWeakH1R c1.toWeakH1R
          (ae_of_all _ fun x => by change (1 : ℝ) = (1 - posPart1.val x) + posPart1.val x; ring)
        filter_upwards [hadd, htr_c1, hp1_tr, htr_oneSubScaled] with x h1 h2 h3 h4
        rw [h3, h4] at h1; linarith
      have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceR test.toWeakH1R x = 0 := by
        filter_upwards [ae_restrict_of_ae htest_tr, ae_restrict_of_ae hζδ_tr,
          ae_restrict_of_ae htr_mδ, hψh.1.1] with x h1 h2 h3 h4
        rw [h1, h2, h3, h4]; simp
      have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceR test.toWeakH1R x = 0 := by
        filter_upwards [ae_restrict_of_ae htest_tr, ae_restrict_of_ae htr_oneSub, hψh.1.2] with x h1 h2 h3
        rw [h1, h2, h3]; simp
      exact ae_restrict_union h0 h1
    -- Test weak harmonicity of `ψh` against `test`.
    have hharm := hψh.2.2 test.toWeakH1R htest_van
    -- Compute pointwise gradient of `test = (1 - ψh) * ζ * min(ψh/δ, 1)` a.e.
    have hpt : ∀ᵐ x ∂volume.restrict D.Ω,
        matInnerR (C.M x) (test.grad x) (ψh.grad x) =
          (1 - ψh.val x) * min (ψh.val x / δ n) 1 * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) -
          (if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0) +
          (if ψh.val x < δ n then ((1 - 2 * ψh.val x) / δ n) * ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0) := by
      have hgrad_zero_δ : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω,
          ψh.val x = δ n → ψh.grad x i = 0 := by
        intro i
        let shifted : WeakH1LinfR D.Ω := ψh.sub (WeakH1LinfR.const D.vol_ne_top (δ n))
        filter_upwards [hSob.grad_zero_on_zero shifted.toWeakH1R i] with x hx heq
        have h0 : shifted.val x = 0 := by change ψh.val x - δ n = 0; linarith
        have hg := hx h0
        change ψh.grad x i - 0 = 0 at hg
        linarith
      filter_upwards [C.M_elliptic, hψh.2.1, ae_all_iff.mpr htest_grad,
        ae_all_iff.mpr hζδ_grad, ae_all_iff.mpr hp1_grad, ae_all_iff.mpr hgrad_zero_δ]
        with x hMx hψ_rng htg hζg hpg hgz
      have hδp : 0 < δ n := hδ_pos n
      have hmδ_grad : ∀ i : Fin d, mδ.grad x i = if ψh.val x < δ n then (1 / δ n) * ψh.grad x i else 0 := by
        intro i
        change 0 - posPart1.grad x i = _
        rw [hpg i]
        have hcond : (0 < oneSubScaled.val x) ↔ ψh.val x < δ n := by
          change 0 < 1 - (1 / δ n) * ψh.val x ↔ ψh.val x < δ n
          have : (1 / δ n) * ψh.val x = ψh.val x / δ n := by ring
          rw [this, sub_pos, div_lt_one hδp]
        by_cases hlt : ψh.val x < δ n
        · rw [if_pos (hcond.mpr hlt), if_pos hlt]
          change 0 - (0 - (1 / δ n) * ψh.grad x i) = _
          ring
        · rw [if_neg (mt hcond.mp hlt), if_neg hlt]; ring
      have htg_eval : ∀ i : Fin d,
          test.grad x i =
            (1 - ψh.val x) * min (ψh.val x / δ n) 1 * ζ.grad x i +
            (-min (ψh.val x / δ n) 1 + (if ψh.val x < δ n then (1 - ψh.val x) / δ n else 0)) *
              ζ.val x * ψh.grad x i := by
        intro i
        rw [htg i, hζg i, hζδ_val x, hmδ_eq x, hmδ_grad i]
        change (0 - ψh.grad x i) * (ζ.val x * min (ψh.val x / δ n) 1) +
          (1 - ψh.val x) * (ζ.grad x i * min (ψh.val x / δ n) 1 +
            ζ.val x * (if ψh.val x < δ n then 1 / δ n * ψh.grad x i else 0)) = _
        split_ifs <;> ring
      -- Expand `matInnerR (C.M x) (test.grad x) (ψh.grad x)`
      have hgrad_vec : test.grad x = fun i =>
          ((1 - ψh.val x) * min (ψh.val x / δ n) 1) * ζ.grad x i +
          ((-min (ψh.val x / δ n) 1 + (if ψh.val x < δ n then (1 - ψh.val x) / δ n else 0)) * ζ.val x) * ψh.grad x i := by
        ext i; exact htg_eval i
      rw [hgrad_vec, matInnerR_add_left, matInnerR_smul_left, matInnerR_smul_left,
        matInnerR_symm hMx.1 (ζ.grad x) (ψh.grad x)]
      change _ = _
      rcases lt_trichotomy (ψh.val x) (δ n) with hlt | heq | hgt
      · have hnotgt : ¬ (δ n < ψh.val x) := not_lt.mpr hlt.le
        have hmin : min (ψh.val x / δ n) 1 = ψh.val x / δ n := min_eq_left ((div_le_one hδp).mpr hlt.le)
        rw [if_pos hlt, if_neg hnotgt, if_pos hlt, hmin]
        unfold matNormSqR
        have hcoeff : -(ψh.val x / δ n) + (1 - ψh.val x) / δ n = (1 - 2 * ψh.val x) / δ n := by
          field_simp [hδp.ne']; ring
        rw [hcoeff]; ring
      · have hzero : ψh.grad x = 0 := funext fun i => hgz i heq
        have hM0 : matNormSqR (C.M x) (ψh.grad x) = 0 := by rw [hzero]; unfold matNormSqR matInnerR; simp
        have hM0' : matInnerR (C.M x) (ψh.grad x) (ψh.grad x) = 0 := hM0
        rw [hM0', hM0]
        simp
      · have hnotlt : ¬ (ψh.val x < δ n) := not_lt.mpr hgt.le
        have hmin : min (ψh.val x / δ n) 1 = 1 := min_eq_right ((one_le_div hδp).mpr hgt.le)
        rw [if_neg hnotlt, if_pos hgt, if_neg hnotlt, hmin]
        unfold matNormSqR; ring
    -- Show the third term on the RHS is `≥ 0` a.e. (since `1 - 2 ψh > 0` on `{ψh < δ n < 1/2}` and `ζ ≥ 0`).
    have h3_nn : ∀ᵐ x ∂volume.restrict D.Ω,
        0 ≤ (if ψh.val x < δ n then ((1 - 2 * ψh.val x) / δ n) * ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0) := by
      filter_upwards [C.M_elliptic, hζ_nn] with x hMx hζx
      split_ifs with hlt
      · have h12 : 0 ≤ 1 - 2 * ψh.val x := by linarith [hδ_half n]
        have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
        have hδp : 0 < δ n := hδ_pos n
        positivity
      · exact le_rfl
    -- Integrability of the three pieces
    have hI_test := integrable_matInnerR C test.memLp_grad ψh.memLp_grad
    have hI_1 : Integrable (fun x => (1 - ψh.val x) * min (ψh.val x / δ n) 1 *
        matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) (volume.restrict D.Ω) := by
      have hM := integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad
      refine (hM.norm.const_mul 1).mono ?_ ?_
      · exact (((aestronglyMeasurable_const.sub ψh.memLp_val.aestronglyMeasurable).mul
          (((continuous_id.div_const (δ n)).comp_aestronglyMeasurable ψh.memLp_val.aestronglyMeasurable).inf aestronglyMeasurable_const)).mul
          hM.aestronglyMeasurable)
      · filter_upwards [hψh.2.1] with x hx
        have hδp : 0 < δ n := hδ_pos n
        have h1 : 0 ≤ 1 - ψh.val x ∧ 1 - ψh.val x ≤ 1 := ⟨by linarith, by linarith⟩
        have h2 : 0 ≤ min (ψh.val x / δ n) 1 ∧ min (ψh.val x / δ n) 1 ≤ 1 :=
          ⟨le_min (div_nonneg hx.1 hδp.le) zero_le_one, min_le_right _ _⟩
        simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1, one_mul, abs_abs]
        have hprod : (1 - ψh.val x) * min (ψh.val x / δ n) 1 ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
        exact mul_le_of_le_one_left (abs_nonneg _) hprod
    have hI_dom : Integrable (fun x => ζ.val x * matNormSqR (C.M x) (ψh.grad x)) (volume.restrict D.Ω) := by
      have hM := integrable_matNormSqR C ψh.memLp_grad
      refine (hM.const_mul ζ.bound).mono (ζ.memLp_val.aestronglyMeasurable.mul hM.aestronglyMeasurable) ?_
      filter_upwards [C.M_elliptic, ζ.ae_le] with x hMx hζx
      have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ζ.bound_nonneg hnn)]
      exact mul_le_mul_of_nonneg_right hζx hnn
    have hI_2 : Integrable (fun x => if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0)
        (volume.restrict D.Ω) := by
      let ψm := ψh.memLp_val.aestronglyMeasurable.mk ψh.val
      have hψm_eq : ψh.val =ᵐ[volume.restrict D.Ω] ψm := ψh.memLp_val.aestronglyMeasurable.ae_eq_mk
      have hset : MeasurableSet {x : Ed d | δ n < ψm x} :=
        measurableSet_lt measurable_const ψh.memLp_val.aestronglyMeasurable.measurable_mk
      have hind : Integrable ({x : Ed d | δ n < ψm x}.indicator
          (fun x => ζ.val x * matNormSqR (C.M x) (ψh.grad x))) (volume.restrict D.Ω) :=
        hI_dom.indicator hset
      refine hind.congr ?_
      filter_upwards [hψm_eq] with x hx
      simp only [Set.indicator, Set.mem_setOf_eq, hx]
    -- Combine via `integral_le_integral`
    have hle_ae : ∀ᵐ x ∂volume.restrict D.Ω,
        (1 - ψh.val x) * min (ψh.val x / δ n) 1 * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) -
          (if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0) ≤
        matInnerR (C.M x) (test.grad x) (ψh.grad x) := by
      filter_upwards [hpt, h3_nn] with x h1 h2; linarith
    have hI_sub : Integrable (fun x => (1 - ψh.val x) * min (ψh.val x / δ n) 1 *
        matInnerR (C.M x) (ψh.grad x) (ζ.grad x) -
        (if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0)) (volume.restrict D.Ω) :=
      hI_1.sub hI_2
    have hle := integral_mono_ae hI_sub hI_test hle_ae
    rw [integral_sub hI_1 hI_2, hharm] at hle
    linarith
  -- Now let `n → ∞` using Dominated Convergence on both sides!
  have hI_rhs : Integrable (fun x => ζ.val x * matNormSqR (C.M x) (ψh.grad x)) (volume.restrict D.Ω) := by
    have hM := integrable_matNormSqR C ψh.memLp_grad
    refine (hM.const_mul ζ.bound).mono (ζ.memLp_val.aestronglyMeasurable.mul hM.aestronglyMeasurable) ?_
    filter_upwards [C.M_elliptic, ζ.ae_le] with x hMx hζx
    have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ζ.bound_nonneg hnn)]
    exact mul_le_mul_of_nonneg_right hζx hnn
  have hRHS_le : ∀ n : ℕ,
      ∫ x in D.Ω, (if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0) ≤
      ∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x) := by
    intro n
    have hI_2n : Integrable (fun x => if δ n < ψh.val x then ζ.val x * matNormSqR (C.M x) (ψh.grad x) else 0)
        (volume.restrict D.Ω) := by
      let ψm := ψh.memLp_val.aestronglyMeasurable.mk ψh.val
      have hψm_eq : ψh.val =ᵐ[volume.restrict D.Ω] ψm := ψh.memLp_val.aestronglyMeasurable.ae_eq_mk
      have hset : MeasurableSet {x : Ed d | δ n < ψm x} :=
        measurableSet_lt measurable_const ψh.memLp_val.aestronglyMeasurable.measurable_mk
      refine (hI_rhs.indicator hset).congr ?_
      filter_upwards [hψm_eq] with x hx
      simp only [Set.indicator, Set.mem_setOf_eq, hx]
    refine integral_mono_ae hI_2n hI_rhs ?_
    filter_upwards [C.M_elliptic, hζ_nn] with x hMx hζx
    split_ifs
    · exact le_rfl
    · exact mul_nonneg hζx (matNormSqR_nonneg C.m_min_pos.le hMx _)
  -- LHS converges to `∫ (1 - ψh) ∇ψh · M ∇ζ` as `n → ∞` by DCT!
  have hLHS_tendsto : Tendsto
      (fun n : ℕ => ∫ x in D.Ω, (1 - ψh.val x) * min (ψh.val x / δ n) 1 *
        matInnerR (C.M x) (ψh.grad x) (ζ.grad x))
      atTop
      (𝓝 (∫ x in D.Ω, (1 - ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))) := by
    refine tendsto_integral_of_dominated_convergence
      (fun x => |matInnerR (C.M x) (ψh.grad x) (ζ.grad x)|) ?_ (integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad).norm ?_ ?_
    · intro n
      exact (((aestronglyMeasurable_const.sub ψh.memLp_val.aestronglyMeasurable).mul
        (((continuous_id.div_const (δ n)).comp_aestronglyMeasurable ψh.memLp_val.aestronglyMeasurable).inf aestronglyMeasurable_const)).mul
        (integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad).aestronglyMeasurable)
    · intro n
      filter_upwards [hψh.2.1] with x hx
      have hδp : 0 < δ n := hδ_pos n
      have h1 : 0 ≤ 1 - ψh.val x ∧ 1 - ψh.val x ≤ 1 := ⟨by linarith, by linarith⟩
      have h2 : 0 ≤ min (ψh.val x / δ n) 1 ∧ min (ψh.val x / δ n) 1 ≤ 1 :=
        ⟨le_min (div_nonneg hx.1 hδp.le) zero_le_one, min_le_right _ _⟩
      rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg h1.1, abs_of_nonneg h2.1]
      have hprod : (1 - ψh.val x) * min (ψh.val x / δ n) 1 ≤ 1 := mul_le_one₀ h1.2 h2.1 h2.2
      exact mul_le_of_le_one_left (abs_nonneg _) hprod
    · filter_upwards [hψh.2.1, ae_all_iff.mpr (hSob.grad_zero_on_zero ψh.toWeakH1R)] with x hx hgz
      rcases eq_or_lt_of_le hx.1 with h0 | hpos
      · have hg0 : ψh.grad x = 0 := funext fun i => hgz i h0.symm
        have hM0 : matInnerR (C.M x) (ψh.grad x) (ζ.grad x) = 0 := by rw [hg0]; unfold matInnerR; simp
        simp [hM0]
      · refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_gt_atTop (Nat.ceil (1 / ψh.val x))] with n hn
        have hle : δ n ≤ ψh.val x := by
          dsimp only [δ]
          rw [div_le_iff₀ (by positivity)]
          have h1 : 1 / ψh.val x < (n : ℝ) := lt_of_le_of_lt (Nat.le_ceil _) (Nat.cast_lt.mpr hn)
          have h2 : 1 < (n : ℝ) * ψh.val x := (div_lt_iff₀ hpos).mp h1
          nlinarith
        have hmin : min (ψh.val x / δ n) 1 = 1 := min_eq_right ((one_le_div (hδ_pos n)).mpr hle)
        rw [hmin, mul_one]
  exact le_of_tendsto hLHS_tendsto (Eventually.of_forall fun n => le_trans (hcut n) (hRHS_le n))

/-- Symmetry counterpart of Step 5 (`ψh ↔ 1 - ψh`):
`∫_Ω ψh ∇ψh · M ∇ζ dV ≥ - ∫_Ω ζ |∇ψh|_M² dV`. -/
theorem lem_masterB_step5_self {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {ζ : WeakH1LinfR D.Ω} (hζ_nn : ∀ᵐ x ∂volume.restrict D.Ω, 0 ≤ ζ.val x) :
    -(∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x)) ≤
    ∫ x in D.Ω, ψh.val x * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) := by
  -- Swap `Γ₀` and `Γ₁` and apply `lem_masterB_step5_one_sub` to `1 - ψh`!
  let D' : GLDomain d := { D with Γ₀ := D.Γ₁, Γ₁ := D.Γ₀, meas_Γ₀ := D.meas_Γ₁, meas_Γ₁ := D.meas_Γ₀, disj_01 := D.disj_01.symm }
  let tr' : TraceOp D' := {
    traceC := tr.traceC, traceR := tr.traceR,
    memLp_traceC := tr.memLp_traceC, memLp_traceR := tr.memLp_traceR,
    traceC_add := tr.traceC_add, traceC_smul := tr.traceC_smul,
    traceR_add := tr.traceR_add, traceR_smul := tr.traceR_smul,
    traceR_const := tr.traceR_const, trace_ofReal := tr.trace_ofReal,
    traceC_conj := tr.traceC_conj, traceC_re := tr.traceC_re,
    traceC_mul := tr.traceC_mul, traceC_mul_contDiff := tr.traceC_mul_contDiff,
    traceR_compC1 := tr.traceR_compC1, traceR_posPart := tr.traceR_posPart
  }
  let hSob' : ClassicalSobolevCalculus D' tr' := {
    mulCC := hSob.mulCC, compC1 := hSob.compC1,
    posPart := hSob.posPart, grad_zero_on_zero := hSob.grad_zero_on_zero
  }
  let c1 : WeakH1LinfR D'.Ω := WeakH1LinfR.const D.vol_ne_top 1
  let ψh' : WeakH1LinfR D'.Ω := c1.sub ψh
  have htr_c1 := tr.traceR_const 1 c1.toWeakH1R (ae_of_all _ fun _ => rfl)
  have htr_sub : ∀ᵐ x ∂D.surf, tr.traceR ψh'.toWeakH1R x = 1 - tr.traceR ψh.toWeakH1R x := by
    have hadd := tr.traceR_add ψh'.toWeakH1R ψh.toWeakH1R c1.toWeakH1R
      (ae_of_all _ fun x => by change (1 : ℝ) = (1 - ψh.val x) + ψh.val x; ring)
    filter_upwards [hadd, htr_c1] with x h1 h2; linarith
  have hψh' : IsHarmonicPotential D' C.M tr' ψh' := by
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
    · filter_upwards [ae_restrict_of_ae htr_sub, hψh.1.2] with x h1 h2; linarith
    · filter_upwards [ae_restrict_of_ae htr_sub, hψh.1.1] with x h1 h2; linarith
    · filter_upwards [hψh.2.1] with x hx
      change 0 ≤ 1 - ψh.val x ∧ 1 - ψh.val x ≤ 1
      exact ⟨by linarith, by linarith⟩
    · intro z hz
      have hz' : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) z := by
        change VanishesOnR tr (D.Γ₁ ∪ D.Γ₀) z at hz
        rwa [Set.union_comm] at hz
      have h0 := hψh.2.2 z hz'
      have hneg : ∫ x in D.Ω, matInnerR (C.M x) (z.grad x) (ψh'.grad x) =
          - ∫ x in D.Ω, matInnerR (C.M x) (z.grad x) (ψh.grad x) := by
        rw [← integral_neg]
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        change matInnerR (C.M x) (z.grad x) (fun i => 0 - ψh.grad x i) = _
        have : (fun i => (0 : ℝ) - ψh.grad x i) = fun i => (-1 : ℝ) * ψh.grad x i := by ext i; ring
        rw [this, matInnerR_smul_right]; ring
      rw [hneg, h0, neg_zero]
  have hstep := lem_masterB_step5_one_sub (D := D') (C := C) (tr := tr') hSob' hψh' hζ_nn
  have hL : ∫ x in D'.Ω, (1 - ψh'.val x) * matInnerR (C.M x) (ψh'.grad x) (ζ.grad x) =
      -(∫ x in D.Ω, ψh.val x * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) := by
    rw [← integral_neg]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change (1 - (1 - ψh.val x)) * matInnerR (C.M x) (fun i => 0 - ψh.grad x i) (ζ.grad x) = _
    have : (fun i => (0 : ℝ) - ψh.grad x i) = fun i => (-1 : ℝ) * ψh.grad x i := by ext i; ring
    rw [this, matInnerR_smul_left]; ring
  have hR : ∫ x in D'.Ω, ζ.val x * matNormSqR (C.M x) (ψh'.grad x) =
      ∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    change ζ.val x * matNormSqR (C.M x) (fun i => 0 - ψh.grad x i) = _
    have : (fun i => (0 : ℝ) - ψh.grad x i) = fun i => (-1 : ℝ) * ψh.grad x i := by ext i; ring
    rw [this, matNormSqR_smul]; ring
  rw [hL, hR] at hstep
  linarith

/-- **Lemma 4 (`lem:masterB`, Master Identity B)**: Weak Harmonic-Foliated `η`-Modulus Inequality.
Holds on arbitrary bounded Lipschitz domains with zero `C²` regularity assumed on `∂Ω` or `ψ_harm`. -/
theorem lem_masterB {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (f f' f'' : ℝ → ℝ)
    (hf0 : f 0 = 0) (hf1 : f 1 = 0) (hf'0 : 0 ≤ f' 0) (hf'1 : f' 1 ≤ 0)
    (hf_deriv : ∀ s ∈ Icc (-ψh.bound) ψh.bound, HasDerivAt f (f' s) s)
    (hf'_deriv : ∀ s ∈ Icc (-ψh.bound) ψh.bound, HasDerivAt f' (f'' s) s)
    (hf''_cont : ContinuousOn f'' (Icc (-ψh.bound) ψh.bound)) :
    (∫ x in D.Ω, f (ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) +
    (∫ x in D.Γ_R, (1 / D.b x) * f (tr.traceR ψh.toWeakH1R x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf) ≤
    (∫ x in D.Ω, f (ψh.val x) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2) +
    (1 / 2 : ℝ) * (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) +
    ((f' 0 + |f' 1|) / 2) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R := by
  have hf'_cont : ContinuousOn f' (Icc (-ψh.bound) ψh.bound) := fun s hs =>
    (hf'_deriv s hs).continuousAt.continuousWithinAt
  -- Step 1: `ζ = M_∞² - |ψ|² ≥ 0` a.e.
  obtain ⟨ns, hns_val, hns_grad, _⟩ := normSq_exists hSob ψ
  let cM : WeakH1LinfR D.Ω := WeakH1LinfR.const D.vol_ne_top M_inf_sq
  let ζ : WeakH1LinfR D.Ω := cM.sub ns
  have hζ_nn : ∀ᵐ x ∂volume.restrict D.Ω, 0 ≤ ζ.val x := by
    filter_upwards [hψ_le] with x hx
    change 0 ≤ M_inf_sq - ns.val x; rw [hns_val x]; linarith
  -- Step 2: `η = f(ψh)`, test `(GL-w)` with `φ = η ψ` and take real parts.
  obtain ⟨η, hη_val, hη_grad, hη_tr⟩ := hSob.compC1 ψh f f' hf_deriv hf'_cont
  obtain ⟨φ, hφ_val, hφ_grad, hφ_tr⟩ := mulRC_exists hSob η ψ
  have hφ_van : VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ.toWeakH1C := by
    have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceC φ.toWeakH1C x = 0 := by
      filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hη_tr, hψh.1.1] with x h1 h2 h3
      rw [h1, h2, h3, hf0]; simp
    have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceC φ.toWeakH1C x = 0 := by
      filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hη_tr, hψh.1.2] with x h1 h2 h3
      rw [h1, h2, h3, hf1]; simp
    exact ae_restrict_union h0 h1
  have hre := gl_real_part (hψ φ.toWeakH1C hφ_van)
  -- Express Step 2 identity (eq. 10)
  have hI_ηD : Integrable (fun x => f (ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x))
      (volume.restrict D.Ω) := by
    have hD := integrable_matNormSqC C (memLp_covGrad C ψ.toWeakH1C)
    refine (hD.const_mul η.bound).mono ?_ ?_
    · have hmeas : AEStronglyMeasurable (fun x => f (ψh.val x)) (volume.restrict D.Ω) := by
        simpa only [← hη_val] using η.memLp_val.aestronglyMeasurable
      exact hmeas.mul hD.aestronglyMeasurable
    · filter_upwards [C.M_elliptic, η.ae_le] with x hMx hηx
      have hnn := matNormSqC_nonneg C.m_min_pos.le hMx (covGrad C.A ψ.val ψ.grad x)
      rw [← hη_val x, Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
          Real.norm_eq_abs, abs_of_nonneg (mul_nonneg η.bound_nonneg hnn)]
      exact mul_le_mul_of_nonneg_right hηx hnn
  have hI_f' : Integrable (fun x => f' (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))
      (volume.restrict D.Ω) := by
    have hM := integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf'_cont
    have hK0 : 0 ≤ max K 0 := le_max_right K 0
    have hmeas : AEStronglyMeasurable (fun x => f' (ψh.val x)) (volume.restrict D.Ω) :=
      aestronglyMeasurable_comp_of_continuousOn_Icc ψh.bound_nonneg ψh.memLp_val.aestronglyMeasurable ψh.ae_le hf'_cont
    refine (hM.norm.const_mul (max K 0)).mono (hmeas.mul hM.aestronglyMeasurable) ?_
    filter_upwards [ψh.ae_le] with x hx
    have hmem : ψh.val x ∈ Icc (-ψh.bound) ψh.bound := abs_le.mp hx
    have hf'le : |f' (ψh.val x)| ≤ max K 0 := le_trans (by simpa [Real.norm_eq_abs] using hK _ hmem) (le_max_left K 0)
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hK0 (norm_nonneg _)), Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right hf'le (abs_nonneg _)
  have hStep2 : (∫ x in D.Ω, f (ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) -
      (1 / 2 : ℝ) * (∫ x in D.Ω, f' (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) +
      (∫ x in D.Γ_R, (1 / D.b x) * f (tr.traceR ψh.toWeakH1R x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf) =
      ∫ x in D.Ω, f (ψh.val x) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 := by
    have hVol : ∫ x in D.Ω, (matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)).re =
        (∫ x in D.Ω, f (ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x)) -
        (1 / 2 : ℝ) * (∫ x in D.Ω, f' (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) := by
      rw [← integral_const_mul, ← integral_sub hI_ηD (hI_f'.const_mul (1 / 2))]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hφ_grad, ae_all_iff.mpr hη_grad, ae_all_iff.mpr hns_grad] with x h1 h2 h3
      have hDφ : covGrad C.A φ.val φ.grad x =
          fun i => (f (ψh.val x) : ℂ) * covGrad C.A ψ.val ψ.grad x i +
            ((f' (ψh.val x) * ψh.grad x i : ℝ) : ℂ) * ψ.val x := by
        ext i; unfold covGrad; rw [h1 i, hφ_val x, hη_val x, h2 i]; push_cast; ring
      rw [hDφ, matInnerC_add_left, Complex.add_re]
      have ht1 : (matInnerC (C.M x) (fun i => (f (ψh.val x) : ℂ) * covGrad C.A ψ.val ψ.grad x i)
          (covGrad C.A ψ.val ψ.grad x)).re =
          f (ψh.val x) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) := by
        rw [matInnerC_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl
      have ht2 : (matInnerC (C.M x) (fun i => ((f' (ψh.val x) * ψh.grad x i : ℝ) : ℂ) * ψ.val x)
          (covGrad C.A ψ.val ψ.grad x)).re =
          -((1 / 2 : ℝ) * (f' (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))) := by
        unfold matInnerC matInnerR
        simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hre_eq := re_star_grad_eq_re_star_covGrad (A := C.A) (ψ.val x) (ψ.grad x) x j
        have hζj : ζ.grad x j = -(2 * ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j).re) := by
          change 0 - ns.grad x j = _
          rw [zero_sub, h3 j]; exact congrArg (fun t => -(2 * t)) hre_eq
        have hterm : ((f' (ψh.val x) * ψh.grad x i : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.val x) * (C.M x i j : ℂ) *
              covGrad C.A ψ.val ψ.grad x j =
            ((f' (ψh.val x) * ψh.grad x i * C.M x i j : ℝ) : ℂ) *
              ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j) := by push_cast; ring
        rw [hterm, Complex.re_ofReal_mul, hζj]; ring
      rw [ht1, ht2]; ring
    have hRob : ∫ x in D.Γ_R,
        (((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re ∂D.surf =
        ∫ x in D.Γ_R, (1 / D.b x) * f (tr.traceR ψh.toWeakH1R x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf := by
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hφ_tr, ae_restrict_of_ae hη_tr] with x h1 h2
      rw [h1, h2]
      have hψ2 : (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
          ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hfac : ((1 / D.b x : ℝ) : ℂ) *
            star ((f (tr.traceR ψh.toWeakH1R x) : ℂ) * tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
          (((1 / D.b x) * f (tr.traceR ψh.toWeakH1R x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        calc ((1 / D.b x : ℝ) : ℂ) * ((f (tr.traceR ψh.toWeakH1R x) : ℂ) * (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x)) *
              tr.traceC ψ.toWeakH1C x
            = ((1 / D.b x : ℝ) : ℂ) * (f (tr.traceR ψh.toWeakH1R x) : ℂ) *
                ((starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x) := by ring
          _ = _ := by rw [hψ2]; push_cast; ring
      rw [hfac, Complex.ofReal_re]
    have hRHS : ∫ x in D.Ω, (star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re =
        ∫ x in D.Ω, f (ψh.val x) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 := by
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hφ_val x, hη_val x]
      have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hfac : star ((f (ψh.val x) : ℂ) * ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
          (((f (ψh.val x) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ)) : ℂ) := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        calc (f (ψh.val x) : ℂ) * (starRingEnd ℂ) (ψ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x
            = (f (ψh.val x) : ℂ) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) *
                ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by ring
          _ = _ := by rw [hψ2]; push_cast; ring
      rw [hfac, Complex.ofReal_re]
    rw [hVol, hRob, hRHS] at hre
    exact hre
  -- Step 3 & 4: `g̃(s) = f'(s) - f'(0)(1 - s) - f'(1) s`, `g̃(0) = g̃(1) = 0`, `g̃'(s) = f''(s) + f'(0) - f'(1)`.
  let gt : ℝ → ℝ := fun s => f' s - f' 0 * (1 - s) - f' 1 * s
  let gt' : ℝ → ℝ := fun s => f'' s + f' 0 - f' 1
  have hgt_deriv : ∀ s ∈ Icc (-ψh.bound) ψh.bound, HasDerivAt gt (gt' s) s := by
    intro s hs
    have h1 := hf'_deriv s hs
    have h2 : HasDerivAt (fun t : ℝ => f' 0 * (1 - t)) (-(f' 0)) s := by
      simpa using ((hasDerivAt_const s (1 : ℝ)).sub (hasDerivAt_id s)).const_mul (f' 0)
    have h3 : HasDerivAt (fun t : ℝ => f' 1 * t) (f' 1) s := by
      simpa using (hasDerivAt_id s).const_mul (f' 1)
    convert (h1.sub h2).sub h3 using 1; ring
  have hgt'_cont : ContinuousOn gt' (Icc (-ψh.bound) ψh.bound) :=
    (hf''_cont.add continuousOn_const).sub continuousOn_const
  obtain ⟨gt_ψh, hgt_val, hgt_grad, hgt_tr⟩ := hSob.compC1 ψh gt gt' hgt_deriv hgt'_cont
  obtain ⟨gtζ, hgtζ_val, hgtζ_grad, hgtζ_tr⟩ := mulRR_exists hSob gt_ψh ζ
  have hgt_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) gt_ψh.toWeakH1R := by
    have h0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceR gt_ψh.toWeakH1R x = 0 := by
      filter_upwards [ae_restrict_of_ae hgt_tr, hψh.1.1] with x h1 h2
      rw [h1, h2]; simp [gt]
    have h1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceR gt_ψh.toWeakH1R x = 0 := by
      filter_upwards [ae_restrict_of_ae hgt_tr, hψh.1.2] with x h1 h2
      rw [h1, h2]; simp [gt]
    exact ae_restrict_union h0 h1
  have hgtζ_van : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) gtζ.toWeakH1R := by
    filter_upwards [ae_restrict_of_ae hgtζ_tr, hgt_van] with x h1 h2
    rw [h1, h2, zero_mul]
  -- Step 4 identity: `∫ g̃(ψh) ∇ψh · M ∇ζ = - ∫ g̃'(ψh) |∇ψh|_M² ζ`.
  have hI_gt_grad : Integrable (fun x => gt (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))
      (volume.restrict D.Ω) := by
    have hM := integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad
    refine (hM.norm.const_mul gt_ψh.bound).mono ?_ ?_
    · have hmeas : AEStronglyMeasurable (fun x => gt (ψh.val x)) (volume.restrict D.Ω) := by
        simpa only [← hgt_val] using gt_ψh.memLp_val.aestronglyMeasurable
      exact hmeas.mul hM.aestronglyMeasurable
    · filter_upwards [gt_ψh.ae_le] with x hx
      rw [← hgt_val x, Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
          abs_of_nonneg (mul_nonneg gt_ψh.bound_nonneg (norm_nonneg _)), Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_right hx (abs_nonneg _)
  have hI_f'' : Integrable (fun x => f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x)) (volume.restrict D.Ω) := by
    have hM := integrable_matNormSqR C ψh.memLp_grad
    obtain ⟨K, hK⟩ := isCompact_Icc.exists_bound_of_continuousOn hf''_cont
    have hK0 : 0 ≤ max K 0 := le_max_right K 0
    have hmeas := aestronglyMeasurable_comp_of_continuousOn_Icc ψh.bound_nonneg
      ψh.memLp_val.aestronglyMeasurable ψh.ae_le hf''_cont
    refine (hM.const_mul (max K 0)).mono (hmeas.mul hM.aestronglyMeasurable) ?_
    filter_upwards [C.M_elliptic, ψh.ae_le] with x hMx hx
    have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
    have hle : |f'' (ψh.val x)| ≤ max K 0 := le_trans (by simpa [Real.norm_eq_abs] using hK _ (abs_le.mp hx)) (le_max_left K 0)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg hK0 hnn)]
    exact mul_le_mul_of_nonneg_right hle hnn
  have hI_G := integrable_matNormSqR C ψh.memLp_grad
  have hI_gt'_G : Integrable (fun x => gt' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x)) (volume.restrict D.Ω) := by
    have h1 := hI_f''.add (hI_G.const_mul (f' 0 - f' 1))
    refine h1.congr (ae_of_all _ fun x => by dsimp only [Pi.add_apply, gt']; ring)
  have hI_gt'_ζ : Integrable (fun x => gt' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x)
      (volume.restrict D.Ω) := by
    refine (hI_gt'_G.norm.const_mul ζ.bound).mono (hI_gt'_G.aestronglyMeasurable.mul ζ.memLp_val.aestronglyMeasurable) ?_
    filter_upwards [ζ.ae_le] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ζ.bound_nonneg (norm_nonneg _)), Real.norm_eq_abs]
    nlinarith [abs_nonneg (gt' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x))]
  have hStep4 : ∫ x in D.Ω, gt (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) =
      -(∫ x in D.Ω, gt' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x) := by
    have h0 := hψh.2.2 gtζ.toWeakH1R hgtζ_van
    have hsplit : ∫ x in D.Ω, matInnerR (C.M x) (gtζ.grad x) (ψh.grad x) =
        (∫ x in D.Ω, gt' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x) +
        (∫ x in D.Ω, gt (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) := by
      rw [← integral_add hI_gt'_ζ hI_gt_grad]
      refine integral_congr_ae ?_
      filter_upwards [C.M_elliptic, ae_all_iff.mpr hgtζ_grad, ae_all_iff.mpr hgt_grad] with x hMx h1 h2
      have hgv : gtζ.grad x = fun i => (gt' (ψh.val x) * ζ.val x) * ψh.grad x i + gt (ψh.val x) * ζ.grad x i := by
        ext i; rw [h1 i, h2 i, hgt_val x]; ring
      rw [hgv, matInnerR_add_left, matInnerR_smul_left, matInnerR_smul_left,
          matInnerR_symm hMx.1 (ζ.grad x) (ψh.grad x)]
      unfold matNormSqR; ring
    linarith
  -- Step 7 identity: `∫ f''(ψh) |∇ψh|_M² = -(f'(0) + |f'(1)|) G_M`.
  have hStep7 : ∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) =
      -(f' 0 + |f' 1|) * conductance D.Ω C.M ψh.toWeakH1R := by
    have h0 := hψh.2.2 gt_ψh.toWeakH1R hgt_van
    have heq : ∫ x in D.Ω, matInnerR (C.M x) (gt_ψh.grad x) (ψh.grad x) =
        (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x)) +
        (f' 0 - f' 1) * conductance D.Ω C.M ψh.toWeakH1R := by
      unfold conductance
      rw [← integral_const_mul, ← integral_add hI_f'' (hI_G.const_mul (f' 0 - f' 1))]
      refine integral_congr_ae ?_
      filter_upwards [ae_all_iff.mpr hgt_grad] with x h1
      have hgv : gt_ψh.grad x = fun i => gt' (ψh.val x) * ψh.grad x i := funext fun i => h1 i
      rw [hgv, matInnerR_smul_left]
      unfold matNormSqR; dsimp only [gt']; ring
    have habs : |f' 1| = -f' 1 := abs_of_nonpos hf'1
    have hfsum : f' 0 - f' 1 = f' 0 + |f' 1| := by linarith
    rw [hfsum] at heq
    linarith
  -- Step 5 & 6: combine `lem_masterB_step5_one_sub`, `lem_masterB_step5_self`, and `hStep4`.
  have h5a := lem_masterB_step5_one_sub hSob hψh hζ_nn
  have h5b := lem_masterB_step5_self hSob hψh hζ_nn
  have hI_1sub : Integrable (fun x => (1 - ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))
      (volume.restrict D.Ω) := by
    have hM := integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad
    refine (hM.norm.const_mul 1).mono
      ((aestronglyMeasurable_const.sub ψh.memLp_val.aestronglyMeasurable).mul hM.aestronglyMeasurable) ?_
    filter_upwards [hψh.2.1] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg (by linarith : 0 ≤ 1 - ψh.val x), one_mul, abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) (by linarith)
  have hI_self : Integrable (fun x => ψh.val x * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))
      (volume.restrict D.Ω) := by
    have hM := integrable_matInnerR C ψh.memLp_grad ζ.memLp_grad
    refine (hM.norm.const_mul 1).mono (ψh.memLp_val.aestronglyMeasurable.mul hM.aestronglyMeasurable) ?_
    filter_upwards [hψh.2.1] with x hx
    simp only [Real.norm_eq_abs, abs_mul, abs_of_nonneg hx.1, one_mul, abs_abs]
    exact mul_le_of_le_one_left (abs_nonneg _) hx.2
  have hDecomp : ∫ x in D.Ω, f' (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) =
      f' 0 * (∫ x in D.Ω, (1 - ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) +
      f' 1 * (∫ x in D.Ω, ψh.val x * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) +
      (∫ x in D.Ω, gt (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) := by
    have hI_01 : Integrable (fun x => f' 0 * ((1 - ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x)) +
        f' 1 * (ψh.val x * matInnerR (C.M x) (ψh.grad x) (ζ.grad x))) (volume.restrict D.Ω) :=
      (hI_1sub.const_mul (f' 0)).add (hI_self.const_mul (f' 1))
    rw [← integral_const_mul, ← integral_const_mul,
        ← integral_add (hI_1sub.const_mul (f' 0)) (hI_self.const_mul (f' 1)),
        ← integral_add hI_01 hI_gt_grad]
    refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [gt]; ring)
  have hI_f''_ζ : Integrable (fun x => f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x)
      (volume.restrict D.Ω) := by
    refine (hI_f''.norm.const_mul ζ.bound).mono (hI_f''.aestronglyMeasurable.mul ζ.memLp_val.aestronglyMeasurable) ?_
    filter_upwards [ζ.ae_le] with x hx
    rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg ζ.bound_nonneg (norm_nonneg _)), Real.norm_eq_abs]
    nlinarith [abs_nonneg (f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x))]
  have hI_ζG : Integrable (fun x => ζ.val x * matNormSqR (C.M x) (ψh.grad x)) (volume.restrict D.Ω) := by
    refine (hI_G.const_mul ζ.bound).mono (ζ.memLp_val.aestronglyMeasurable.mul hI_G.aestronglyMeasurable) ?_
    filter_upwards [C.M_elliptic, ζ.ae_le] with x hMx hx
    have hnn := matNormSqR_nonneg C.m_min_pos.le hMx (ψh.grad x)
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hnn,
        Real.norm_eq_abs, abs_of_nonneg (mul_nonneg ζ.bound_nonneg hnn)]
    exact mul_le_mul_of_nonneg_right hx hnn
  have hStep6 : ∫ x in D.Ω, f' (ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) ≤
      -(∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x) := by
    have h5a' : f' 0 * ∫ x in D.Ω, (1 - ψh.val x) * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) ≤
        f' 0 * ∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x) :=
      mul_le_mul_of_nonneg_left h5a hf'0
    have h5b' : f' 1 * ∫ x in D.Ω, ψh.val x * matInnerR (C.M x) (ψh.grad x) (ζ.grad x) ≤
        (-f' 1) * ∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x) := by
      have := mul_le_mul_of_nonpos_left h5b hf'1
      linarith
    have hgt'_split : ∫ x in D.Ω, gt' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x =
        (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x) +
        (f' 0 - f' 1) * (∫ x in D.Ω, ζ.val x * matNormSqR (C.M x) (ψh.grad x)) := by
      rw [← integral_const_mul, ← integral_add hI_f''_ζ (hI_ζG.const_mul (f' 0 - f' 1))]
      refine integral_congr_ae (ae_of_all _ fun x => by dsimp only [gt']; ring)
    linarith [hDecomp, hStep4, h5a', h5b', hgt'_split]
  -- Step 8: substitute `ζ = M_∞² - |ψ|²` and `hStep7` into `hStep6` and `hStep2`.
  have hI_f''_ψ : Integrable (fun x => f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2)
      (volume.restrict D.Ω) := by
    refine (hI_f''.norm.const_mul (ψ.bound ^ 2)).mono
      (hI_f''.aestronglyMeasurable.mul (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)) ?_
    filter_upwards [ψ.ae_le] with x hx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg ‖ψ.val x‖), Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg (sq_nonneg ψ.bound) (norm_nonneg _)), Real.norm_eq_abs]
    have hψ2 : ‖ψ.val x‖ ^ 2 ≤ ψ.bound ^ 2 := by nlinarith [norm_nonneg (ψ.val x), ψ.bound_nonneg]
    nlinarith [abs_nonneg (f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x))]
  have hζ_split : -(∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x) =
      (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) -
      M_inf_sq * (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x)) := by
    have heq : ∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ζ.val x =
        M_inf_sq * (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x)) -
        (∫ x in D.Ω, f'' (ψh.val x) * matNormSqR (C.M x) (ψh.grad x) * ‖ψ.val x‖ ^ 2) := by
      rw [← integral_const_mul, ← integral_sub (hI_f''.const_mul M_inf_sq) hI_f''_ψ]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      change _ * (M_inf_sq - ns.val x) = _
      rw [hns_val x]; ring
    linarith
  rw [hStep7] at hζ_split
  linarith [hStep2, hStep6, hζ_split]

end SuperconductorCurrentLaw
