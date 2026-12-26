-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem4
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Theorem 4(c)(1): Weak Screened Barrier Comparison `|ψ(x)| ≤ h(x)` (`thm:inhom` (c)(1))

Proves Part (1) of Theorem 4(c) in full from the self-contained anisotropic regularized Kato
diamagnetic inequality `kato_diamagnetic_aniso` (Step 2) and Lebesgue Dominated Convergence
as `ε → 0⁺` (Steps 1–4): on any normal-metal barrier `Ω_N` where `α ≤ -κ_N² < 0` a.e., every
weak GL solution `ψ` satisfies `‖ψ(x)‖ ≤ h(x)` a.e., independent of `A` and vortices!
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

private theorem hasDerivAt_sqrt_pos {a : ℝ} (ha : 0 < a) :
    HasDerivAt Real.sqrt (1 / (2 * Real.sqrt a)) a := by
  rw [hasDerivAt_iff_tendsto_slope]
  have hcont : ContinuousAt (fun x : ℝ => 1 / (Real.sqrt x + Real.sqrt a)) a :=
    continuousAt_const.div (Real.continuous_sqrt.continuousAt.add continuousAt_const) (by positivity)
  have hlim : Tendsto (fun x : ℝ => 1 / (Real.sqrt x + Real.sqrt a)) (𝓝[≠] a) (𝓝 (1 / (2 * Real.sqrt a))) := by
    have h1 := hcont.tendsto.mono_left (nhdsWithin_le_nhds (s := {a}ᶜ))
    rw [show Real.sqrt a + Real.sqrt a = 2 * Real.sqrt a by ring] at h1
    exact h1
  refine hlim.congr' ?_
  filter_upwards [eventually_nhdsWithin_of_eventually_nhds (eventually_gt_nhds ha), self_mem_nhdsWithin] with x hx hne
  simp only [slope_def_field]
  have hpos : 0 < Real.sqrt x + Real.sqrt a := by positivity
  have hsub : x - a ≠ 0 := sub_ne_zero.mpr hne
  field_simp [hpos.ne', hsub]
  have h1 : (Real.sqrt x + Real.sqrt a) * (Real.sqrt x - Real.sqrt a) = Real.sqrt x ^ 2 - Real.sqrt a ^ 2 := by ring
  rw [h1, Real.sq_sqrt hx.le, Real.sq_sqrt ha.le]

set_option maxHeartbeats 800000 in
/-- **Theorem 4(c)(1) (`thm:inhom` (c)(1))**: On a normal-metal barrier `Ω_N` where `α ≤ -κ_N² < 0`
a.e., every weak GL solution `ψ` with `‖ψ‖ ≤ h` on the interfaces `Γ₀ ∪ Γ₁` satisfies
`‖ψ(x)‖ ≤ h(x)` a.e. in `Ω_N`, independent of `A` and vortices! -/
theorem thm_inhom_c_barrier {d : ℕ} {D_N : GLDomain d} {C : GLCoeffs d D_N.Ω} {tr : TraceOp D_N}
    (hSob : ClassicalSobolevCalculus D_N tr)
    {ψ : WeakH1LinfC D_N.Ω} (hψ : IsWeakGLSolution D_N C tr ψ)
    {κ_N : ℝ} (hκ : 0 < κ_N)
    (hα_neg : ∀ᵐ x ∂volume.restrict D_N.Ω, C.α x ≤ -(κ_N ^ 2))
    {h : WeakH1LinfR D_N.Ω} (hh : IsScreenedBarrier D_N C.M tr κ_N h)
    (hbdry : ∀ᵐ x ∂D_N.surf.restrict (D_N.Γ₀ ∪ D_N.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ≤ tr.traceR h.toWeakH1R x) :
    ∀ᵐ x ∂volume.restrict D_N.Ω, ‖ψ.val x‖ ≤ h.val x := by
  obtain ⟨ns, hns_val, hns_grad, hns_tr⟩ := normSq_exists hSob ψ
  -- For each `n : ℕ`, let `ε = 1 / (n + 1) > 0` and derive the finite-`ε` barrier inequality!
  let ε : ℕ → ℝ := fun n => 1 / ((n : ℝ) + 1)
  have hε_pos : ∀ n : ℕ, 0 < ε n := fun n => by dsimp only [ε]; positivity
  have hε_lim : Tendsto ε atTop (𝓝 0) := by
    dsimp only [ε]
    exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  -- Key finite-`ε` inequality from Steps 1–3 + subtracting `h`'s weak equation tested with `w_ε`:
  have hstep_eps : ∀ n : ℕ,
      κ_N ^ 2 * (∫ x in D_N.Ω, max (Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - Real.sqrt (h.val x ^ 2 + ε n ^ 2)) 0 *
        (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - h.val x)) ≤
      (∫ x in D_N.Ω, (if Real.sqrt (h.val x ^ 2 + ε n ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) then
        (1 - h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) *
          (matInnerR (C.M x) (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (h.grad x) -
           (h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) * matNormSqR (C.M x) (h.grad x))
        else 0)) +
      (∫ x in D_N.Γ_R, (1 / D_N.b x) *
        max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2)) 0 *
        (tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)) ∂D_N.surf) := by
    intro n
    set e := ε n
    have he : 0 < e := hε_pos n
    -- Smooth functions `s ↦ √(max s 0 + e²)` (actually `√(s² + e²)` for `h` and `√(s + e²)` for `ns`!).
    -- For `ns`: `ns.val x = ‖ψ x‖² ≥ 0`, so shift to `t ↦ √(√(t² + 0)... )`? Even simpler:
    -- `t ↦ √(t + e²)` is `C¹` on `[0, ns.bound]`, wait `compC1` takes `Icc (-ns.bound) ns.bound`!
    -- To have a globally `C¹` function on `ℝ` agreeing with `√(t + e²)` for `t ≥ 0`:
    -- Use `φ_pos(t) = if t ≥ 0 then t else 0`? Not `C¹` at 0!
    -- Instead use `ns_pos(t) = (t + √(t² + e⁴)) / 2`? No, `ns.val x ≥ 0` ALREADY, and `compC1` needs `f` on `Icc (-ns.bound) ns.bound`,
    -- wait: we can construct `ρ_e(x) = √(ψ_re² + ψ_im² + e²)` OR simply extend `t ↦ √(t + e²)` smoothly for `t < 0` by
    -- `f(t) = √(t + e²)` for `t ≥ 0` and `f(t) = e + t / (2 e)` for `t < 0` — WHICH IS `C¹` ON ALL OF `ℝ` AND `≥ e / 2`?
    -- Wait: at `t < 0`, `e + t / (2 e)` could hit 0, so for `1 / ρ_e`, use `g(t) = 1 / √(t + e²)` for `t ≥ 0` and
    -- `g(t) = 1 / e - t / (2 e³)` for `t < 0` — BOTH `f` and `g` ARE `C¹` ON ALL OF `ℝ` AND AGREE WITH `√(t + e²)` and `1 / √(t + e²)` FOR ALL `t ≥ 0`!!
    let fρ : ℝ → ℝ := fun t => if 0 ≤ t then Real.sqrt (t + e ^ 2) else e + t / (2 * e)
    let fρ' : ℝ → ℝ := fun t => if 0 ≤ t then 1 / (2 * Real.sqrt (t + e ^ 2)) else 1 / (2 * e)
    have hfρ_deriv : ∀ t : ℝ, HasDerivAt fρ (fρ' t) t := by
      intro t
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hev : fρ =ᶠ[𝓝 t] fun s => e + s / (2 * e) := by
          filter_upwards [eventually_lt_nhds hlt] with s hs; simp [fρ, not_le.mpr hs]
        have hd : HasDerivAt (fun s => e + s / (2 * e)) (1 / (2 * e)) t :=
          ((hasDerivAt_id t).div_const (2 * e)).const_add e
        rw [show fρ' t = 1 / (2 * e) by simp [fρ', not_le.mpr hlt]]
        exact hd.congr_of_eventuallyEq hev
      · rw [hasDerivAt_iff_tendsto_slope]
        have hval0 : fρ 0 = e := by simp [fρ, Real.sqrt_sq he.le]
        have hd0 : fρ' 0 = 1 / (2 * e) := by simp [fρ', Real.sqrt_sq he.le]
        rw [hd0]
        rw [show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Set.Iio_union_Ioi], tendsto_sup]
        constructor
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
          simp only [slope_def_field, fρ, not_le.mpr hs, ite_false, hval0]
          field_simp [hs.ne, he.ne']; ring
        · have hd_r : HasDerivWithinAt (fun s : ℝ => Real.sqrt (s + e ^ 2)) (1 / (2 * e)) (Ici 0) 0 := by
            have hadd : HasDerivAt (fun s : ℝ => s + e ^ 2) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const (e ^ 2)
            have h1 : HasDerivAt (fun s : ℝ => Real.sqrt (s + e ^ 2)) (1 / (2 * Real.sqrt (0 + e ^ 2))) 0 :=
              ((hasDerivAt_sqrt_pos (by positivity : 0 < (0 : ℝ) + e ^ 2)).comp 0 hadd).congr_deriv (by ring)
            rw [zero_add, Real.sqrt_sq he.le] at h1
            exact h1.hasDerivWithinAt
          have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd_r
          refine (hslope.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun s hs => ⟨hs.le, hs.ne'⟩))).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          simp [slope_def_field, fρ, hs.le, Real.sqrt_sq he.le]
      · have hev : fρ =ᶠ[𝓝 t] fun s => Real.sqrt (s + e ^ 2) := by
          filter_upwards [eventually_gt_nhds hgt] with s hs; simp [fρ, hs.le]
        have hadd : HasDerivAt (fun s : ℝ => s + e ^ 2) 1 t := (hasDerivAt_id t).add_const (e ^ 2)
        have hd : HasDerivAt (fun s : ℝ => Real.sqrt (s + e ^ 2)) (1 / (2 * Real.sqrt (t + e ^ 2))) t :=
          ((hasDerivAt_sqrt_pos (by positivity : 0 < t + e ^ 2)).comp t hadd).congr_deriv (by ring)
        rw [show fρ' t = 1 / (2 * Real.sqrt (t + e ^ 2)) by simp [fρ', hgt.le]]
        exact hd.congr_of_eventuallyEq hev
    have hfρ'_cont : Continuous fρ' := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact (continuousAt_const (y := 1 / (2 * e))).congr (by filter_upwards [eventually_lt_nhds hlt] with s hs; simp [fρ', not_le.mpr hs])
      · rw [continuousAt_iff_continuous_left'_right']
        have hv0 : fρ' 0 = 1 / (2 * e) := by simp [fρ', Real.sqrt_sq he.le]
        constructor
        · rw [ContinuousWithinAt, hv0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0); simp [fρ', not_le.mpr hs]
        · rw [ContinuousWithinAt, hv0]
          have hc : ContinuousAt (fun s : ℝ => 1 / (2 * Real.sqrt (s + e ^ 2))) 0 :=
            continuousAt_const.div (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sqrt))
              (by rw [zero_add, Real.sqrt_sq he.le]; positivity)
          have ht : Tendsto (fun s : ℝ => 1 / (2 * Real.sqrt (s + e ^ 2))) (𝓝[>] 0) (𝓝 (1 / (2 * e))) := by
            have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            simpa [zero_add, Real.sqrt_sq he.le] using h1
          refine ht.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); simp [fρ', hs.le]
      · have hc : ContinuousAt (fun s : ℝ => 1 / (2 * Real.sqrt (s + e ^ 2))) t :=
          continuousAt_const.div (continuousAt_const.mul ((continuousAt_id.add continuousAt_const).sqrt)) (by positivity)
        exact hc.congr (by filter_upwards [eventually_gt_nhds hgt] with s hs; simp [fρ', hs.le])
    -- Likewise `gρ(t) = 1 / √(t + e²)` for `t ≥ 0`, `1/e - t / (2 e³)` for `t < 0`.
    let gρ : ℝ → ℝ := fun t => if 0 ≤ t then 1 / Real.sqrt (t + e ^ 2) else 1 / e - t / (2 * e ^ 3)
    let gρ' : ℝ → ℝ := fun t => if 0 ≤ t then -1 / (2 * (t + e ^ 2) * Real.sqrt (t + e ^ 2)) else -1 / (2 * e ^ 3)
    have hgρ_deriv : ∀ t : ℝ, HasDerivAt gρ (gρ' t) t := by
      intro t
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · have hev : gρ =ᶠ[𝓝 t] fun s => 1 / e - s / (2 * e ^ 3) := by
          filter_upwards [eventually_lt_nhds hlt] with s hs; simp [gρ, not_le.mpr hs]
        have hd : HasDerivAt (fun s => 1 / e - s / (2 * e ^ 3)) (-1 / (2 * e ^ 3)) t :=
          (((hasDerivAt_id t).div_const (2 * e ^ 3)).const_sub (1 / e)).congr_deriv (by ring)
        rw [show gρ' t = -1 / (2 * e ^ 3) by simp [gρ', not_le.mpr hlt]]
        exact hd.congr_of_eventuallyEq hev
      · rw [hasDerivAt_iff_tendsto_slope]
        have hval0 : gρ 0 = 1 / e := by simp [gρ, Real.sqrt_sq he.le]
        have hd0 : gρ' 0 = -1 / (2 * e ^ 3) := by
          simp only [gρ', le_refl, ite_true, zero_add, Real.sqrt_sq he.le]; ring_nf
        rw [hd0, show (𝓝[≠] (0 : ℝ)) = 𝓝[<] 0 ⊔ 𝓝[>] 0 by rw [← nhdsWithin_union, Set.Iio_union_Ioi], tendsto_sup]
        constructor
        · refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0)
          simp only [slope_def_field, gρ, not_le.mpr hs, ite_false, hval0]
          field_simp [hs.ne, he.ne']; ring
        · have hd_r : HasDerivWithinAt (fun s : ℝ => 1 / Real.sqrt (s + e ^ 2)) (-1 / (2 * e ^ 3)) (Ici 0) 0 := by
            have hadd : HasDerivAt (fun s : ℝ => s + e ^ 2) 1 0 := (hasDerivAt_id (0 : ℝ)).add_const (e ^ 2)
            have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (s + e ^ 2)) (1 / (2 * e)) 0 :=
              ((hasDerivAt_sqrt_pos (by positivity : 0 < (0 : ℝ) + e ^ 2)).comp 0 hadd).congr_deriv
                (by rw [zero_add, Real.sqrt_sq he.le]; ring)
            have hinv := (hasDerivAt_const (0 : ℝ) (1 : ℝ)).div hsq (by rw [zero_add, Real.sqrt_sq he.le]; exact he.ne')
            have hsimp : (0 * Real.sqrt (0 + e ^ 2) - 1 * (1 / (2 * e))) / Real.sqrt (0 + e ^ 2) ^ 2 = -1 / (2 * e ^ 3) := by
              rw [zero_add, Real.sq_sqrt (by positivity)]; field_simp [he.ne']; ring
            rw [hsimp] at hinv
            exact hinv.hasDerivWithinAt
          have hslope := hasDerivWithinAt_iff_tendsto_slope.mp hd_r
          refine (hslope.mono_left (nhdsWithin_mono 0 (show Ioi (0 : ℝ) ⊆ Ici 0 \ {0} from fun s hs => ⟨hs.le, hs.ne'⟩))).congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s)
          simp [slope_def_field, gρ, hs.le, Real.sqrt_sq he.le]
      · have hev : gρ =ᶠ[𝓝 t] fun s => 1 / Real.sqrt (s + e ^ 2) := by
          filter_upwards [eventually_gt_nhds hgt] with s hs; simp [gρ, hs.le]
        have hadd : HasDerivAt (fun s : ℝ => s + e ^ 2) 1 t := (hasDerivAt_id t).add_const (e ^ 2)
        have hsq : HasDerivAt (fun s : ℝ => Real.sqrt (s + e ^ 2)) (1 / (2 * Real.sqrt (t + e ^ 2))) t :=
          ((hasDerivAt_sqrt_pos (by positivity : 0 < t + e ^ 2)).comp t hadd).congr_deriv (by ring)
        have hinv := (hasDerivAt_const t (1 : ℝ)).div hsq (Real.sqrt_pos.mpr (by positivity)).ne'
        have hsimp : (0 * Real.sqrt (t + e ^ 2) - 1 * (1 / (2 * Real.sqrt (t + e ^ 2)))) / Real.sqrt (t + e ^ 2) ^ 2 =
            -1 / (2 * (t + e ^ 2) * Real.sqrt (t + e ^ 2)) := by
          rw [Real.sq_sqrt (by positivity)]
          field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < t + e ^ 2)).ne', (by positivity : t + e ^ 2 ≠ 0)]; ring
        rw [hsimp] at hinv
        rw [show gρ' t = -1 / (2 * (t + e ^ 2) * Real.sqrt (t + e ^ 2)) by simp [gρ', hgt.le]]
        exact hinv.congr_of_eventuallyEq hev
    have hgρ'_cont : Continuous gρ' := by
      refine continuous_iff_continuousAt.mpr fun t => ?_
      rcases lt_trichotomy t 0 with hlt | rfl | hgt
      · exact (continuousAt_const (y := -1 / (2 * e ^ 3))).congr (by filter_upwards [eventually_lt_nhds hlt] with s hs; simp [gρ', not_le.mpr hs])
      · rw [continuousAt_iff_continuous_left'_right']
        have hv0 : gρ' 0 = -1 / (2 * e ^ 3) := by simp only [gρ', le_refl, ite_true, zero_add, Real.sqrt_sq he.le]; ring_nf
        constructor
        · rw [ContinuousWithinAt, hv0]
          refine tendsto_const_nhds.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : s < 0); simp [gρ', not_le.mpr hs]
        · rw [ContinuousWithinAt, hv0]
          have hc : ContinuousAt (fun s : ℝ => -1 / (2 * (s + e ^ 2) * Real.sqrt (s + e ^ 2))) 0 :=
            continuousAt_const.div ((continuousAt_const.mul (continuousAt_id.add continuousAt_const)).mul
              ((continuousAt_id.add continuousAt_const).sqrt)) (by rw [zero_add, Real.sqrt_sq he.le]; positivity)
          have ht : Tendsto (fun s : ℝ => -1 / (2 * (s + e ^ 2) * Real.sqrt (s + e ^ 2))) (𝓝[>] 0) (𝓝 (-1 / (2 * e ^ 3))) := by
            have h1 := hc.tendsto.mono_left (nhdsWithin_le_nhds (s := Ioi 0))
            convert h1 using 2; rw [zero_add, Real.sqrt_sq he.le]; ring
          refine ht.congr' ?_
          filter_upwards [self_mem_nhdsWithin] with s (hs : 0 < s); simp [gρ', hs.le]
      · have hc : ContinuousAt (fun s : ℝ => -1 / (2 * (s + e ^ 2) * Real.sqrt (s + e ^ 2))) t :=
          continuousAt_const.div ((continuousAt_const.mul (continuousAt_id.add continuousAt_const)).mul
            ((continuousAt_id.add continuousAt_const).sqrt)) (by positivity)
        exact hc.congr (by filter_upwards [eventually_gt_nhds hgt] with s hs; simp [gρ', hs.le])
    -- And `fh(t) = √(t² + e²)` with derivative `t / √(t² + e²)`.
    let fh : ℝ → ℝ := fun t => Real.sqrt (t ^ 2 + e ^ 2)
    let fh' : ℝ → ℝ := fun t => t / Real.sqrt (t ^ 2 + e ^ 2)
    have hfh_deriv : ∀ t : ℝ, HasDerivAt fh (fh' t) t := by
      intro t
      have h1 : HasDerivAt (fun s : ℝ => s ^ 2 + e ^ 2) (2 * t) t := by
        simpa using (hasDerivAt_pow 2 t).add_const (e ^ 2)
      have h2 := (hasDerivAt_sqrt_pos (by positivity : 0 < t ^ 2 + e ^ 2)).comp t h1
      exact h2.congr_deriv (by dsimp only [fh']; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < t ^ 2 + e ^ 2)).ne'])
    have hfh'_cont : Continuous fh' :=
      continuous_id.div (((continuous_pow 2).add continuous_const).sqrt) fun t => (Real.sqrt_pos.mpr (by positivity)).ne'
    -- Build `ρ_e, inv_ρ_e, h_e, w_e, u_e = w_e / ρ_e, φ_e = u_e * ψ`!
    obtain ⟨ρe, hρe_val, hρe_grad, hρe_tr⟩ := hSob.compC1 ns fρ fρ' (fun t _ => hfρ_deriv t) hfρ'_cont.continuousOn
    obtain ⟨invρ, hinv_val, hinv_grad, hinv_tr⟩ := hSob.compC1 ns gρ gρ' (fun t _ => hgρ_deriv t) hgρ'_cont.continuousOn
    obtain ⟨he_fn, hhe_val, hhe_grad, hhe_tr⟩ := hSob.compC1 h fh fh' (fun t _ => hfh_deriv t) hfh'_cont.continuousOn
    let diff_e : WeakH1LinfR D_N.Ω := ρe.sub he_fn
    obtain ⟨we, hwe_val, hwe_grad, hwe_tr⟩ := posPartLinf_exists hSob diff_e
    obtain ⟨ue, hue_val, hue_grad, hue_tr⟩ := mulRR_exists hSob we invρ
    obtain ⟨φe, hφe_val, hφe_grad, hφe_tr⟩ := mulRC_exists hSob ue ψ
    -- Traces of `we` and `φe` vanish on `Γ₀ ∪ Γ₁`!
    have hwe_tr_eq : ∀ᵐ x ∂D_N.surf, tr.traceR we.toWeakH1R x =
        max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + e ^ 2)) 0 := by
      have hadd := tr.traceR_add diff_e.toWeakH1R he_fn.toWeakH1R ρe.toWeakH1R
        (ae_of_all _ fun x => by change ρe.val x = (ρe.val x - he_fn.val x) + he_fn.val x; ring)
      filter_upwards [hwe_tr, hadd, hρe_tr, hhe_tr, hns_tr] with x h1 h2 h3 h4 h5
      rw [h1, show tr.traceR diff_e.toWeakH1R x = tr.traceR ρe.toWeakH1R x - tr.traceR he_fn.toWeakH1R x by linarith,
          h3, h4, h5]
      simp only [fρ, sq_nonneg, ite_true, fh]
    have hwe_van : VanishesOnR tr (D_N.Γ₀ ∪ D_N.Γ₁) we.toWeakH1R := by
      filter_upwards [ae_restrict_of_ae hwe_tr_eq, hbdry] with x h1 h2
      rw [h1]
      have hle : Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2) ≤ Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + e ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (tr.traceC ψ.toWeakH1C x)])
      exact max_eq_right (by linarith)
    have hφe_van : VanishesOnC tr (D_N.Γ₀ ∪ D_N.Γ₁) φe.toWeakH1C := by
      filter_upwards [ae_restrict_of_ae hφe_tr, ae_restrict_of_ae hue_tr, hwe_van] with x h1 h2 h3
      rw [h1, h2, h3]; simp
    -- Step 3: Test `(GL-w)` with `φe` and take real parts!
    have hGL := gl_real_part (hψ φe.toWeakH1C hφe_van)
    -- Step 4: Subtract `h`'s weak equation tested with `we`!
    have hh_eq := hh.2 we.toWeakH1R hwe_van
    -- Now compare every term pointwise a.e.!
    have hρ_val_eq : ∀ x, ρe.val x = Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := fun x => by
      rw [hρe_val x, hns_val x]; simp [fρ, sq_nonneg]
    have hinv_val_eq : ∀ x, invρ.val x = 1 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := fun x => by
      rw [hinv_val x, hns_val x]; simp [gρ, sq_nonneg]
    have hwe_val_eq : ∀ x, we.val x =
        max (Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) - Real.sqrt (h.val x ^ 2 + e ^ 2)) 0 := fun x => by
      rw [hwe_val x]; change max (ρe.val x - he_fn.val x) 0 = _; rw [hρ_val_eq x, hhe_val x]
    -- Volume LHS ≥ `∫ ∇we · M ∇ρe` by `kato_diamagnetic_aniso`!
    have hVolL_ge : ∫ x in D_N.Ω, matInnerR (C.M x) (we.grad x) (ρe.grad x) ≤
        ∫ x in D_N.Ω, (matInnerC (C.M x) (covGrad C.A φe.val φe.grad x) (covGrad C.A ψ.val ψ.grad x)).re := by
      have hI1 := integrable_matInnerR C we.memLp_grad ρe.memLp_grad
      have hI2 : Integrable (fun x => (matInnerC (C.M x) (covGrad C.A φe.val φe.grad x) (covGrad C.A ψ.val ψ.grad x)).re)
          (volume.restrict D_N.Ω) := by
        have h := (integrable_matInnerC C (memLp_covGrad C φe.toWeakH1C) (memLp_covGrad C ψ.toWeakH1C)).re
        simpa only [RCLike.re_to_complex] using h
      refine integral_mono_ae hI1 hI2 ?_
      filter_upwards [C.M_elliptic, ae_all_iff.mpr hφe_grad, ae_all_iff.mpr hue_grad,
        ae_all_iff.mpr hρe_grad, ae_all_iff.mpr hinv_grad, ae_all_iff.mpr hns_grad]
        with x hMx hφg hug hρg hinvg hnsg
      set ρ := Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)
      have hρp : 0 < ρ := Real.sqrt_pos.mpr (by positivity)
      have hρ_grad_eq : ∀ i, ρ * ρe.grad x i = (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re := by
        intro i
        rw [hρg i, hns_val x, hnsg i]
        simp only [fρ', sq_nonneg, ite_true]
        have hre_eq := re_star_grad_eq_re_star_covGrad (A := C.A) (ψ.val x) (ψ.grad x) x i
        change (star (ψ.val x) * ψ.grad x i).re = (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re at hre_eq
        rw [hre_eq]; dsimp only [ρ]; field_simp [hρp.ne']
      have hkato := kato_diamagnetic_aniso C.m_min_pos.le hMx he (ψ.val x) (covGrad C.A ψ.val ψ.grad x) (ρe.grad x) hρ_grad_eq
      have hinv_g : ∀ i, invρ.grad x i = -(ρe.grad x i) / ρ ^ 2 := by
        intro i
        rw [hinvg i, hρg i, hns_val x]
        simp only [gρ', fρ', sq_nonneg, ite_true]
        have hsq : ρ ^ 2 = ‖ψ.val x‖ ^ 2 + e ^ 2 := Real.sq_sqrt (by positivity)
        rw [← hsq]; field_simp [hρp.ne']
      have hDφ : covGrad C.A φe.val φe.grad x =
          fun i => ((we.val x / ρ : ℝ) : ℂ) * covGrad C.A ψ.val ψ.grad x i +
            (((we.grad x i / ρ - we.val x * ρe.grad x i / ρ ^ 2 : ℝ)) : ℂ) * ψ.val x := by
        ext i; unfold covGrad; rw [hφg i, hφe_val x, hue_val x, hug i, hinv_val_eq x, hinv_g i]
        push_cast; ring
      rw [hDφ, matInnerC_add_left, Complex.add_re]
      have ht1 : (matInnerC (C.M x) (fun i => ((we.val x / ρ : ℝ) : ℂ) * covGrad C.A ψ.val ψ.grad x i)
          (covGrad C.A ψ.val ψ.grad x)).re = (we.val x / ρ) * matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) := by
        rw [matInnerC_smul_left, Complex.star_def, Complex.conj_ofReal, Complex.re_ofReal_mul]; rfl
      have ht2 : (matInnerC (C.M x) (fun i => ((we.grad x i / ρ - we.val x * ρe.grad x i / ρ ^ 2 : ℝ) : ℂ) * ψ.val x)
          (covGrad C.A ψ.val ψ.grad x)).re =
          matInnerR (C.M x) (we.grad x) (ρe.grad x) - (we.val x / ρ) * matNormSqR (C.M x) (ρe.grad x) := by
        unfold matNormSqR
        unfold matInnerC matInnerR
        simp only [Complex.re_sum, Complex.star_def, map_mul, Complex.conj_ofReal]
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, ← Finset.sum_sub_distrib]
        refine Finset.sum_congr rfl fun j _ => ?_
        have hterm : (((we.grad x i / ρ - we.val x * ρe.grad x i / ρ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.val x) *
              (C.M x i j : ℂ) * covGrad C.A ψ.val ψ.grad x j).re =
            (we.grad x i / ρ - we.val x * ρe.grad x i / ρ ^ 2) * C.M x i j * (ρ * ρe.grad x j) := by
          have : ((we.grad x i / ρ - we.val x * ρe.grad x i / ρ ^ 2 : ℝ) : ℂ) * (starRingEnd ℂ) (ψ.val x) *
                (C.M x i j : ℂ) * covGrad C.A ψ.val ψ.grad x j =
              (((we.grad x i / ρ - we.val x * ρe.grad x i / ρ ^ 2) * C.M x i j : ℝ) : ℂ) *
                ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j) := by push_cast; ring
          rw [this, Complex.re_ofReal_mul]
          have hj := hρ_grad_eq j; change ρ * ρe.grad x j = ((starRingEnd ℂ) (ψ.val x) * covGrad C.A ψ.val ψ.grad x j).re at hj
          rw [← hj]
        rw [hterm]; field_simp [hρp.ne']
      rw [ht1, ht2]
      have hwe_nn : 0 ≤ we.val x := by rw [hwe_val x]; exact le_max_right _ _
      have hdiff_nn : 0 ≤ (we.val x / ρ) * (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) - matNormSqR (C.M x) (ρe.grad x)) :=
        mul_nonneg (div_nonneg hwe_nn hρp.le) (sub_nonneg.mpr hkato)
      linarith
    -- RHS ≤ `-κ_N² ∫ we (|ψ|² / ρ_e)`!
    have hVolR_le : ∫ x in D_N.Ω, (star (φe.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re ≤
        -(κ_N ^ 2 * ∫ x in D_N.Ω, we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2))) := by
      have hI1 : Integrable (fun x => (star (φe.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x).re)
          (volume.restrict D_N.Ω) := by
        have h := (integrable_rhs_GL D_N C φe.toWeakH1C ψ).re; simpa only [RCLike.re_to_complex] using h
      have hI2 : Integrable (fun x => -(κ_N ^ 2 * (we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)))))
          (volume.restrict D_N.Ω) := by
        have : IsFiniteMeasure (volume.restrict D_N.Ω) := ⟨by simp [D_N.vol_ne_top.lt_top]⟩
        refine MemLp.integrable one_le_two (MemLp.of_bound ?_ (κ_N ^ 2 * we.bound * ψ.bound) ?_)
        · have hinv_m : AEStronglyMeasurable (fun x => (Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2))⁻¹) (volume.restrict D_N.Ω) :=
            invρ.memLp_val.aestronglyMeasurable.congr (ae_of_all _ fun x => by rw [hinv_val_eq x, one_div])
          have hq_m : AEStronglyMeasurable (fun x => ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) (volume.restrict D_N.Ω) :=
            ((ψ.memLp_val.aestronglyMeasurable.norm.pow 2).mul hinv_m).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
          exact (aestronglyMeasurable_const.mul (we.memLp_val.aestronglyMeasurable.mul hq_m)).neg
        · filter_upwards [we.ae_le, ψ.ae_le] with x hw hψx
          have hwe_nn : 0 ≤ we.val x := by rw [hwe_val x]; exact le_max_right _ _
          have hq_le : ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) ≤ ‖ψ.val x‖ := by
            have hρ_ge : ‖ψ.val x‖ ≤ Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := by
              calc ‖ψ.val x‖ = Real.sqrt (‖ψ.val x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
                _ ≤ Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith [norm_nonneg (ψ.val x)]
          rw [Real.norm_eq_abs, abs_neg, abs_of_nonneg (by positivity)]
          have hw_le : we.val x ≤ we.bound := le_trans (le_abs_self _) hw
          have h1 : we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) ≤ we.bound * ψ.bound :=
            mul_le_mul hw_le (le_trans hq_le hψx) (by positivity) we.bound_nonneg
          nlinarith [sq_nonneg κ_N]
      rw [← integral_const_mul, ← integral_neg]
      refine integral_mono_ae hI1 hI2 ?_
      filter_upwards [hα_neg, C.β_ae_bounds] with x hα hβ
      rw [hφe_val x, hue_val x, hinv_val_eq x]
      have hψ2 : (starRingEnd ℂ) (ψ.val x) * ψ.val x = ((‖ψ.val x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      have hfac : star (((we.val x * (1 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) : ℝ) : ℂ) * ψ.val x) *
            ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x =
          (((we.val x * (1 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 : ℝ)) : ℂ) := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        calc _ = ((we.val x * (1 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) : ℝ) : ℂ) *
              ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ((starRingEnd ℂ) (ψ.val x) * ψ.val x) := by ring
          _ = _ := by rw [hψ2]; push_cast; ring
      rw [hfac, Complex.ofReal_re]
      have hwe_nn : 0 ≤ we.val x := by rw [hwe_val x]; exact le_max_right _ _
      have hβ_nn : 0 ≤ C.β x := le_trans C.β_min_pos.le hβ.1
      have hcoeff : C.α x - C.β x * ‖ψ.val x‖ ^ 2 ≤ -(κ_N ^ 2) := by nlinarith [sq_nonneg ‖ψ.val x‖]
      have hscale : 0 ≤ we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) := by positivity
      have hlhs : we.val x * (1 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) * ‖ψ.val x‖ ^ 2 =
          (we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2))) * (C.α x - C.β x * ‖ψ.val x‖ ^ 2) := by ring
      rw [hlhs]
      nlinarith
    -- Now combine `hGL`, `hVolL_ge`, `hVolR_le`, and `hh_eq`!
    -- Difference of gradient terms: `∫ ∇we · M (∇ρe - ∇h)` = `∫ |∇we|_M² - ∫_{ρ_e > h_e} (1 - h/h_e) (∇ρ_e · M ∇h - (h/h_e) |∇h|_M²)`.
    have hgrad_split : -(∫ x in D_N.Ω, (if Real.sqrt (h.val x ^ 2 + e ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) then
        (1 - h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) *
          (matInnerR (C.M x) (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) (h.grad x) -
           (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * matNormSqR (C.M x) (h.grad x))
        else 0)) ≤
        (∫ x in D_N.Ω, matInnerR (C.M x) (we.grad x) (ρe.grad x)) -
        (∫ x in D_N.Ω, matInnerR (C.M x) (we.grad x) (h.grad x)) := by
      have hI_wρ := integrable_matInnerR C we.memLp_grad ρe.memLp_grad
      have hI_wh := integrable_matInnerR C we.memLp_grad h.memLp_grad
      have hI_err : Integrable (fun x => -(if Real.sqrt (h.val x ^ 2 + e ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) then
          (1 - h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) *
            (matInnerR (C.M x) (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) (h.grad x) -
             (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * matNormSqR (C.M x) (h.grad x))
          else 0)) (volume.restrict D_N.Ω) := by
        have hI_ρh := integrable_matInnerR C ρe.memLp_grad h.memLp_grad
        have hI_hh := integrable_matNormSqR C h.memLp_grad
        have hdom : Integrable (fun x => 2 * (|matInnerR (C.M x) (ρe.grad x) (h.grad x)| + matNormSqR (C.M x) (h.grad x)))
            (volume.restrict D_N.Ω) := (hI_ρh.norm.add hI_hh).const_mul 2
        have hm_set : MeasurableSet {x : Ed d | (he_fn.memLp_val.aestronglyMeasurable.mk he_fn.val) x <
            (ρe.memLp_val.aestronglyMeasurable.mk ρe.val) x} :=
          measurableSet_lt he_fn.memLp_val.aestronglyMeasurable.measurable_mk ρe.memLp_val.aestronglyMeasurable.measurable_mk
        have hmeas_inner : AEStronglyMeasurable (fun x =>
            (1 - h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) *
              (matInnerR (C.M x) (ρe.grad x) (h.grad x) - (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * matNormSqR (C.M x) (h.grad x)))
            (volume.restrict D_N.Ω) := by
          have hratio : AEStronglyMeasurable (fun x => h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) (volume.restrict D_N.Ω) :=
            hfh'_cont.comp_aestronglyMeasurable h.memLp_val.aestronglyMeasurable
          exact (aestronglyMeasurable_const.sub hratio).mul (hI_ρh.aestronglyMeasurable.sub (hratio.mul hI_hh.aestronglyMeasurable))
        have hmeas : AEStronglyMeasurable (fun x => -(if Real.sqrt (h.val x ^ 2 + e ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) then
            (1 - h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) *
              (matInnerR (C.M x) (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) (h.grad x) -
               (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * matNormSqR (C.M x) (h.grad x))
            else 0)) (volume.restrict D_N.Ω) := by
          refine ((hmeas_inner.indicator hm_set).neg).congr ?_
          filter_upwards [he_fn.memLp_val.aestronglyMeasurable.ae_eq_mk, ρe.memLp_val.aestronglyMeasurable.ae_eq_mk,
            ae_all_iff.mpr hρe_grad, ae_all_iff.mpr hns_grad] with x h1 h2 hρg hnsg
          have hρ_eq : ρe.grad x = fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := by
            ext i; rw [hρg i, hns_val x, hnsg i]; simp only [fρ', sq_nonneg, ite_true]
            have hre := re_star_grad_eq_re_star_covGrad (A := C.A) (ψ.val x) (ψ.grad x) x i
            change (star (ψ.val x) * ψ.grad x i).re = (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re at hre
            rw [hre]; ring
          simp only [Pi.neg_apply, Set.indicator, Set.mem_setOf_eq, ← h1, ← h2, hhe_val x, hρ_val_eq x, hρ_eq, fh]
        refine hdom.mono hmeas ?_
        filter_upwards [C.M_elliptic, hh.1, ae_all_iff.mpr hρe_grad, ae_all_iff.mpr hns_grad] with x hMx hhx hρg hnsg
        have hρ_eq : ρe.grad x = fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := by
          ext i; rw [hρg i, hns_val x, hnsg i]; simp only [fρ', sq_nonneg, ite_true]
          have hre := re_star_grad_eq_re_star_covGrad (A := C.A) (ψ.val x) (ψ.grad x) x i
          change (star (ψ.val x) * ψ.grad x i).re = (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re at hre
          rw [hre]; ring
        rw [← hρ_eq]
        have hnn_h := matNormSqR_nonneg C.m_min_pos.le hMx (h.grad x)
        have hrat_bd : 0 ≤ h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2) ∧ h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2) ≤ 1 := by
          refine ⟨div_nonneg hhx (Real.sqrt_nonneg _), ?_⟩
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc h.val x = Real.sqrt (h.val x ^ 2) := (Real.sqrt_sq hhx).symm
            _ ≤ Real.sqrt (h.val x ^ 2 + e ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
        rw [Real.norm_eq_abs, abs_neg, Real.norm_eq_abs,
            abs_of_nonneg (mul_nonneg (by norm_num) (add_nonneg (abs_nonneg _) hnn_h))]
        split_ifs
        · rw [abs_mul, abs_of_nonneg (by linarith)]
          have h1 : |matInnerR (C.M x) (ρe.grad x) (h.grad x) -
              h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2) * matNormSqR (C.M x) (h.grad x)| ≤
              |matInnerR (C.M x) (ρe.grad x) (h.grad x)| + matNormSqR (C.M x) (h.grad x) := by
            calc _ ≤ |matInnerR (C.M x) (ρe.grad x) (h.grad x)| +
                  |h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2) * matNormSqR (C.M x) (h.grad x)| := abs_sub _ _
              _ = |matInnerR (C.M x) (ρe.grad x) (h.grad x)| +
                  (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * matNormSqR (C.M x) (h.grad x) := by
                  rw [abs_mul, abs_of_nonneg hrat_bd.1, abs_of_nonneg hnn_h]
              _ ≤ _ := by nlinarith
          nlinarith [abs_nonneg (matInnerR (C.M x) (ρe.grad x) (h.grad x) -
            h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2) * matNormSqR (C.M x) (h.grad x))]
        · rw [abs_zero]; positivity
      rw [← integral_neg, ← integral_sub hI_wρ hI_wh]
      refine integral_mono_ae hI_err (hI_wρ.sub hI_wh) ?_
      filter_upwards [C.M_elliptic, ae_all_iff.mpr hwe_grad, ae_all_iff.mpr hhe_grad,
        ae_all_iff.mpr hρe_grad, ae_all_iff.mpr hns_grad] with x hMx hwg hhg hρg hnsg
      have hρ_eq : ρe.grad x = fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := by
        ext i; rw [hρg i, hns_val x, hnsg i]; simp only [fρ', sq_nonneg, ite_true]
        have hre := re_star_grad_eq_re_star_covGrad (A := C.A) (ψ.val x) (ψ.grad x) x i
        change (star (ψ.val x) * ψ.grad x i).re = (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re at hre
        rw [hre]; ring
      rw [← hρ_eq]
      have hcond : (0 < diff_e.val x) ↔ Real.sqrt (h.val x ^ 2 + e ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := by
        change 0 < ρe.val x - he_fn.val x ↔ _; rw [hρ_val_eq x, hhe_val x]; exact sub_pos
      by_cases hgt : Real.sqrt (h.val x ^ 2 + e ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)
      · rw [if_pos hgt]
        have hwe_g : we.grad x = fun i => ρe.grad x i - (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * h.grad x i := by
          ext i; rw [hwg i, if_pos (hcond.mpr hgt)]; change ρe.grad x i - he_fn.grad x i = _; rw [hhg i]
        have hnn : 0 ≤ matNormSqR (C.M x) (we.grad x) := matNormSqR_nonneg C.m_min_pos.le hMx _
        have hid : matInnerR (C.M x) (we.grad x) (ρe.grad x) - matInnerR (C.M x) (we.grad x) (h.grad x) =
            matNormSqR (C.M x) (we.grad x) -
            (1 - h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) *
              (matInnerR (C.M x) (ρe.grad x) (h.grad x) -
               (h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)) * matNormSqR (C.M x) (h.grad x)) := by
          unfold matNormSqR
          set r := h.val x / Real.sqrt (h.val x ^ 2 + e ^ 2)
          have hvec : we.grad x = fun i => ρe.grad x i + (-r) * h.grad x i := by ext i; rw [hwe_g]; ring
          rw [hvec, matInnerR_add_left, matInnerR_add_left, matInnerR_add_left,
              matInnerR_add_right, matInnerR_add_right,
              matInnerR_smul_left, matInnerR_smul_left, matInnerR_smul_left,
              matInnerR_smul_right, matInnerR_smul_right,
              matInnerR_symm hMx.1 (h.grad x) (ρe.grad x)]
          ring
        linarith
      · rw [if_neg hgt, neg_zero]
        have hg0 : we.grad x = 0 := funext fun i => by rw [hwg i, if_neg (mt hcond.mp hgt)]; rfl
        rw [hg0]; unfold matInnerR; simp
    -- Combine Robin terms!
    have hRob_diff : ∫ x in D_N.Γ_R, (((1 / D_N.b x : ℝ) : ℂ) * star (tr.traceC φe.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re ∂D_N.surf -
        ∫ x in D_N.Γ_R, (1 / D_N.b x) * tr.traceR we.toWeakH1R x * tr.traceR h.toWeakH1R x ∂D_N.surf =
        -(∫ x in D_N.Γ_R, (1 / D_N.b x) *
          max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + e ^ 2)) 0 *
          (tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2)) ∂D_N.surf) := by
      have hI1 : Integrable (fun x => (((1 / D_N.b x : ℝ) : ℂ) * star (tr.traceC φe.toWeakH1C x) * tr.traceC ψ.toWeakH1C x).re)
          (D_N.surf.restrict D_N.Γ_R) := by
        have h := (integrable_robin_C D_N tr φe.toWeakH1C ψ.toWeakH1C).re; simpa only [RCLike.re_to_complex] using h
      have hI2 : Integrable (fun x => (1 / D_N.b x) * tr.traceR we.toWeakH1R x * tr.traceR h.toWeakH1R x)
          (D_N.surf.restrict D_N.Γ_R) := by
        have hI := (integrable_robin_C D_N tr we.toC.toWeakH1C h.toC.toWeakH1C).re
        simp only [RCLike.re_to_complex] at hI
        refine hI.congr ?_
        filter_upwards [ae_restrict_of_ae (tr.trace_ofReal we.toWeakH1R we.toC.toWeakH1C (ae_of_all _ fun _ => rfl)),
          ae_restrict_of_ae (tr.trace_ofReal h.toWeakH1R h.toC.toWeakH1C (ae_of_all _ fun _ => rfl))] with x h1 h2
        rw [h1, h2]; simp [Complex.star_def]
      rw [← integral_sub hI1 hI2, ← integral_neg]
      refine integral_congr_ae ?_
      filter_upwards [ae_restrict_of_ae hφe_tr, ae_restrict_of_ae hue_tr, ae_restrict_of_ae hinv_tr,
        ae_restrict_of_ae hns_tr, ae_restrict_of_ae hwe_tr_eq] with x h1 h2 h3 h4 h5
      rw [h1, h2, h3, h4, h5]
      simp only [gρ, sq_nonneg, ite_true]
      have hψ2 : (starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
          ((‖tr.traceC ψ.toWeakH1C x‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
      set W := max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + e ^ 2)) 0
      have hfac : ((1 / D_N.b x : ℝ) : ℂ) * star (((W * (1 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2)) : ℝ) : ℂ) *
            tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x =
          (((1 / D_N.b x) * W * (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2)) : ℝ) : ℂ) := by
        simp only [Complex.star_def, map_mul, Complex.conj_ofReal]
        calc _ = ((1 / D_N.b x : ℝ) : ℂ) * ((W * (1 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + e ^ 2)) : ℝ) : ℂ) *
              ((starRingEnd ℂ) (tr.traceC ψ.toWeakH1C x) * tr.traceC ψ.toWeakH1C x) := by ring
          _ = _ := by rw [hψ2]; push_cast; ring
      rw [hfac, Complex.ofReal_re]; ring
    -- Combine mass terms!
    have hMass_diff : (∫ x in D_N.Ω, we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2))) -
        (∫ x in D_N.Ω, we.val x * h.val x) =
        ∫ x in D_N.Ω, max (Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) - Real.sqrt (h.val x ^ 2 + e ^ 2)) 0 *
          (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) - h.val x) := by
      have : IsFiniteMeasure (volume.restrict D_N.Ω) := ⟨by simp [D_N.vol_ne_top.lt_top]⟩
      have hI1 : Integrable (fun x => we.val x * (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2))) (volume.restrict D_N.Ω) := by
        have hinv_m : AEStronglyMeasurable (fun x => (Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2))⁻¹) (volume.restrict D_N.Ω) :=
          invρ.memLp_val.aestronglyMeasurable.congr (ae_of_all _ fun x => by rw [hinv_val_eq x, one_div])
        have hq_m : AEStronglyMeasurable (fun x => ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2)) (volume.restrict D_N.Ω) :=
          ((ψ.memLp_val.aestronglyMeasurable.norm.pow 2).mul hinv_m).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply, Pi.pow_apply]; ring)
        refine MemLp.integrable one_le_two (MemLp.of_bound
          (we.memLp_val.aestronglyMeasurable.mul hq_m) (we.bound * ψ.bound) ?_)
        filter_upwards [we.ae_le, ψ.ae_le] with x hw hψx
        have hwe_nn : 0 ≤ we.val x := by rw [hwe_val x]; exact le_max_right _ _
        have hq_le : ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) ≤ ‖ψ.val x‖ := by
          have hρ_ge : ‖ψ.val x‖ ≤ Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := by
            calc ‖ψ.val x‖ = Real.sqrt (‖ψ.val x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (‖ψ.val x‖ ^ 2 + e ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg e])
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith [norm_nonneg (ψ.val x)]
        rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
        exact mul_le_mul (le_trans (le_abs_self _) hw) (le_trans hq_le hψx) (by positivity) we.bound_nonneg
      have hI2 : Integrable (fun x => we.val x * h.val x) (volume.restrict D_N.Ω) :=
        we.memLp_val.integrable_mul h.memLp_val
      rw [← integral_sub hI1 hI2]
      refine integral_congr_ae (ae_of_all _ fun x => ?_)
      dsimp only
      rw [hwe_val_eq x]; ring
    have hM := congrArg (κ_N ^ 2 * ·) hMass_diff
    rw [mul_sub] at hM
    linarith [hGL, hVolL_ge, hVolR_le, hh_eq, hgrad_split, hRob_diff, hM]
  -- Now let `n → ∞` (`ε n → 0⁺`) via Dominated Convergence on all three integrals!
  have hLHS_tendsto : Tendsto (fun n : ℕ =>
      κ_N ^ 2 * ∫ x in D_N.Ω, max (Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - Real.sqrt (h.val x ^ 2 + ε n ^ 2)) 0 *
        (‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - h.val x))
      atTop (𝓝 (κ_N ^ 2 * ∫ x in D_N.Ω, (max (‖ψ.val x‖ - h.val x) 0) ^ 2)) := by
    refine Tendsto.const_mul (κ_N ^ 2) ?_
    have : IsFiniteMeasure (volume.restrict D_N.Ω) := ⟨by simp [D_N.vol_ne_top.lt_top]⟩
    refine tendsto_integral_of_dominated_convergence (fun _ => (ψ.bound + 1) * (ψ.bound + h.bound)) ?_ (integrable_const _) ?_ ?_
    · intro n
      have hεp := hε_pos n
      have hρm : AEStronglyMeasurable (fun x => Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).comp_aestronglyMeasurable
          (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)
      have hhm : AEStronglyMeasurable (fun x => Real.sqrt (h.val x ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) :=
        (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).comp_aestronglyMeasurable
          h.memLp_val.aestronglyMeasurable
      have hinv : AEStronglyMeasurable (fun x => ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) :=
        ((continuous_pow 2).div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
          fun t => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hεp 2))).ne').comp_aestronglyMeasurable
          ψ.memLp_val.aestronglyMeasurable.norm
      exact ((hρm.sub hhm).sup (aestronglyMeasurable_const (b := (0 : ℝ)))).mul (hinv.sub h.memLp_val.aestronglyMeasurable)
    · intro n
      have hεp := hε_pos n
      filter_upwards [ψ.ae_le, h.ae_le, hh.1] with x hψx hhx hh_nn
      have hε1 : ε n ≤ 1 := by dsimp only [ε]; rw [div_le_one (by positivity)]; linarith [Nat.cast_nonneg (α := ℝ) n]
      have h1 : max (Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - Real.sqrt (h.val x ^ 2 + ε n ^ 2)) 0 ≤ ψ.bound + 1 := by
        apply max_le _ (add_nonneg ψ.bound_nonneg zero_le_one)
        have htri : Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) ≤ ‖ψ.val x‖ + ε n := by
          rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖ψ.val x‖ + ε n)]
          exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (ψ.val x), hεp])
        linarith [Real.sqrt_nonneg (h.val x ^ 2 + ε n ^ 2)]
      have h2 : |‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - h.val x| ≤ ψ.bound + h.bound := by
        have hq : 0 ≤ ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) ∧
            ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) ≤ ‖ψ.val x‖ := by
          refine ⟨by positivity, ?_⟩
          have hρ_ge : ‖ψ.val x‖ ≤ Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) := by
            calc ‖ψ.val x‖ = Real.sqrt (‖ψ.val x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
              _ ≤ Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
          rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith [norm_nonneg (ψ.val x)]
        calc |‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) - h.val x|
            ≤ |‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)| + |h.val x| := abs_sub _ _
          _ ≤ ψ.bound + h.bound := by rw [abs_of_nonneg hq.1]; linarith
      rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (le_max_right _ _)]
      exact mul_le_mul h1 h2 (abs_nonneg _) (add_nonneg ψ.bound_nonneg zero_le_one)
    · filter_upwards [hh.1] with x hh_nn
      have hρ_lim : Tendsto (fun n => Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖ψ.val x‖) := by
        have h1 := ((tendsto_const_nhds (x := ‖ψ.val x‖ ^ 2)).add (hε_lim.pow 2)).sqrt
        rw [show ‖ψ.val x‖ ^ 2 + (0 : ℝ) ^ 2 = ‖ψ.val x‖ ^ 2 by ring, Real.sqrt_sq (norm_nonneg _)] at h1
        exact h1
      have hh_lim : Tendsto (fun n => Real.sqrt (h.val x ^ 2 + ε n ^ 2)) atTop (𝓝 (h.val x)) := by
        have h1 := ((tendsto_const_nhds (x := h.val x ^ 2)).add (hε_lim.pow 2)).sqrt
        rw [show h.val x ^ 2 + (0 : ℝ) ^ 2 = h.val x ^ 2 by ring, Real.sqrt_sq hh_nn] at h1
        exact h1
      have hq_lim : Tendsto (fun n => ‖ψ.val x‖ ^ 2 / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖ψ.val x‖) := by
        rcases eq_or_lt_of_le (norm_nonneg (ψ.val x)) with h0 | hpos
        · simp [← h0]
        · have h1 := (tendsto_const_nhds (x := ‖ψ.val x‖ ^ 2)).div hρ_lim hpos.ne'
          rw [show ‖ψ.val x‖ ^ 2 / ‖ψ.val x‖ = ‖ψ.val x‖ by field_simp [hpos.ne']] at h1
          exact h1
      have hprod := ((hρ_lim.sub hh_lim).max (tendsto_const_nhds (x := (0 : ℝ)))).mul
        (hq_lim.sub (tendsto_const_nhds (x := h.val x)))
      have heq : max (‖ψ.val x‖ - h.val x) 0 * (‖ψ.val x‖ - h.val x) = (max (‖ψ.val x‖ - h.val x) 0) ^ 2 := by
        rcases le_or_gt (‖ψ.val x‖ - h.val x) 0 with hle | hgt
        · rw [max_eq_right hle]; ring
        · rw [max_eq_left hgt.le, sq]
      rwa [heq] at hprod
  -- RHS_1 (gradient error) → 0 by DCT (`1 - h / √(h² + ε²) → 0` when `h > 0`, and `∇h = 0` a.e. when `h = 0`!)
  have hRHS1_tendsto : Tendsto (fun n : ℕ =>
      ∫ x in D_N.Ω, (if Real.sqrt (h.val x ^ 2 + ε n ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) then
        (1 - h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) *
          (matInnerR (C.M x) (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (h.grad x) -
           (h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) * matNormSqR (C.M x) (h.grad x))
        else 0)) atTop (𝓝 0) := by
    have hI_D := integrable_matNormSqC C (memLp_covGrad C ψ.toWeakH1C)
    have hI_H := integrable_matNormSqR C h.memLp_grad
    have hdom : Integrable (fun x => matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + 2 * matNormSqR (C.M x) (h.grad x))
        (volume.restrict D_N.Ω) := hI_D.add (hI_H.const_mul 2)
    have h0_int : (∫ _ : Ed d in D_N.Ω, (0 : ℝ)) = 0 := integral_zero _ _
    conv_rhs => rw [← h0_int]
    refine tendsto_integral_of_dominated_convergence
      (fun x => matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + 2 * matNormSqR (C.M x) (h.grad x)) ?_ hdom ?_ ?_
    · intro n
      have hεp := hε_pos n
      have ρm : AEStronglyMeasurable (fun x => Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) :=
        (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).comp_aestronglyMeasurable
          (ψ.memLp_val.aestronglyMeasurable.norm.pow 2)
      have hm : AEStronglyMeasurable (fun x => Real.sqrt (h.val x ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) :=
        (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).comp_aestronglyMeasurable
          h.memLp_val.aestronglyMeasurable
      have hset : MeasurableSet {x : Ed d | hm.mk _ x < ρm.mk _ x} :=
        measurableSet_lt hm.measurable_mk ρm.measurable_mk
      have hratio : AEStronglyMeasurable (fun x => h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) :=
        (continuous_id.div (((continuous_pow 2).add continuous_const).sqrt)
          fun t => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hεp 2))).ne').comp_aestronglyMeasurable h.memLp_val.aestronglyMeasurable
      have hgρ_m : ∀ i, AEStronglyMeasurable (fun x => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re /
          Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (volume.restrict D_N.Ω) := by
        intro i
        have h1 : AEStronglyMeasurable (fun x => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re) (volume.restrict D_N.Ω) :=
          Complex.continuous_re.comp_aestronglyMeasurable
            ((Complex.conjCLE.continuous.comp_aestronglyMeasurable ψ.memLp_val.aestronglyMeasurable).mul
              (memLp_covGrad C ψ.toWeakH1C i).aestronglyMeasurable)
        have hinv : AEStronglyMeasurable (fun x => (Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2))⁻¹) (volume.restrict D_N.Ω) :=
          ((Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).inv₀
            fun t => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hεp 2))).ne').comp_aestronglyMeasurable
            ψ.memLp_val.aestronglyMeasurable.norm
        exact (h1.mul hinv).congr (ae_of_all _ fun x => by dsimp only [Pi.mul_apply]; rw [div_eq_mul_inv])
      have hmat_m : AEStronglyMeasurable (fun x => matInnerR (C.M x)
          (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (h.grad x))
          (volume.restrict D_N.Ω) := by
        unfold matInnerR
        exact Finset.aestronglyMeasurable_fun_sum _ fun i _ => Finset.aestronglyMeasurable_fun_sum _ fun j _ =>
          ((hgρ_m i).mul (C.M_meas i j)).mul (h.memLp_grad j).aestronglyMeasurable
      have hinner := ((aestronglyMeasurable_const (b := (1 : ℝ))).sub hratio).mul (hmat_m.sub (hratio.mul hI_H.aestronglyMeasurable))
      refine (hinner.indicator hset).congr ?_
      filter_upwards [hm.ae_eq_mk, ρm.ae_eq_mk] with x h1 h2
      simp only [Set.indicator, Set.mem_setOf_eq, Pi.mul_apply, Pi.sub_apply, ← h1, ← h2]
    · intro n
      filter_upwards [C.M_elliptic, hh.1] with x hMx hh_nn
      have hD_nn := matNormSqC_nonneg C.m_min_pos.le hMx (covGrad C.A ψ.val ψ.grad x)
      have hH_nn := matNormSqR_nonneg C.m_min_pos.le hMx (h.grad x)
      rw [Real.norm_eq_abs]
      split_ifs
      · set gρ : Fin d → ℝ := fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)
        have hkato := kato_diamagnetic_aniso C.m_min_pos.le hMx (hε_pos n) (ψ.val x) (covGrad C.A ψ.val ψ.grad x) gρ
          (fun i => by dsimp only [gρ]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < ‖ψ.val x‖ ^ 2 + ε n ^ 2)).ne'])
        have hcs := matInnerR_sq_le C.m_min_pos.le hMx gρ (h.grad x)
        have habs_in : |matInnerR (C.M x) gρ (h.grad x)| ≤ matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + matNormSqR (C.M x) (h.grad x) := by
          have h1 : matNormSqR (C.M x) gρ * matNormSqR (C.M x) (h.grad x) ≤
              (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + matNormSqR (C.M x) (h.grad x)) ^ 2 := by
            have h2 : matNormSqR (C.M x) gρ * matNormSqR (C.M x) (h.grad x) ≤
                matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) * matNormSqR (C.M x) (h.grad x) :=
              mul_le_mul_of_nonneg_right hkato hH_nn
            nlinarith [sq_nonneg (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) - matNormSqR (C.M x) (h.grad x))]
          exact abs_le_of_sq_le_sq (le_trans hcs h1) (add_nonneg hD_nn hH_nn)
        have hrat : 0 ≤ h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) ∧ h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) ≤ 1 := by
          refine ⟨div_nonneg hh_nn (Real.sqrt_nonneg _), ?_⟩
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc h.val x = Real.sqrt (h.val x ^ 2) := (Real.sqrt_sq hh_nn).symm
            _ ≤ Real.sqrt (h.val x ^ 2 + ε n ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
        rw [abs_mul, abs_of_nonneg (by linarith)]
        have hsub_le : |matInnerR (C.M x) gρ (h.grad x) -
            h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) * matNormSqR (C.M x) (h.grad x)| ≤
            matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + 2 * matNormSqR (C.M x) (h.grad x) := by
          calc _ ≤ |matInnerR (C.M x) gρ (h.grad x)| +
                |h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) * matNormSqR (C.M x) (h.grad x)| := abs_sub _ _
            _ = |matInnerR (C.M x) gρ (h.grad x)| + (h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) * matNormSqR (C.M x) (h.grad x) := by
                rw [abs_mul, abs_of_nonneg hrat.1, abs_of_nonneg hH_nn]
            _ ≤ _ := by nlinarith
        exact le_trans (mul_le_of_le_one_left (abs_nonneg _) (by linarith)) hsub_le
      · rw [abs_zero]; linarith
    · filter_upwards [C.M_elliptic, hh.1, ae_all_iff.mpr (hSob.grad_zero_on_zero h.toWeakH1R)] with x hMx hh_nn hgz
      rcases eq_or_lt_of_le hh_nn with h0 | hpos
      · have hg0 : h.grad x = 0 := funext fun i => hgz i h0.symm
        have heq0 : ∀ n : ℕ, (if Real.sqrt (h.val x ^ 2 + ε n ^ 2) < Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2) then
            (1 - h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) *
              (matInnerR (C.M x) (fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)) (h.grad x) -
               (h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) * matNormSqR (C.M x) (h.grad x))
            else 0) = 0 := fun n => by rw [hg0]; unfold matNormSqR matInnerR; simp
        simp_rw [heq0]; exact tendsto_const_nhds
      · have hrat_lim : Tendsto (fun n => 1 - h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) atTop (𝓝 0) := by
          have h1 : Tendsto (fun n => Real.sqrt (h.val x ^ 2 + ε n ^ 2)) atTop (𝓝 (h.val x)) := by
            have h1' := ((tendsto_const_nhds (x := h.val x ^ 2)).add (hε_lim.pow 2)).sqrt
            rw [show h.val x ^ 2 + (0 : ℝ) ^ 2 = h.val x ^ 2 by ring, Real.sqrt_sq hh_nn] at h1'
            exact h1'
          have h2 := (tendsto_const_nhds (x := (1 : ℝ))).sub ((tendsto_const_nhds (x := h.val x)).div h1 hpos.ne')
          rw [div_self hpos.ne', sub_self] at h2
          exact h2
        have hbound_lim : Tendsto (fun n => (1 - h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) *
            (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + 2 * matNormSqR (C.M x) (h.grad x))) atTop (𝓝 0) := by
          simpa using hrat_lim.mul_const (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + 2 * matNormSqR (C.M x) (h.grad x))
        refine squeeze_zero_norm (fun n => ?_) hbound_lim
        rw [Real.norm_eq_abs]
        have hD_nn := matNormSqC_nonneg C.m_min_pos.le hMx (covGrad C.A ψ.val ψ.grad x)
        have hH_nn := matNormSqR_nonneg C.m_min_pos.le hMx (h.grad x)
        have hrat : 0 ≤ h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) ∧ h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) ≤ 1 := by
          refine ⟨div_nonneg hh_nn (Real.sqrt_nonneg _), ?_⟩
          rw [div_le_one (Real.sqrt_pos.mpr (by positivity))]
          calc h.val x = Real.sqrt (h.val x ^ 2) := (Real.sqrt_sq hh_nn).symm
            _ ≤ Real.sqrt (h.val x ^ 2 + ε n ^ 2) := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
        split_ifs
        · set gρ : Fin d → ℝ := fun i => (star (ψ.val x) * covGrad C.A ψ.val ψ.grad x i).re / Real.sqrt (‖ψ.val x‖ ^ 2 + ε n ^ 2)
          have hkato := kato_diamagnetic_aniso C.m_min_pos.le hMx (hε_pos n) (ψ.val x) (covGrad C.A ψ.val ψ.grad x) gρ
            (fun i => by dsimp only [gρ]; field_simp [(Real.sqrt_pos.mpr (by positivity : 0 < ‖ψ.val x‖ ^ 2 + ε n ^ 2)).ne'])
          have hcs := matInnerR_sq_le C.m_min_pos.le hMx gρ (h.grad x)
          have habs_in : |matInnerR (C.M x) gρ (h.grad x)| ≤ matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + matNormSqR (C.M x) (h.grad x) := by
            have h1 : matNormSqR (C.M x) gρ * matNormSqR (C.M x) (h.grad x) ≤
                (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) + matNormSqR (C.M x) (h.grad x)) ^ 2 := by
              have h2 := mul_le_mul_of_nonneg_right hkato hH_nn
              nlinarith [sq_nonneg (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) - matNormSqR (C.M x) (h.grad x))]
            exact abs_le_of_sq_le_sq (le_trans hcs h1) (add_nonneg hD_nn hH_nn)
          rw [abs_mul, abs_of_nonneg (by linarith)]
          refine mul_le_mul_of_nonneg_left ?_ (by linarith)
          calc |matInnerR (C.M x) gρ (h.grad x) - h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) * matNormSqR (C.M x) (h.grad x)|
              ≤ |matInnerR (C.M x) gρ (h.grad x)| + |h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2) * matNormSqR (C.M x) (h.grad x)| :=
                abs_sub _ _
            _ = |matInnerR (C.M x) gρ (h.grad x)| + (h.val x / Real.sqrt (h.val x ^ 2 + ε n ^ 2)) * matNormSqR (C.M x) (h.grad x) := by
                rw [abs_mul, abs_of_nonneg hrat.1, abs_of_nonneg hH_nn]
            _ ≤ _ := by nlinarith
        · rw [abs_zero]; exact mul_nonneg (by linarith) (by linarith)
  -- RHS_2 (Robin error): note that on `{√(|ψ|² + e²) > √(h² + e²)}`, we have `|ψ| > |h| ≥ h`, so
  -- `h - |ψ|² / √(|ψ|² + e²) ≤ |ψ| - |ψ|² / √(|ψ|² + e²) = |ψ| (√(|ψ|² + e²) - |ψ|) / √(|ψ|² + e²) ≤ e`!
  -- Actually `max(√(|ψ|²+e²) - √(h²+e²), 0) * (h - |ψ|²/√(|ψ|²+e²)) ≤ |ψ| * e`? Even better:
  -- on `{√(|ψ|²+e²) > √(h²+e²)}`, `√(|ψ|²+e²) - √(h²+e²) ≤ |ψ|`, and `h - |ψ|²/√(|ψ|²+e²) ≤ |ψ| - |ψ|²/√(|ψ|²+e²) ≤ e` ->
  -- WAIT: for `Γ_R` of possibly infinite measure, notice `‖tr ψ‖ ∈ L²(Γ_R)` and `tr h ∈ L²(Γ_R)`!
  -- So `max(√(|ψ|²+e²) - √(h²+e²), 0) ≤ ‖tr ψ‖` AND `h - |ψ|²/√(|ψ|²+e²) ≤ |h| + ‖tr ψ‖` ->
  -- dominated by `(1 / b_min) * ‖tr ψ‖ * (|tr h| + ‖tr ψ‖) ∈ L¹(Γ_R)` AND converges pointwise to `≤ 0`!!
  have hRHS2_lim_le0 : ∃ L : ℝ, L ≤ 0 ∧ Tendsto (fun n : ℕ =>
      ∫ x in D_N.Γ_R, (1 / D_N.b x) *
        max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2)) 0 *
        (tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)) ∂D_N.surf)
      atTop (𝓝 L) := by
    refine ⟨∫ x in D_N.Γ_R, (1 / D_N.b x) * max (‖tr.traceC ψ.toWeakH1C x‖ - |tr.traceR h.toWeakH1R x|) 0 *
        (tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖) ∂D_N.surf, ?_, ?_⟩
    · refine integral_nonpos_of_ae ?_
      filter_upwards [D_N.b_ae_ge] with x hb
      change (1 / D_N.b x) * max (‖tr.traceC ψ.toWeakH1C x‖ - |tr.traceR h.toWeakH1R x|) 0 *
        (tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖) ≤ 0
      have hbp : 0 < D_N.b x := lt_of_lt_of_le D_N.b_min_pos hb
      rcases le_or_gt (‖tr.traceC ψ.toWeakH1C x‖ - |tr.traceR h.toWeakH1R x|) 0 with hle | hgt
      · rw [max_eq_right hle, mul_zero, zero_mul]
      · rw [max_eq_left hgt.le]
        have hlt : tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖ ≤ 0 := by linarith [le_abs_self (tr.traceR h.toWeakH1R x)]
        have hpos1 : 0 ≤ (1 / D_N.b x) * (‖tr.traceC ψ.toWeakH1C x‖ - |tr.traceR h.toWeakH1R x|) := by positivity
        nlinarith
    · have hψ_L2 := tr.memLp_traceC ψ.toWeakH1C
      have hh_L2 := tr.memLp_traceR h.toWeakH1R
      have hdom : Integrable (fun x => (1 / D_N.b_min) * (‖tr.traceC ψ.toWeakH1C x‖ * (|tr.traceR h.toWeakH1R x| + ‖tr.traceC ψ.toWeakH1C x‖)))
          (D_N.surf.restrict D_N.Γ_R) := by
        have h1 := hψ_L2.norm.integrable_mul (hh_L2.norm.add hψ_L2.norm)
        refine (h1.const_mul (1 / D_N.b_min)).congr (ae_of_all _ fun x => ?_)
        simp [Pi.mul_apply, Pi.add_apply, Real.norm_eq_abs]
      refine tendsto_integral_of_dominated_convergence _ ?_ hdom ?_ ?_
      · intro n
        have hεp := hε_pos n
        have hinv_b : AEStronglyMeasurable (fun x => 1 / D_N.b x) (D_N.surf.restrict D_N.Γ_R) :=
          ((measurable_const.div measurable_id).comp_aemeasurable D_N.b_meas.aemeasurable).aestronglyMeasurable
        have hρm : AEStronglyMeasurable (fun x => Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)) (D_N.surf.restrict D_N.Γ_R) :=
          (Real.continuous_sqrt.comp (continuous_id.add continuous_const)).comp_aestronglyMeasurable
            (hψ_L2.aestronglyMeasurable.norm.pow 2)
        have hhm : AEStronglyMeasurable (fun x => Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2)) (D_N.surf.restrict D_N.Γ_R) :=
          (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const)).comp_aestronglyMeasurable
            hh_L2.aestronglyMeasurable
        have hq : AEStronglyMeasurable (fun x => ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2))
            (D_N.surf.restrict D_N.Γ_R) :=
          ((continuous_pow 2).div (Real.continuous_sqrt.comp ((continuous_pow 2).add continuous_const))
            fun t => (Real.sqrt_pos.mpr (add_pos_of_nonneg_of_pos (sq_nonneg t) (pow_pos hεp 2))).ne').comp_aestronglyMeasurable
            hψ_L2.aestronglyMeasurable.norm
        exact (hinv_b.mul ((hρm.sub hhm).sup (aestronglyMeasurable_const (b := (0 : ℝ))))).mul (hh_L2.aestronglyMeasurable.sub hq)
      · intro n
        have hεp := hε_pos n
        filter_upwards [D_N.b_ae_ge] with x hb
        have hbp : 0 < D_N.b x := lt_of_lt_of_le D_N.b_min_pos hb
        have h1 : max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2)) 0 ≤
            ‖tr.traceC ψ.toWeakH1C x‖ := by
          apply max_le _ (norm_nonneg _)
          have htri : Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) ≤ ‖tr.traceC ψ.toWeakH1C x‖ + ε n := by
            rw [← Real.sqrt_sq (by positivity : 0 ≤ ‖tr.traceC ψ.toWeakH1C x‖ + ε n)]
            exact Real.sqrt_le_sqrt (by nlinarith [norm_nonneg (tr.traceC ψ.toWeakH1C x), hεp])
          have hlo : ε n ≤ Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2) :=
            calc ε n = Real.sqrt (ε n ^ 2) := (Real.sqrt_sq hεp.le).symm
              _ ≤ Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2) :=
                  Real.sqrt_le_sqrt (by linarith [sq_nonneg (tr.traceR h.toWeakH1R x)])
          linarith
        have h2 : |tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)| ≤
            |tr.traceR h.toWeakH1R x| + ‖tr.traceC ψ.toWeakH1C x‖ := by
          have hq : 0 ≤ ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) ∧
              ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) ≤ ‖tr.traceC ψ.toWeakH1C x‖ := by
            refine ⟨by positivity, ?_⟩
            have hρ_ge : ‖tr.traceC ψ.toWeakH1C x‖ ≤ Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) := by
              calc ‖tr.traceC ψ.toWeakH1C x‖ = Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2) := (Real.sqrt_sq (norm_nonneg _)).symm
                _ ≤ _ := Real.sqrt_le_sqrt (by linarith [sq_nonneg (ε n)])
            rw [div_le_iff₀ (Real.sqrt_pos.mpr (by positivity))]; nlinarith [norm_nonneg (tr.traceC ψ.toWeakH1C x)]
          calc _ ≤ |tr.traceR h.toWeakH1R x| + |‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)| := abs_sub _ _
            _ ≤ _ := by rw [abs_of_nonneg hq.1]; linarith
        have hinv_le : 1 / D_N.b x ≤ 1 / D_N.b_min := one_div_le_one_div_of_le D_N.b_min_pos hb
        rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 1 / D_N.b x),
            abs_of_nonneg (le_max_right _ _)]
        have hmul : max (Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2) - Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2)) 0 *
            |tr.traceR h.toWeakH1R x - ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)| ≤
            ‖tr.traceC ψ.toWeakH1C x‖ * (|tr.traceR h.toWeakH1R x| + ‖tr.traceC ψ.toWeakH1C x‖) :=
          mul_le_mul h1 h2 (abs_nonneg _) (norm_nonneg _)
        rw [mul_assoc]
        exact mul_le_mul hinv_le hmul (by positivity) (one_div_nonneg.mpr D_N.b_min_pos.le)
      · refine ae_of_all _ fun x => ?_
        have hρ_lim : Tendsto (fun n => Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2)) atTop (𝓝 ‖tr.traceC ψ.toWeakH1C x‖) := by
          have h1 := ((tendsto_const_nhds (x := ‖tr.traceC ψ.toWeakH1C x‖ ^ 2)).add (hε_lim.pow 2)).sqrt
          rw [show ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + (0 : ℝ) ^ 2 = ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 by ring,
              Real.sqrt_sq (norm_nonneg _)] at h1
          exact h1
        have hh_lim : Tendsto (fun n => Real.sqrt (tr.traceR h.toWeakH1R x ^ 2 + ε n ^ 2)) atTop (𝓝 |tr.traceR h.toWeakH1R x|) := by
          have h1 := ((tendsto_const_nhds (x := tr.traceR h.toWeakH1R x ^ 2)).add (hε_lim.pow 2)).sqrt
          rw [show tr.traceR h.toWeakH1R x ^ 2 + (0 : ℝ) ^ 2 = tr.traceR h.toWeakH1R x ^ 2 by ring,
              Real.sqrt_sq_eq_abs] at h1
          exact h1
        have hq_lim : Tendsto (fun n => ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / Real.sqrt (‖tr.traceC ψ.toWeakH1C x‖ ^ 2 + ε n ^ 2))
            atTop (𝓝 ‖tr.traceC ψ.toWeakH1C x‖) := by
          rcases eq_or_lt_of_le (norm_nonneg (tr.traceC ψ.toWeakH1C x)) with h0 | hpos
          · simp [← h0]
          · have h1 := (tendsto_const_nhds (x := ‖tr.traceC ψ.toWeakH1C x‖ ^ 2)).div hρ_lim hpos.ne'
            rw [show ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 / ‖tr.traceC ψ.toWeakH1C x‖ = ‖tr.traceC ψ.toWeakH1C x‖ by field_simp [hpos.ne']] at h1
            exact h1
        exact (tendsto_const_nhds.mul ((hρ_lim.sub hh_lim).max tendsto_const_nhds)).mul (tendsto_const_nhds.sub hq_lim)
  -- Conclude `κ_N² ∫ (max (‖ψ‖ - h) 0)² ≤ L ≤ 0`, hence `‖ψ‖ ≤ h` a.e.!
  obtain ⟨L, hL_le0, hRHS2_tendsto⟩ := hRHS2_lim_le0
  have hlim_le : κ_N ^ 2 * ∫ x in D_N.Ω, (max (‖ψ.val x‖ - h.val x) 0) ^ 2 ≤ 0 + L :=
    le_of_tendsto_of_tendsto hLHS_tendsto (hRHS1_tendsto.add hRHS2_tendsto) (Eventually.of_forall hstep_eps)
  have hint_le0 : ∫ x in D_N.Ω, (max (‖ψ.val x‖ - h.val x) 0) ^ 2 ≤ 0 := by
    have hκ2 : 0 < κ_N ^ 2 := pow_pos hκ 2
    nlinarith
  have hint_eq0 : ∫ x in D_N.Ω, (max (‖ψ.val x‖ - h.val x) 0) ^ 2 = 0 :=
    le_antisymm hint_le0 (integral_nonneg fun _ => sq_nonneg _)
  have hI_max : Integrable (fun x => (max (‖ψ.val x‖ - h.val x) 0) ^ 2) (volume.restrict D_N.Ω) := by
    have : IsFiniteMeasure (volume.restrict D_N.Ω) := ⟨by simp [D_N.vol_ne_top.lt_top]⟩
    refine MemLp.integrable one_le_two (MemLp.of_bound
      (((ψ.memLp_val.aestronglyMeasurable.norm.sub h.memLp_val.aestronglyMeasurable).sup aestronglyMeasurable_const).pow 2)
      ((ψ.bound + h.bound) ^ 2) ?_)
    filter_upwards [ψ.ae_le, h.ae_le] with x hψx hhx
    have h1 : max (‖ψ.val x‖ - h.val x) 0 ≤ ψ.bound + h.bound :=
      max_le (by linarith [neg_le_of_abs_le hhx]) (add_nonneg ψ.bound_nonneg h.bound_nonneg)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [le_max_right (‖ψ.val x‖ - h.val x) 0]
  have hae0 := (integral_eq_zero_iff_of_nonneg_ae (ae_of_all _ fun _ => sq_nonneg _) hI_max).mp hint_eq0
  filter_upwards [hae0] with x hx
  have h0 : max (‖ψ.val x‖ - h.val x) 0 = 0 := sq_eq_zero_iff.mp hx
  have hle := le_max_left (‖ψ.val x‖ - h.val x) 0
  linarith

/-- **Theorem 4(c)(2) End-to-End (`thm:inhom` (c)(2), eq. (T4c))**: Given a weak GL solution `ψ`
on the barrier sub-slab `D_a` with `α ≤ -κ_N²`, `ClassicalSobolevCalculus`, `TraceOp`, a weak
`M`-harmonic potential `ψh` satisfying the cylindrical slab geometry `|∇ψh|_M² = m₁/(4a²)` and
`G_M = m₁ A/(2a)`, and a weak screened barrier `h` with `‖ψ‖ ≤ h` on `Γ₀ ∪ Γ₁` and
`h ≤ M_∞ cosh(κ̃_N a) / cosh(κ̃_N L_N / 2)` a.e., proves `‖ψ‖ ≤ h` a.e. via `thm_inhom_c_barrier`
and deduces the exact cylindrical SNS barrier supercurrent ceiling (T4c). -/
theorem thm_inhom_c_slab_full {d : ℕ} {D_a : GLDomain d} {C : GLCoeffs d D_a.Ω} {tr : TraceOp D_a}
    (hSob : ClassicalSobolevCalculus D_a tr)
    {ψ : WeakH1LinfC D_a.Ω} (hψ : IsWeakGLSolution D_a C tr ψ)
    {ψh : WeakH1LinfR D_a.Ω} (hψh : IsHarmonicPotential D_a C.M tr ψh)
    {M_inf m₁ A a L_N κ_N : ℝ}
    (hM_nn : 0 ≤ M_inf) (hm₁ : 0 < m₁) (hA : 0 < A) (ha : 0 < a) (hκ : 0 < κ_N)
    (hα_neg : ∀ᵐ x ∂volume.restrict D_a.Ω, C.α x ≤ -(κ_N ^ 2))
    {h : WeakH1LinfR D_a.Ω} (hh : IsScreenedBarrier D_a C.M tr κ_N h)
    (hbdry : ∀ᵐ x ∂D_a.surf.restrict (D_a.Γ₀ ∪ D_a.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ≤ tr.traceR h.toWeakH1R x)
    (hh_slab : ∀ᵐ x ∂volume.restrict D_a.Ω,
      h.val x ≤ M_inf * Real.cosh (κ_N / Real.sqrt m₁ * a) / Real.cosh (κ_N / Real.sqrt m₁ * (L_N / 2)))
    (hgrad_ψh : ∀ᵐ x ∂volume.restrict D_a.Ω, matNormSqR (C.M x) (ψh.grad x) = m₁ / (4 * a ^ 2))
    (hG_eq : conductance D_a.Ω C.M ψh.toWeakH1R = m₁ * A / (2 * a)) :
    let κ_tilde := κ_N / Real.sqrt m₁
    |transportCurrent D_a.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      M_inf ^ 2 * m₁ * A *
        (Real.pi / (4 * a * Real.sqrt (2 + 16 * a ^ 2 * κ_tilde ^ 2 / Real.pi ^ 2))) *
        (Real.cosh (κ_tilde * a) ^ 2 / Real.cosh (κ_tilde * L_N / 2) ^ 2) := by
  have hbar := thm_inhom_c_barrier hSob hψ hκ hα_neg hh hbdry
  have hψ_slab : ∀ᵐ x ∂volume.restrict D_a.Ω,
      ‖ψ.val x‖ ^ 2 ≤ (M_inf * Real.cosh (κ_N / Real.sqrt m₁ * a) / Real.cosh (κ_N / Real.sqrt m₁ * (L_N / 2))) ^ 2 := by
    filter_upwards [hbar, hh_slab] with x h1 h2
    have hle : ‖ψ.val x‖ ≤ M_inf * Real.cosh (κ_N / Real.sqrt m₁ * a) / Real.cosh (κ_N / Real.sqrt m₁ * (L_N / 2)) :=
      le_trans h1 h2
    nlinarith [norm_nonneg (ψ.val x)]
  exact thm_inhom_c_slab hSob hψ hψh hM_nn hm₁ hA ha hκ hα_neg hgrad_ψh hG_eq hψ_slab

end SuperconductorCurrentLaw
