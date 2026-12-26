/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Sobolev.W1p.ChainRule. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Sobolev.Wkp.Local.Approximation
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Sobolev.WeakDeriv.Limit
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Sobolev.WeakDeriv.Local
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.Lp.L1Convergence
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence
import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Calculus.BumpFunction.Basic
import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Topology.MetricSpace.Lipschitz.Basic
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.Lp.Norm

/-!
# The chain rule and the positive part in `W^{1,p}(Ω)` for `p < ∞`

For `1 ≤ p < ∞`, `W^{1,p}(Ω)` is stable under composition with a Lipschitz `C¹` function `F`
vanishing at `0`, and the weak gradient obeys the classical chain rule

`∇(F ∘ u) = F'(u) ∇u`.

In the same exponent range, its limiting case is the **truncation** property:
`u⁺ ∈ W^{1,p}(Ω)`, with

`∇(u⁺) = 1_{u > 0} ∇u`,

which is the starting point of the truncation arguments of elliptic regularity: the Caccioppoli
inequality for the truncations `(u − k)⁺` of a subsolution, and the weak maximum principle for a
weak solution, both test the equation against a truncation of the solution itself.

## The two limits

Neither statement can be read off from the definition, because a weak derivative is only defined
by integration against test functions and `F ∘ u` has no reason to be smooth.  Both are obtained
by approximation, and the *order* of the two limits matters.

* First, `u` is approximated. On a subdomain `V` relatively compact in `Ω`, test functions on `Ω`
  are dense in `W^{1,p}(V)` (`TauCeti.W1p.restrictL_mem_closure_range_ofTestFunctionₗ`), the
  chain rule is classical for them, and it passes to the limit because `V` has finite measure
  and weak derivatives are stable under `L¹` limits
  (`TauCeti.hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub`).  Here `F'` must be *continuous*: the
  convergence `F'(uₖ) → F'(u)` is what carries the derivative.  Locality of the weak derivative
  then returns the statement to `Ω`.
* Only then is the nonlinearity approximated.  The positive part is the limit of the `C¹`
  functions `Fδ t = ∫₀ᵗ χ(s / δ)`, where `χ` is `Real.smoothTransition`; the point of that choice
  is that `Fδ' = χ(· / δ)` vanishes identically on `(−∞, 0]`, so `Fδ'(t) → 1_{t > 0}` *including*
  at `t = 0`.  Taking the two limits in the other order would instead produce the factor
  `Fδ'(0)`, and the identification of the limit would need the separate fact that `∇u = 0` almost
  everywhere on `{u = 0}`.

## Main declarations

* `TauCeti.W1p.hasWeakFDerivOn_comp`: the chain rule, as a weak-derivative statement.
* `TauCeti.W1p.hasWeakFDerivOn_comp_of_ae_abs_le`: the chain rule for an essentially bounded `u`
  and a `C¹` function with no bound on its derivative.
* `TauCeti.W1p.contDiffComp`: `F ∘ u` as an element of `W^{1,p}(Ω)`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_comp_of_le`: the chain rule for `φ ∘ u` when `u` is
  bounded below by a positive constant `ε` and `φ` is only `C¹` on some `(δ, ∞)` with `δ < ε`,
  as for `log u` and `u⁻¹`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_log`: its instance `log u`, with gradient `u⁻¹ ∇u`.
* `TauCeti.W1p.exists_value_gradient_ae_eq_rpow`: its instance `u ^ r` for `r ≤ 1`, with gradient
  `r u ^ (r - 1) ∇u`.
* `TauCeti.W1p.hasWeakFDerivOn_posPart`: the weak gradient of the positive part.
* `TauCeti.W1p.posPartAboveOfMemLp`: the shifted truncation `(u - k)⁺` at an arbitrary
  level, assuming its value is globally in `Lᵖ`.
* `TauCeti.W1p.posPartAbove`: the shifted truncation `(u - k)⁺` for `k ≥ 0`, and
  `TauCeti.W1p.posPartAbove_posPartAbove`: truncating twice adds the levels, and
  `TauCeti.W1p.value_posPartAbove_nonneg_ae`: the truncation is nonnegative, and
  `TauCeti.W1p.value_posPartAbove`: its value is the `Lᵖ` truncation
  `MeasureTheory.Lp.posPartAbove` of the value of `u`.
* `TauCeti.W1p.posPart`: the positive part `u⁺` as an element of `W^{1,p}(Ω)`, with its value
  `TauCeti.W1p.value_posPart`, its nonnegativity `TauCeti.W1p.value_posPart_nonneg_ae` and its
  weak gradient `TauCeti.W1p.gradient_posPart_ae`.
* `TauCeti.W1p.posPart_eq_self_of_ae_nonneg`: the positive part of a nonnegative function is the
  function itself.

## References

* D. Gilbarg, N. S. Trudinger, *Elliptic Partial Differential Equations of Second Order*,
  Lemma 7.6.
* L. C. Evans, R. F. Gariepy, *Measure Theory and Fine Properties of Functions*, §4.2.2.
* H. Brezis, *Functional Analysis, Sobolev Spaces and Partial Differential Equations*,
  Proposition 9.5.
-/

public section

noncomputable section

namespace TauCeti

open Filter _root_.MeasureTheory Set TopologicalSpace
open scoped Distributions ENNReal Gradient InnerProductSpace NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

private theorem enorm_innerSL_sub (x y : E) :
    ‖innerSL ℝ x - innerSL ℝ y‖ₑ = ‖x - y‖ₑ := by
  rw [← map_sub, ← ofReal_norm, ← ofReal_norm, innerSL_apply_norm]

/-! ### The classical chain rule for a test function -/

section TestFunction

variable [FiniteDimensional ℝ E] {Omega : Opens E}

private theorem hasFDerivAt_comp_testFunction {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (phi : 𝓓(Omega, ℝ)) (x : E) :
    HasFDerivAt (fun y => F (phi y)) (innerSL ℝ (deriv F (phi x) • ∇ (phi : E → ℝ) x)) x := by
  have hd : HasFDerivAt (fun y => F (phi y))
      (deriv F (phi x) • fderiv ℝ (phi : E → ℝ) x) x :=
    HasDerivAt.comp_hasFDerivAt x ((hF.differentiable one_ne_zero).differentiableAt.hasDerivAt)
      ((phi.contDiff.differentiable (by simp)) x).hasFDerivAt
  refine hd.congr_fderiv ?_
  ext y
  simp [inner_gradient_left (𝕜 := ℝ) (f := (phi : E → ℝ)) (x := x) (y := y)]

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]

private theorem hasWeakFDerivOn_comp_testFunction {F : ℝ → ℝ} (hF : ContDiff ℝ 1 F)
    (phi : 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu Omega (fun x => F (phi x))
      fun x => innerSL ℝ (deriv F (phi x) • ∇ (phi : E → ℝ) x) := by
  have heq : fderiv ℝ (fun y => F (phi y)) =
      fun x => innerSL ℝ (deriv F (phi x) • ∇ (phi : E → ℝ) x) :=
    funext fun x => (hasFDerivAt_comp_testFunction hF phi x).fderiv
  have hcd : ContDiff ℝ 1 fun y => F (phi y) := hF.comp (phi.contDiff.of_le (by simp))
  rw [← heq]
  refine hasWeakFDerivOn_of_differentiableOn ?_ fun x _ =>
    (hasFDerivAt_comp_testFunction hF phi x).differentiableAt
  exact ((hcd.continuous_fderiv one_ne_zero).locallyIntegrable).locallyIntegrableOn _

end TestFunction

/-! ### The chain rule in `W^{1,p}(Ω)` for `p < ∞` -/

section ChainRule

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]
variable {F : ℝ → ℝ} {M : ℝ≥0}

private theorem memLp_comp_value (hlip : LipschitzWith M F) (hF0 : F 0 = 0)
    (u : W1p mu Omega p) :
    MemLp (fun x => F (W1p.value u x)) p (mu.restrict Omega) :=
  hlip.comp_memLp hF0 (Lp.memLp (W1p.value u))

private theorem memLp_deriv_smul_gradient (hF : ContDiff ℝ 1 F) (hM : ∀ t, ‖deriv F t‖₊ ≤ M)
    (u : W1p mu Omega p) :
    MemLp (fun x => deriv F (W1p.value u x) • W1p.gradient u x) p (mu.restrict Omega) := by
  have hcont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  refine MemLp.of_le ((Lp.memLp (W1p.gradient u)).const_smul (M : ℝ)) ?_ ?_
  · exact ((hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _)).smul
      (Lp.aestronglyMeasurable _))
  · filter_upwards with x
    have hb : ‖deriv F (W1p.value u x)‖ ≤ (M : ℝ) := by
      simpa [← NNReal.coe_le_coe] using hM (W1p.value u x)
    rw [norm_smul, Pi.smul_apply, norm_smul, Real.norm_of_nonneg M.coe_nonneg]
    exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)

variable [FiniteDimensional ℝ E]

private theorem locallyIntegrableOn_comp_value (hlip : LipschitzWith M F)
    (u : W1p mu Omega p) :
    LocallyIntegrableOn (fun x => F (W1p.value u x)) Omega mu := by
  have hzero : LipschitzWith M (fun t => F t - F 0) :=
    LipschitzWith.of_dist_le_mul fun x y => by
      simpa only [dist_sub_right] using hlip.dist_le_mul x y
  have hloc : LocallyIntegrableOn (fun x => F (W1p.value u x) - F 0) Omega mu :=
    locallyIntegrableOn_of_locallyIntegrable_restrict
      ((memLp_comp_value hzero (by simp) u).locallyIntegrable Fact.out)
  have heq : (fun x => F (W1p.value u x)) =
      (fun x => F (W1p.value u x) - F 0) + fun _ => F 0 := by
    funext x
    simp
  rw [heq]
  exact hloc.add (locallyIntegrableOn_const (F 0))

private theorem locallyIntegrableOn_deriv_smul_gradient (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p) (v : E) :
    LocallyIntegrableOn
      (fun x => innerSL ℝ (deriv F (W1p.value u x) • W1p.gradient u x) v) Omega mu := by
  refine locallyIntegrableOn_of_locallyIntegrable_restrict
    (((memLp_deriv_smul_gradient hF hM u).const_inner (𝕜 := ℝ) v).locallyIntegrable Fact.out
      |>.congr ?_)
  filter_upwards with x
  simp [real_inner_comm, real_inner_smul_right]

/-- The chain rule for the restriction to `V ≤ Ω` of a test function on `Ω`. -/
private theorem hasWeakFDerivOn_comp_restrictL_ofTestFunctionₗ (hF : ContDiff ℝ 1 F)
    {V : Opens E} (hVΩ : V ≤ Omega) (phi : 𝓓(Omega, ℝ)) :
    HasWeakFDerivOn mu V
      (fun x => F (W1p.value (W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p phi)) x))
      fun x => innerSL ℝ
        (deriv F (W1p.value (W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p phi)) x) •
          W1p.gradient (W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p phi)) x) := by
  have hv := W1p.value_restrictL_ofTestFunctionₗ_ae (mu := mu) (p := p) hVΩ phi
  have hg : ⇑(W1p.gradient (W1p.restrictL hVΩ (W1p.ofTestFunctionₗ mu Omega p phi)))
      =ᵐ[mu.restrict (V : Set E)] fun x => ∇ (phi : E → ℝ) x :=
    W1p.gradient_restrictL_ofTestFunctionₗ_ae hVΩ phi
  refine (((hasWeakFDerivOn_comp_testFunction (mu := mu) hF phi).mono hVΩ).congr_ae
    ?_).congr_ae_deriv ?_
  · filter_upwards [hv] with x hx; rw [hx]
  · filter_upwards [hv, hg] with x hx hgx; rw [hx, hgx]

/-- The chain rule on a subdomain relatively compact in `Ω`, where test functions on `Ω` are
dense and the measure is finite. -/
private theorem hasWeakFDerivOn_comp_aux (hp : p ≠ ∞) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p)
    {V : Opens E} (hVc : IsCompact (closure (V : Set E)))
    (hVO : closure (V : Set E) ⊆ (Omega : Set E)) :
    HasWeakFDerivOn mu V (fun x => F (W1p.value u x))
      fun x => innerSL ℝ (deriv F (W1p.value u x) • W1p.gradient u x) := by
  have hlip : LipschitzWith M F :=
    lipschitzWith_of_nnNorm_deriv_le (hF.differentiable one_ne_zero) hM
  have hcont : Continuous (deriv F) := (contDiff_one_iff_deriv.mp hF).2
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have : IsFiniteMeasure (mu.restrict (V : Set E)) := isFiniteMeasure_restrict.2
    ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  -- approximation of `w = u|_V` by test functions on `Ω`, almost everywhere along `ns`
  set w := W1p.restrictL hVΩ u
  obtain ⟨a, ha_mem, ha⟩ := mem_closure_iff_seq_limit.mp
    (W1p.restrictL_mem_closure_range_ofTestFunctionₗ hp hVc hVO u)
  choose phi hphi using ha_mem
  have hval : Tendsto (fun n => W1p.value (a n)) atTop (𝓝 (W1p.value w)) := by
    simpa only [Function.comp_def] using
      (W1p.value.continuous.tendsto w).comp ha
  have hgrad : Tendsto (fun n => W1p.gradient (a n)) atTop (𝓝 (W1p.gradient w)) := by
    simpa only [Function.comp_def] using
      (W1p.gradient.continuous.tendsto w).comp ha
  obtain ⟨ns, hns, hns_ae⟩ := (tendstoInMeasure_of_tendsto_Lp hval).exists_seq_tendsto_ae
  -- the values converge in `L¹(V)`, because `F` is Lipschitz
  have hconv1 : Tendsto (fun i => ∫⁻ x in (V : Set E),
      ‖F (W1p.value (a (ns i)) x) - F (W1p.value w x)‖ₑ ∂mu) atTop (𝓝 0) := by
    have h1 := ENNReal.Tendsto.const_mul (a := M) ((tendsto_lintegral_enorm_sub_of_tendsto_Lp
      hval).comp hns.tendsto_atTop) (Or.inr ENNReal.coe_ne_top)
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (by simpa using h1)
      (fun _ => zero_le) fun i => ?_
    rw [← lintegral_const_mul' _ _ ENNReal.coe_ne_top]
    refine lintegral_mono fun x => ?_
    rw [← eDist_eq_eNorm_sub, ← eDist_eq_eNorm_sub]
    exact hlip _ _
  -- the gradients converge in `L¹(V)`: the coefficient is bounded and continuous
  refine ((hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    (U := fun i x => innerSL ℝ
      (deriv F (W1p.value (a (ns i)) x) • W1p.gradient (a (ns i)) x))
    (locallyIntegrableOn_comp_value hlip w) (locallyIntegrableOn_deriv_smul_gradient hF hM w)
    (fun i => hphi (ns i) ▸ hasWeakFDerivOn_comp_restrictL_ofTestFunctionₗ hF hVΩ _)
    hconv1 (by simpa only [enorm_innerSL_sub] using (tendsto_lintegral_enorm_smul_sub
      (fun i => hcont.comp_aestronglyMeasurable (Lp.aestronglyMeasurable _))
      (Lp.aestronglyMeasurable _)
      (fun _ => .of_forall fun _ => hM _)
      (hns_ae.mono fun x hx => (hcont.tendsto _).comp hx)
      ((Lp.memLp (W1p.gradient w)).integrable Fact.out).2.ne
      ((tendsto_lintegral_enorm_sub_of_tendsto_Lp hgrad).comp hns.tendsto_atTop)))).congr_ae
    ?_).congr_ae_deriv ?_
  · filter_upwards [W1p.value_restrictL_ae hVΩ u] with x hx; rw [hx]
  · filter_upwards [W1p.value_restrictL_ae hVΩ u, W1p.gradient_restrictL_ae hVΩ u] with x hx hg
    rw [hx, hg]

/-- **The local chain rule for `W^{1,p}(Ω)` when `1 ≤ p < ∞`.** If `F` is `C¹` with
derivative bounded by `M`, then `F ∘ u` has the weak gradient `F'(u) ∇u` on `Ω`. No boundary
regularity of `Ω` is needed: the statement is local, and the approximation happens on subdomains
relatively compact in `Ω`. -/
theorem W1p.hasWeakFDerivOn_comp (hp : p ≠ ∞) (hF : ContDiff ℝ 1 F)
    (hM : ∀ t, ‖deriv F t‖₊ ≤ M) (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (fun x => F (W1p.value u x))
      fun x => innerSL ℝ (deriv F (W1p.value u x) • W1p.gradient u x) :=
  hasWeakFDerivOn_iff_forall_isCompact_closure.2 fun _ hVc hVO =>
    hasWeakFDerivOn_comp_aux hp hF hM u hVc hVO

/-- **The chain rule for essentially bounded Sobolev functions.** Let `1 ≤ p < ∞` and let
`u ∈ W^{1,p}(Ω)` be essentially bounded on `Ω`. For every `C¹` function `Φ`, the composition
`Φ ∘ u` has the weak gradient `Φ'(u) ∇u` on `Ω`.

Unlike `TauCeti.W1p.hasWeakFDerivOn_comp`, no bound on `Φ'` is assumed: only the values of `Φ`
near the essential range of `u` matter. -/
theorem W1p.hasWeakFDerivOn_comp_of_ae_abs_le (hp : p ≠ ∞) {Φ : ℝ → ℝ}
    (hΦ : ContDiff ℝ 1 Φ) {u : W1p mu Omega p} {M : ℝ}
    (hM : ∀ᵐ x ∂mu.restrict Omega, |W1p.value u x| ≤ M) :
    HasWeakFDerivOn mu Omega (fun x => Φ (W1p.value u x))
      fun x => innerSL ℝ (deriv Φ (W1p.value u x) • W1p.gradient u x) := by
  obtain ⟨F, K, hF, hK, hFΦ, -⟩ := hΦ.exists_contDiff_bdd_deriv_eventuallyEq M
  refine ((W1p.hasWeakFDerivOn_comp hp hF hK u).congr_ae ?_).congr_ae_deriv ?_
  · filter_upwards [hM] with x hx using (hFΦ _ hx).eq_of_nhds
  · filter_upwards [hM] with x hx
    rw [(hFΦ _ hx).deriv_eq]

end ChainRule

/-! ### Composition with a function that is `C¹` near the range -/

/-! ### The positive part -/

/-- A `C¹` approximation of the positive part: the primitive of `t ↦ χ(t / δ)`, where `χ` is
`Real.smoothTransition`.  Both `posPartApprox δ` and its derivative vanish on `(−∞, 0]`, which is
what makes the derivative converge to `1_{t > 0}` at every point, `t = 0` included. -/
private noncomputable def posPartApprox (delta t : ℝ) : ℝ :=
  ∫ s in (0 : ℝ)..t, Real.smoothTransition (s / delta)

private theorem continuous_smoothTransition_div (delta : ℝ) :
    Continuous fun s : ℝ => Real.smoothTransition (s / delta) :=
  Real.smoothTransition.continuous.comp (continuous_id.div_const _)

private theorem hasDerivAt_posPartApprox (delta t : ℝ) :
    HasDerivAt (posPartApprox delta) (Real.smoothTransition (t / delta)) t :=
  intervalIntegral.integral_hasDerivAt_right
    ((continuous_smoothTransition_div delta).intervalIntegrable _ _)
    ((continuous_smoothTransition_div delta).stronglyMeasurableAtFilter _ _)
    (continuous_smoothTransition_div delta).continuousAt

private theorem deriv_posPartApprox (delta : ℝ) :
    deriv (posPartApprox delta) = fun t => Real.smoothTransition (t / delta) :=
  funext fun t => (hasDerivAt_posPartApprox delta t).deriv

private theorem contDiff_posPartApprox (delta : ℝ) : ContDiff ℝ 1 (posPartApprox delta) := by
  rw [contDiff_one_iff_deriv, deriv_posPartApprox]
  exact ⟨fun t => (hasDerivAt_posPartApprox delta t).differentiableAt,
    continuous_smoothTransition_div delta⟩

private theorem nnnorm_deriv_posPartApprox_le (delta t : ℝ) :
    ‖deriv (posPartApprox delta) t‖₊ ≤ 1 := by
  rw [deriv_posPartApprox, ← NNReal.coe_le_coe, coe_nnNorm,
    Real.norm_of_nonneg (Real.smoothTransition.nonneg _)]
  simpa using Real.smoothTransition.le_one (t / delta)

private theorem posPartApprox_of_nonpos {delta : ℝ} (hd : 0 < delta) {t : ℝ} (ht : t ≤ 0) :
    posPartApprox delta t = 0 := by
  have hcongr : posPartApprox delta t = ∫ _s in (0 : ℝ)..t, (0 : ℝ) := by
    refine intervalIntegral.integral_congr fun s hs => ?_
    rw [Set.uIcc_of_ge ht] at hs
    refine Real.smoothTransition.zero_of_nonpos ?_
    rw [div_nonpos_iff]
    exact Or.inr ⟨hs.2, hd.le⟩
  rw [hcongr, intervalIntegral.integral_zero]

private theorem posPartApprox_nonneg (delta : ℝ) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ posPartApprox delta t :=
  intervalIntegral.integral_nonneg ht fun _s _ => Real.smoothTransition.nonneg _

private theorem posPartApprox_le (delta : ℝ) {t : ℝ} (ht : 0 ≤ t) : posPartApprox delta t ≤ t := by
  have h : posPartApprox delta t ≤ ∫ _s in (0 : ℝ)..t, (1 : ℝ) :=
    intervalIntegral.integral_mono_on ht
      ((continuous_smoothTransition_div delta).intervalIntegrable _ _)
      (intervalIntegrable_const (μ := volume) (c := (1 : ℝ)))
      fun _s _ => Real.smoothTransition.le_one _
  simpa using h

private theorem abs_posPartApprox_sub_le {delta : ℝ} (hd : 0 < delta) (t : ℝ) :
    |posPartApprox delta t - max t 0| ≤ delta := by
  rcases le_or_gt t 0 with ht | ht
  · rw [posPartApprox_of_nonpos hd ht, max_eq_right ht]
    simpa using hd.le
  · rw [max_eq_left ht.le]
    have h1 : posPartApprox delta t ≤ t := posPartApprox_le delta ht.le
    have h2 : t - delta ≤ posPartApprox delta t := by
      rcases le_or_gt t delta with htd | htd
      · have := posPartApprox_nonneg delta ht.le
        linarith
      · have hsplit : (∫ s in (0 : ℝ)..delta, Real.smoothTransition (s / delta)) +
            (∫ s in (delta : ℝ)..t, Real.smoothTransition (s / delta)) = posPartApprox delta t :=
          intervalIntegral.integral_add_adjacent_intervals
            ((continuous_smoothTransition_div delta).intervalIntegrable _ _)
            ((continuous_smoothTransition_div delta).intervalIntegrable _ _)
        have hone : (∫ s in (delta : ℝ)..t, Real.smoothTransition (s / delta)) =
            ∫ _s in (delta : ℝ)..t, (1 : ℝ) := by
          refine intervalIntegral.integral_congr fun s hs => ?_
          rw [Set.uIcc_of_le htd.le] at hs
          exact Real.smoothTransition.one_of_one_le ((one_le_div hd).2 hs.1)
        have h3 : (∫ s in (delta : ℝ)..t, Real.smoothTransition (s / delta)) = t - delta := by
          rw [hone]; simp
        have h4 : 0 ≤ ∫ s in (0 : ℝ)..delta, Real.smoothTransition (s / delta) :=
          intervalIntegral.integral_nonneg hd.le fun _s _ => Real.smoothTransition.nonneg _
        linarith
    rw [abs_le]
    constructor <;> linarith

private theorem tendsto_deriv_posPartApprox {d : ℕ → ℝ} (hd : ∀ n, 0 < d n)
    (hd0 : Tendsto d atTop (𝓝 0)) (t : ℝ) :
    Tendsto (fun n => deriv (posPartApprox (d n)) t) atTop (𝓝 (if 0 < t then 1 else 0)) := by
  simp only [deriv_posPartApprox]
  rcases le_or_gt t 0 with ht | ht
  · have hzero : (if 0 < t then (1 : ℝ) else 0) = 0 := by simp [not_lt.mpr ht]
    rw [hzero]
    refine tendsto_const_nhds.congr fun n => ?_
    refine (Real.smoothTransition.zero_of_nonpos ?_).symm
    rw [div_nonpos_iff]
    exact Or.inr ⟨ht, (hd n).le⟩
  · have hone : (if 0 < t then (1 : ℝ) else 0) = 1 := by simp [ht]
    rw [hone]
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [hd0.eventually (gt_mem_nhds ht)] with n hn
    exact (Real.smoothTransition.one_of_one_le ((one_le_div (hd n)).2 hn.le)).symm

/-! ### The positive part of a Sobolev function -/

section PosPart

variable [MeasurableSpace E] [BorelSpace E] {mu : Measure E} [mu.IsAddHaarMeasure]
  {Omega : Opens E} {p : ENNReal} [Fact (1 ≤ p)]

/-- The candidate weak gradient of `(u - k)⁺`. -/
private def posPartAboveGradient (k : ℝ) (u : W1p mu Omega p) : E → E :=
  {x | k < W1p.value u x}.indicator ⇑(W1p.gradient u)

private theorem posPartAboveGradient_apply (k : ℝ) (u : W1p mu Omega p) (x : E) :
    posPartAboveGradient k u x =
      (if k < W1p.value u x then (1 : ℝ) else 0) • W1p.gradient u x := by
  by_cases h : k < W1p.value u x <;> simp [posPartAboveGradient, h]

private theorem tendsto_deriv_posPartApprox_sub_smul_gradient (k : ℝ) (u : W1p mu Omega p)
    {d : ℕ → ℝ} (hd : ∀ n, 0 < d n) (hd0 : Tendsto d atTop (𝓝 0)) (x : E) :
    Tendsto (fun n => deriv (posPartApprox (d n)) (W1p.value u x - k) • W1p.gradient u x)
      atTop (𝓝 (posPartAboveGradient k u x)) := by
  rw [posPartAboveGradient_apply]
  simpa only [sub_pos] using
    (tendsto_deriv_posPartApprox hd hd0 (W1p.value u x - k)).smul_const (W1p.gradient u x)

private theorem aestronglyMeasurable_posPartAboveGradient (k : ℝ) (u : W1p mu Omega p) :
    AEStronglyMeasurable (posPartAboveGradient k u) (mu.restrict Omega) := by
  refine aestronglyMeasurable_of_tendsto_ae (u := atTop)
    (f := fun n : ℕ => fun x => deriv (posPartApprox (1 / (n + 1 : ℝ)))
        (W1p.value u x - k) •
      W1p.gradient u x) (fun n => ?_) ?_
  · exact (((contDiff_one_iff_deriv.mp (contDiff_posPartApprox _)).2.comp_aestronglyMeasurable
      ((Lp.aestronglyMeasurable _).sub aestronglyMeasurable_const)).smul
        (Lp.aestronglyMeasurable _))
  · filter_upwards with x
    exact tendsto_deriv_posPartApprox_sub_smul_gradient k u (fun n => by positivity)
      tendsto_one_div_add_atTop_nhds_zero_nat x

private theorem norm_posPartAboveGradient_le (k : ℝ) (u : W1p mu Omega p) (x : E) :
    ‖posPartAboveGradient k u x‖ ≤ ‖W1p.gradient u x‖ := by
  by_cases h : k < W1p.value u x <;> simp [posPartAboveGradient, h]

private theorem memLp_posPartAboveGradient (k : ℝ) (u : W1p mu Omega p) :
    MemLp (posPartAboveGradient k u) p (mu.restrict Omega) :=
  MemLp.of_le (Lp.memLp (W1p.gradient u)) (aestronglyMeasurable_posPartAboveGradient k u)
    (Filter.Eventually.of_forall (norm_posPartAboveGradient_le k u))

variable [FiniteDimensional ℝ E]

/-- The chain rule for the smooth approximation `posPartApprox δ (u - k)` of `(u - k)⁺`. -/
private theorem hasWeakFDerivOn_posPartApprox_comp (hp : p ≠ ∞) (k δ : ℝ)
    (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (fun x => posPartApprox δ (W1p.value u x - k))
      fun x => innerSL ℝ (deriv (posPartApprox δ) (W1p.value u x - k) • W1p.gradient u x) := by
  let F : ℝ → ℝ := fun t => posPartApprox δ (t - k)
  have hderiv (t : ℝ) : deriv F t = deriv (posPartApprox δ) (t - k) := by
    simpa [F, Function.comp_def, deriv_posPartApprox] using
      ((hasDerivAt_posPartApprox δ (t - k)).comp t
        (HasDerivAt.sub_const k (hasDerivAt_id t))).deriv
  have hM : ∀ t, ‖deriv F t‖₊ ≤ 1 := fun t => by
    rw [hderiv]
    exact nnnorm_deriv_posPartApprox_le δ (t - k)
  have hF : ContDiff ℝ 1 F := (contDiff_posPartApprox δ).comp (contDiff_id.sub contDiff_const)
  simpa only [F, hderiv] using W1p.hasWeakFDerivOn_comp hp hF hM u

/-- **For `1 ≤ p < ∞`, truncation above any real level is weakly differentiable**, with
weak gradient `1_{u > k} ∇u`. -/
theorem W1p.hasWeakFDerivOn_posPartAbove (hp : p ≠ ∞) (k : ℝ) (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (fun x => max (W1p.value u x - k) 0)
      fun x => innerSL ℝ ({x | k < W1p.value u x}.indicator (⇑(W1p.gradient u)) x) := by
  set d : ℕ → ℝ := fun n => 1 / (n + 1 : ℝ)
  have hdpos : ∀ n, 0 < d n := fun n => by positivity
  have hd0 : Tendsto d atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  -- local integrability of the limit gradient
  have hgradLoc : ∀ v : E, LocallyIntegrableOn
      (fun x => innerSL ℝ (posPartAboveGradient k u x) v) Omega mu := by
    intro v
    refine locallyIntegrableOn_of_locallyIntegrable_restrict
      (((memLp_posPartAboveGradient k u).const_inner (𝕜 := ℝ) v).locallyIntegrable Fact.out
        |>.congr ?_)
    filter_upwards with x
    simp [real_inner_comm]
  rw [hasWeakFDerivOn_iff_forall_isCompact_closure]
  intro V hVc hVO
  have hVΩ : V ≤ Omega := SetLike.coe_subset_coe.mp (subset_closure.trans hVO)
  have hres : mu.restrict (V : Set E) ≤ mu.restrict (Omega : Set E) :=
    Measure.restrict_mono_set mu (SetLike.coe_subset_coe.mpr hVΩ)
  have hV : mu (V : Set E) ≠ ∞ := ((measure_mono subset_closure).trans_lt hVc.measure_lt_top).ne
  have : IsFiniteMeasure (mu.restrict (V : Set E)) := isFiniteMeasure_restrict.2 hV
  -- the values converge uniformly, hence in `L¹(V)`
  have hconv1 : Tendsto (fun n => ∫⁻ x in (V : Set E),
      ‖posPartApprox (d n) (W1p.value u x - k) - max (W1p.value u x - k) 0‖ₑ ∂mu)
      atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using ENNReal.Tendsto.mul_const (ENNReal.tendsto_ofReal hd0) (Or.inr hV))
      (fun _ => zero_le) fun n => ?_
    rw [← setLIntegral_const]
    refine lintegral_mono fun x => ?_
    rw [← ofReal_norm]
    exact ENNReal.ofReal_le_ofReal
      (by simpa [Real.norm_eq_abs] using abs_posPartApprox_sub_le (hdpos n) _)
  -- the gradients converge by dominated convergence
  have hconv2 := tendsto_lintegral_enorm_smul_sub (ν := mu.restrict V) (M := 1)
    (c := fun n x => deriv (posPartApprox (d n)) (W1p.value u x - k))
    (g := fun _ => W1p.gradient u) (c₀ := fun x => if k < W1p.value u x then 1 else 0)
    (fun n => (contDiff_one_iff_deriv.mp (contDiff_posPartApprox (d n))).2.comp_aestronglyMeasurable
      (((Lp.aestronglyMeasurable _).mono_measure hres).sub aestronglyMeasurable_const))
    ((Lp.aestronglyMeasurable _).mono_measure hres)
    (fun n => .of_forall fun x => nnnorm_deriv_posPartApprox_le _ _)
    (.of_forall fun x => by
      simpa only [sub_pos] using tendsto_deriv_posPartApprox hdpos hd0 (W1p.value u x - k))
    (((Lp.memLp (W1p.gradient u)).mono_measure hres).integrable Fact.out).2.ne (by simp)
  simp only [← posPartAboveGradient_apply] at hconv2
  exact hasWeakFDerivOn_of_tendsto_lintegral_enorm_sub
    ((locallyIntegrableOn_comp_value (lipschitzWith_max_sub_const_zero k) u).mono_set hVΩ)
    (fun v => (hgradLoc v).mono_set hVΩ)
    (fun n => (hasWeakFDerivOn_posPartApprox_comp hp k (d n) u).mono hVΩ) hconv1
    (by simpa only [enorm_innerSL_sub, posPartAboveGradient] using hconv2)

/-- **For `1 ≤ p < ∞`, the positive part of a Sobolev function is weakly differentiable**, with
weak gradient `1_{u > 0} ∇u`. -/
theorem W1p.hasWeakFDerivOn_posPart (hp : p ≠ ∞) (u : W1p mu Omega p) :
    HasWeakFDerivOn mu Omega (fun x => max (W1p.value u x) 0)
      fun x => innerSL ℝ ({x | 0 < W1p.value u x}.indicator (⇑(W1p.gradient u)) x) := by
  simpa using W1p.hasWeakFDerivOn_posPartAbove hp 0 u

end PosPart

end TauCeti
