/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.MeasureTheory.Integral.Lebesgue.DominatedConvergence. Shortened: declarations that are not needed here are left out.
module

public import Mathlib.Analysis.Normed.Operator.NNNorm
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable
public import Mathlib.MeasureTheory.Integral.Lebesgue.DominatedConvergence

/-!
# Consequences of dominated convergence for Lebesgue integrals

This file records a squeeze principle: if `f n ≤ g n + h n` and the integrals of `g n` and
`h n` tend to `0`, so does the integral of `f n`; and the reverse Fatou lemma for integrals over
sets: the integrals of a function of finite integral over measurable sets `s n` have limit
superior at most its integral over `limsup s n`, the set of points lying in infinitely many
`s n`.

Bounded scalar coefficients, or bounded continuous linear maps composed on the left, converging
almost everywhere preserve `L¹` convergence of vector-valued sequences. This lets products pass
to the limit when the coefficient convergence is pointwise and the vector-valued factor converges
only in `L¹`. Scalars converging almost everywhere with eventually bounded distance to their
limit `χ₀` give `∫⁻ edist (χ n • u) (χ₀ • u) → 0` for a fixed `u` with `∫⁻ edist u 0 < ∞`,
for any bounded scalar action on a pseudometric space, with no measurability assumed.
Postcomposition with a Lipschitz map preserves `L¹` convergence as well.

## Main statements

* `TauCeti.tendsto_lintegral_zero_of_le_add`: the integral of a function bounded by the sum of
  two functions with integrals tending to `0` tends to `0`.
* `TauCeti.tendsto_setLIntegral_enorm_add_sub`: `L¹` convergence on a set is preserved by sums.
* `TauCeti.tendsto_lintegral_zero_of_le_enorm_sub_mul_add`: errors bounded by
  `‖c i - c₀‖ₑ ‖g₀‖ₑ + M ‖g i - g₀‖ₑ`, for bounded almost everywhere convergent `c i` and
  `g i → g₀` in `L¹`, have integrals tending to `0`.
* `TauCeti.tendsto_lintegral_enorm_smul_sub`: bounded, almost everywhere convergent scalar
  coefficients preserve `L¹` convergence in any seminormed module.
* `TauCeti.tendsto_lintegral_edist_smul_smul`: if `χ n → χ₀` almost everywhere and
  `dist (χ n) χ₀` is eventually bounded almost everywhere, then
  `∫⁻ edist (χ n • u) (χ₀ • u) → 0` for every `u` with `∫⁻ edist u 0 < ∞`; neither the scalars
  nor `u` need be measurable.
* `TauCeti.tendsto_lintegral_enorm_clm_comp_sub`: the same for compositions with bounded,
  almost everywhere convergent continuous linear maps.
* `LipschitzWith.tendsto_lintegral_enorm_comp_sub`: postcomposition with a Lipschitz map
  preserves `L¹` convergence.
* `TauCeti.limsup_setLIntegral_le`: `limsup ∫⁻_{s n} f ≤ ∫⁻_{limsup s n} f` when the `s n` lie
  in a set over which `f` has finite integral.
* `TauCeti.tendsto_lintegral_filter_limsup_of_dominated_convergence`: dominated convergence of
  `∫⁻ x, F j x ∂μ` to `∫⁻ x, limsup (fun j ↦ F j x) l ∂μ` under almost-everywhere convergence to
  some limit, without requiring a globally named limit function.
-/

public section

namespace TauCeti

open Filter _root_.MeasureTheory Topology
open scoped ENNReal NNReal

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

/-- If eventually `f i ≤ g i + h i` almost everywhere and `g i` is almost everywhere measurable,
and the Lebesgue integrals of `g i` and `h i` tend to `0`, then so do those of `f i`. -/
theorem tendsto_lintegral_zero_of_le_add {ι : Type*} {l : Filter ι} {f g h : ι → α → ℝ≥0∞}
    (hfgh : ∀ᶠ i in l, f i ≤ᵐ[μ] g i + h i) (hg : ∀ᶠ i in l, AEMeasurable (g i) μ)
    (hgt : Tendsto (fun i ↦ ∫⁻ x, g i x ∂μ) l (𝓝 0))
    (hht : Tendsto (fun i ↦ ∫⁻ x, h i x ∂μ) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁻ x, f i x ∂μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    (by simpa using hgt.add hht) (.of_forall fun _ ↦ zero_le) ?_
  filter_upwards [hfgh, hg] with i hi hgi
  rw [← lintegral_add_left' hgi]
  exact lintegral_mono_ae hi

/-- **Errors of products with bounded, almost everywhere convergent coefficients.** Let the
coefficients `c i` be bounded by `M` and converge almost everywhere to `c₀`, and let `g i → g₀` in
`L¹`. If the errors `F i` are bounded by `‖c i - c₀‖ₑ ‖g₀‖ₑ + M ‖g i - g₀‖ₑ`, then their integrals
tend to `0`. This is the common estimate behind products such as `c i • g i` and compositions of
linear maps. -/
theorem tendsto_lintegral_zero_of_le_enorm_sub_mul_add {X Y : Type*} [SeminormedAddCommGroup X]
    [SeminormedAddCommGroup Y] {ν : Measure α} {M : ℝ≥0} {c : ℕ → α → X} {c₀ : α → X}
    {g : ℕ → α → Y} {g₀ : α → Y} {F : ℕ → α → ℝ≥0∞}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν)
    (hg₀ : AEStronglyMeasurable g₀ ν) (hcM : ∀ i, ∀ᵐ x ∂ν, ‖c i x‖₊ ≤ M)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => c i x) atTop (𝓝 (c₀ x)))
    (hg₀int : ∫⁻ x, ‖g₀ x‖ₑ ∂ν ≠ ∞)
    (hgg : Tendsto (fun i => ∫⁻ x, ‖g i x - g₀ x‖ₑ ∂ν) atTop (𝓝 0))
    (hF : ∀ i, ∀ᵐ x ∂ν, F i x ≤ ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ + M * ‖g i x - g₀ x‖ₑ) :
    Tendsto (fun i => ∫⁻ x, F i x ∂ν) atTop (𝓝 0) := by
  have hc₀ : AEStronglyMeasurable c₀ ν := aestronglyMeasurable_of_tendsto_ae atTop hc hlim
  -- the bound passes to the almost everywhere limit
  have hc₀M : ∀ᵐ x ∂ν, ‖c₀ x‖₊ ≤ M := (ae_all_iff.2 hcM).and hlim |>.mono fun x ⟨hx, hx'⟩ =>
    le_of_tendsto' ((continuous_nnNorm.tendsto _).comp hx') hx
  have hmeas (i : ℕ) : AEMeasurable (fun x => ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ) ν :=
    ((hc i).sub hc₀).eNorm.mul hg₀.eNorm
  refine tendsto_lintegral_zero_of_le_add (.of_forall hF) (.of_forall hmeas) ?_
    (by simpa only [lintegral_const_mul' _ _ ENNReal.coe_ne_top, mul_zero] using
      ENNReal.Tendsto.const_mul (a := M) hgg (Or.inr ENNReal.coe_ne_top))
  · simpa using tendsto_lintegral_of_dominated_convergence' (fun x => (M + M) * ‖g₀ x‖ₑ)
      (F := fun i x => ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ) (f := 0) hmeas
      (fun i => (hcM i).and hc₀M |>.mono fun x ⟨hx, hx'⟩ => by
        dsimp only
        gcongr
        exact eNorm_sub_le.trans (add_le_add (eNorm_le_coe.2 hx) (eNorm_le_coe.2 hx')))
      (by rw [lintegral_const_mul' _ _ (by simp)]; exact ENNReal.mul_ne_top (by simp) hg₀int)
      (hlim.mono fun x hx => by
        simpa using ENNReal.Tendsto.mul_const (hx.sub_const (c₀ x)).eNorm (Or.inr eNorm_ne_top))

/-- If bounded coefficients `c i` converge almost everywhere to `c₀` and `g i → g₀` in `L¹`,
then `c i • g i → c₀ • g₀` in `L¹`. The coefficients lie in any seminormed ring `𝕜` and the
functions take values in any seminormed `𝕜`-module with multiplicative norm of scalar
multiplication. -/
theorem tendsto_lintegral_enorm_smul_sub {𝕜 E : Type*} [SeminormedRing 𝕜]
    [SeminormedAddCommGroup E] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    {ν : Measure α} {M : ℝ≥0} {c : ℕ → α → 𝕜} {c₀ : α → 𝕜} {g : ℕ → α → E} {g₀ : α → E}
    (hc : ∀ i, AEStronglyMeasurable (c i) ν)
    (hg₀ : AEStronglyMeasurable g₀ ν) (hcM : ∀ i, ∀ᵐ x ∂ν, ‖c i x‖₊ ≤ M)
    (hlim : ∀ᵐ x ∂ν, Tendsto (fun i => c i x) atTop (𝓝 (c₀ x)))
    (hg₀int : ∫⁻ x, ‖g₀ x‖ₑ ∂ν ≠ ∞)
    (hgg : Tendsto (fun i => ∫⁻ x, ‖g i x - g₀ x‖ₑ ∂ν) atTop (𝓝 0)) :
    Tendsto (fun i => ∫⁻ x, ‖c i x • g i x - c₀ x • g₀ x‖ₑ ∂ν)
      atTop (𝓝 0) := by
  refine tendsto_lintegral_zero_of_le_enorm_sub_mul_add hc hg₀ hcM hlim hg₀int hgg
    fun i => (hcM i).mono fun x hx => ?_
  calc
    ‖c i x • g i x - c₀ x • g₀ x‖ₑ
      = ‖(c i x - c₀ x) • g₀ x + c i x • (g i x - g₀ x)‖ₑ := by
          congr 1
          rw [smul_sub, sub_smul]
          abel
    _ ≤ ‖c i x - c₀ x‖ₑ * ‖g₀ x‖ₑ + M * ‖g i x - g₀ x‖ₑ := ?_
  refine (eNorm_add_le _ _).trans (add_le_add (eNorm_smul _ _).le ?_)
  rw [eNorm_smul]
  gcongr
  exact eNorm_le_coe.2 hx

end TauCeti
