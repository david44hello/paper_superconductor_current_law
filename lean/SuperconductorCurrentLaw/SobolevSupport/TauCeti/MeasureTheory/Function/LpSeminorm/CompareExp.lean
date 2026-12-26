/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.MeasureTheory.Function.LpSeminorm.CompareExp. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Data.ENNReal.Inv

/-!
# Comparison of `Lᵖ` seminorms

On a finite measure space, Mathlib's exponent comparison
`eLpNorm_le_eLpNorm_mul_rpow_measure_univ` bounds the `L¹` seminorm by the `Lᵖ` seminorm (for
`1 ≤ p`) times a finite constant. This file packages that comparison as a convergence statement
both for the `L¹` seminorm and for the Bochner integral `∫ ‖f i‖ ∂μ`, the form in which `L¹`
convergence of a difference `f i = W i - a` is usually consumed.

It also contains the comparison of seminorms of exponents related by `1 / s = r / p` for pointwise
bounds `‖u‖ ≤ ‖f‖ ^ r`, with its consequence that the extremal function `|u| ^ (p - 2) u` of
`u ∈ Lᵖ` lies in the Hölder conjugate space, and Hölder's inequality
`MeasureTheory.MemLp.fun_prod` for a product of functions over a nonempty finset `s` with the
common exponent `p * s.card`.

On an arbitrary measure space, a common bound for the `Lᵖ` seminorm and the essential supremum
also bounds every intermediate `Lᵠ` seminorm (`MeasureTheory.eLpNorm_le_of_exponent_le`).
This comparison is useful for embeddings of real interpolation spaces. A function bounded almost
everywhere and vanishing off a set of finite measure lies in every `Lᵖ`
(`MeasureTheory.memLp_of_norm_le_of_measure_support_ne_top`), and so does the restriction of a
function to a set of finite measure on which it is bounded
(`MeasureTheory.memLp_indicator_of_forall_norm_le`).

## Main declarations

* `TauCeti.eLpNorm_le_eLpNorm_rpow`: if `‖u‖ ≤ ‖f‖ ^ r`, then `‖u‖_s ≤ ‖f‖_p ^ r` when
  `1 / s = r / p`.
* `TauCeti.eLpNorm_le_eLpNorm_rpow_toReal_sub_one`: its form for Hölder conjugate exponents.
* `TauCeti.eLpNorm_le_rpow_inv_mul_eLpNorm_of_eLpNorm_norm_rpow_le`: a bound between seminorms of
  `‖f‖ ^ r` and `‖g‖ ^ r` is a bound between seminorms of `f` and `g` at `r` times the exponents.
* `MeasureTheory.exists_eLpNorm_le_mul_eLpNorm_of_le`: on a finite measure space,
  `‖f‖_p ≤ c ‖f‖_q` for `p ≤ q`, with `c` independent of `f`.
* `MeasureTheory.exists_eLpNorm_le_of_ae_norm_le`: on a set of finite measure, one constant
  bounds the `Lᵖ` seminorms of all functions with a common almost-everywhere norm bound.
* `TauCeti.memLp_fun_prod_of_memLp_mul_card`: a product over a nonempty finset `s` of functions
  in `L^(p * s.card)` lies in `Lᵖ`.
* `TauCeti.MeasureTheory.tendsto_eLpNorm_one_of_tendsto_eLpNorm`: convergence to zero in `Lᵖ`
  for `1 ≤ p` implies convergence to zero in `L¹`.
* `TauCeti.MeasureTheory.tendsto_setLIntegral_enorm_of_tendsto_setLIntegral_ofReal_norm_sq`: on
  sets of bounded measure, convergence to zero of `L²` norms implies that of `L¹` norms.
* `TauCeti.MeasureTheory.tendsto_eLpNorm_of_tendsto_eLpNorm_one`: convergence to zero in `L¹`
  implies convergence to zero in `Lᵖ` for `p ≤ 1`.
* `TauCeti.MeasureTheory.tendsto_integral_norm_of_tendsto_eLpNorm`: if `eLpNorm (f i) p μ → 0`
  for some `1 ≤ p`, then `∫ ‖f i‖ ∂μ → 0`.
* `TauCeti.MeasureTheory.not_tendsto_eLpNorm_sub_of_separated`: a sequence whose terms stay a
  definite `L¹` distance apart has no subsequence converging in `Lᵖ` for any `1 ≤ p`.
* `MeasureTheory.eLpNorm_indicator_le_measure_rpow_mul_eLpNorm_top`: the restriction of `f` to a
  set `s` satisfies `‖1_s f‖_p ≤ μ(s) ^ (1 / p) ‖f‖_{L^∞(s)}`.
* `MeasureTheory.eLpNorm_restrict_le_mul_measure_rpow_of_subset`: Hölder's inequality on a
  subset `V` of `T`, `‖f‖_{L^q(V)} ≤ ‖f‖_{Lᵖ(V)} μ(T) ^ (1 / q - 1 / p)` for `q ≤ p`.
* `MeasureTheory.MemLp.ofReal_rpow_sub_two_smul` and
  `MeasureTheory.MemLp.eLpNorm_ofReal_rpow_sub_two_smul_le`: for Hölder conjugates `p < ∞` and
  `q`, the extremal function `|u| ^ (p - 2) u` of `u ∈ Lᵖ` lies in `L^q`, with seminorm at most
  `‖u‖_p ^ (p - 1)`.
* `MeasureTheory.MemLp.norm_sq` and `MeasureTheory.eLpNorm_norm_sq`: the square of the norm of a
  function in `L^q` lies in `L^{q/2}`, with seminorm the square of its `L^q` seminorm.
-/

public section

open Filter _root_.MeasureTheory
open scoped ENNReal Topology

namespace TauCeti

namespace MeasureTheory

variable {Ω : Type*} [MeasurableSpace Ω]

/-- On a finite measure space, convergence to zero in `Lᵖ` for `1 ≤ p` implies convergence
to zero in `L¹`. No measurability hypothesis or finiteness assumption on `p` is needed. -/
theorem tendsto_eLpNorm_one_of_tendsto_eLpNorm {ι E : Type*} [NormedAddCommGroup E]
    {l : Filter ι} {μ : Measure Ω} [IsFiniteMeasure μ] {f : ι → Ω → E} {p : ℝ≥0∞}
    (hp : 1 ≤ p) (h : Tendsto (fun i => eLpNorm (f i) p μ) l (𝓝 0)) :
    Tendsto (fun i => eLpNorm (f i) 1 μ) l (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ => zero_le)
    fun _ => eLpNorm_le_eLpNorm_mul_rpow_measure_univ_of_pos hp one_pos
  simpa using ENNReal.Tendsto.mul_const h (.inr (ENNReal.rpow_ne_top_of_nonneg
    (ENNReal.one_div_toReal_sub_one_div_toReal_nonneg one_ne_zero hp) (measure_ne_top μ Set.univ)))

end MeasureTheory

end TauCeti

