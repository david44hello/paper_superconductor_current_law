/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Calculus.BumpFunction.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Bump functions with support in a ball

On a real normed space with smooth bump functions, every open ball contains the topological
support of a smooth bump function centred at its centre. This file defines the explicit concentric
bump parameters `TauCeti.ballBump` (`rIn = ρ / 4`, `rOut = ρ / 2`) together with the existential
witness `TauCeti.exists_contDiffBump_tsupport_subset_ball`. Multiplying the identity by such a bump
gives a smooth map into the ball that is the identity near its centre; composing with it turns a map
defined only on a ball into a globally defined map with the same germ at the centre. Conversely, the
rescaled bump `φ (R⁻¹ ·)` of a bump `φ` centred at `0` vanishes off the ball of radius `R φ.rOut`;
the complementary cutoff `1 - φ (R⁻¹ • (· - x₀))` is supported off the open ball of radius
`R φ.rIn` about `x₀`, and bounds on the derivatives of `φ` also bound those of `1 - φ`.

## Main definitions

* `TauCeti.ballBump`: smooth bump parameters centered at `x₀` with `rIn = ρ / 4` and `rOut = ρ / 2`.

A bump function centred at `0` can be dilated by any factor `c > 0`: scaling both radii by `c`
gives the bump function `ξ ↦ φ (c⁻¹ • ξ)`.

## Main results

* `TauCeti.exists_contDiffBump_tsupport_subset_ball`: a bump centred at `c` whose topological
  support lies in the ball of radius `r` around `c`.
* `ContDiffBump.continuousWithinAt_of_mul`: recover continuity at the centre of a bump
  from continuity of its product with a function.
* `TauCeti.exists_contDiff_eventuallyEq_id_forall_mem_ball`: a smooth map into the ball of radius
  `r` about `0` which is the identity near `0`.
* `ContDiff.exists_contDiff_bdd_deriv_eventuallyEq`: a `C¹` function on `ℝ` agrees near `[-M, M]`
  with a `C¹` function of bounded derivative.
* `ContDiffBump.apply_inv_smul_eq_zero_of_le_norm`, `ContDiffBump.ofReal_apply_inv_smul_eq_zero`:
  the rescaled bump `φ (R⁻¹ ·)`, `R > 0`, vanishes off the ball of radius `R φ.rOut`.
* `ContDiffBump.tsupport_one_sub_comp_inv_smul_sub_subset_compl_ball`: the support of the
  complementary cutoff `1 - φ (R⁻¹ • (· - x₀))`.
* `ContDiffBump.norm_iteratedFDeriv_one_sub_le`: bounds on the derivatives of `φ` also bound those
  of `1 - φ`.
* `ContDiffBump.apply_center`: a bump function is `1` at its centre.
* `ContDiffBump.dilate`: the dilation of a bump function centred at `0` by a factor `c > 0`, with
  `ContDiffBump.dilate_apply`: its value at `ξ` is `φ (c⁻¹ • ξ)`.
-/

public section

open Metric Filter Set
open scoped ContDiff NNReal Topology

namespace TauCeti

/-- A `C¹` function `Φ : ℝ → G` agrees near every point of `[-M, M]` with a `C¹` function whose
derivative is bounded, namely its product with a bump function equal to one on a neighbourhood of
`[-M, M]`. The product agrees with `Φ` at `0`. -/
theorem _root_.ContDiff.exists_contDiff_bdd_deriv_eventuallyEq {G : Type*} [NormedAddCommGroup G]
    [NormedSpace ℝ G] {Φ : ℝ → G} (hΦ : ContDiff ℝ 1 Φ) (M : ℝ) :
    ∃ F : ℝ → G, ∃ K : ℝ≥0, ContDiff ℝ 1 F ∧ (∀ t, ‖deriv F t‖₊ ≤ K) ∧
      (∀ t, |t| ≤ M → F =ᶠ[𝓝 t] Φ) ∧ F 0 = Φ 0 := by
  set R := |M| + 1
  let ψ : ContDiffBump (0 : ℝ) := ⟨R, R + 1, by positivity, by linarith⟩
  have hF : ContDiff ℝ 1 fun t => ψ t • Φ t := ψ.contDiff.smul hΦ
  obtain ⟨K, hK⟩ := (hF.continuous_deriv le_rfl).bounded_above_of_compact_support
    (ψ.hasCompactSupport.smul_right (f' := Φ)).deriv
  refine ⟨fun t => ψ t • Φ t, K.toNNReal, hF, fun t => ?_, fun t ht => ?_, ?_⟩
  · rw [← NNReal.coe_le_coe, coe_nnNorm]
    exact (hK t).trans (Real.le_coe_toNNReal K)
  · have ht' : t ∈ ball (0 : ℝ) R := by
      rw [mem_ball, Real.dist_eq, sub_zero]
      linarith [le_abs_self M]
    filter_upwards [isOpen_ball.mem_nhds ht'] with s hs
    rw [ψ.one_of_mem_closedBall (ball_subset_closedBall hs), one_smul]
  · simp only [ψ.one_of_mem_closedBall (mem_closedBall_self ψ.rIn_pos.le), one_smul]

end TauCeti

