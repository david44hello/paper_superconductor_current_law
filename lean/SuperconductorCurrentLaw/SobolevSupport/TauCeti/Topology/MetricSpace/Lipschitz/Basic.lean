/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Topology.MetricSpace.Lipschitz.Basic. Shortened: declarations that are not needed here are left out.
module

public import Mathlib

/-!
# Basic Lipschitz estimates

This file collects elementary `LipschitzWith` facts and bounded-gauge estimates:

* The shifted positive part `t ↦ max (t - k) 0` is `1`-Lipschitz on the real line.
* The plateau `x ↦ max (min t (ρ - dist x x₀)) 0` is a `1`-Lipschitz function with values in
  `[0, t]`, equal to `t` near `x₀` and vanishing at distance at least `ρ` from `x₀`.
* The pointwise maximum of a nonempty finite family of Lipschitz functions has Lipschitz
  constant at most the maximum of their constants.
* Pointwise infima `x ↦ sInf ((F x) '' S)` of uniformly `K`-Lipschitz families bounded below at
  each point are `K`-Lipschitz.
* A `K`-Lipschitz map with `1 ≤ K` scales the bounded-metric gauge `d / (1 + d)` by at most `K`,
  and a `K`-Lipschitz binary map on a product pseudometric space bounds the output gauge by `K`
  times the sum of the component gauges.
* The positive part `ENNReal.ofReal ∘ h` of a real `K`-Lipschitz function satisfies the extended
  Lipschitz bound `ENNReal.ofReal (h x) ≤ ENNReal.ofReal (h y) + K * edist x y`.
* A function `f : ℝ → ℝ` whose increments have slopes in `[a, b]`, that is, `x ↦ f x - a x` and
  `x ↦ b x - f x` are monotone, is `max (-a) b`-Lipschitz; conversely a `K`-Lipschitz `f` has
  slopes in `[-K, K]`.

## Main results

* `TauCeti.lipschitzWith_iff_of_dist_eq_mul`: the least Lipschitz constant of a distance-scaling map
  on a nontrivial metric space is its scaling factor.

* `TauCeti.lipschitzWith_max_sub_const_zero`: the shifted positive part is `1`-Lipschitz.
* `TauCeti.exists_lipschitzWith_one_plateau`: a `1`-Lipschitz plateau of height `t ≤ 1` about
  a point, vanishing off a ball.
* `TauCeti.lipschitzWith_sInf_image`: pointwise infimum over an index set `S` preserves a uniform
  Lipschitz constant `K` when each slice `(F x) '' S` is bounded below.
* `LipschitzWith.dist_div_one_add_dist_le_mul`: bounded-gauge estimate for a `K`-Lipschitz map
  with `1 ≤ K`.
* `LipschitzWith.dist_div_one_add_dist_prod_le`: bounded-gauge estimate for a `K`-Lipschitz binary
  map `α × β → γ` with `1 ≤ K`.
* `LipschitzWith.ofReal_le_ofReal_add_mul_edist`: the extended Lipschitz bound for the positive
  part of a real Lipschitz function.
* `TauCeti.lipschitzWith_of_monotone_sub_mul`: slopes in `[a, b]` give the Lipschitz constant
  `max (-a) b`.
* `LipschitzWith.monotone_add_mul`, `LipschitzWith.monotone_mul_sub`: a real `K`-Lipschitz
  function `f` makes `x ↦ f x + K x` and `x ↦ K x - f x` monotone.

## References

* H. Federer, *Geometric Measure Theory*, Springer (1969), Section 2.2.7.
-/

public section

open scoped NNReal

namespace TauCeti

/-- The shifted positive part `t ↦ max (t - k) 0` is `1`-Lipschitz on the real line. -/
theorem lipschitzWith_max_sub_const_zero (k : ℝ) :
    LipschitzWith 1 (fun t : ℝ => max (t - k) 0) :=
  LipschitzWith.of_dist_le_mul fun x y => by
    simpa only [NNReal.coe_one, one_mul, Real.dist_eq, sub_sub_sub_cancel_right] using
      abs_max_sub_max_le_abs (x - k) (y - k) 0

end TauCeti

