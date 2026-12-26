/-
Copyright (c) 2026 The Tau Ceti contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: The Tau Ceti contributors, Axel Delaval, Zhiyuan Zhang, Leheng Chen
-/
-- Taken from the library TauCeti, as used by https://github.com/google-deepmind/formal-papers.git at da9b15ab8c97, module TauCeti.Analysis.Calculus.BumpFunction.Convolution. Shortened: declarations that are not needed here are left out.
module

public import Mathlib
import SuperconductorCurrentLaw.SobolevSupport.TauCeti.Analysis.Calculus.BumpFunction.Normed
import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.LocallyIntegrable
import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Integral.Bochner.Convergence
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.Lp.CompMeasurePreserving.Equiv
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.Lp.ExtendByZero
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.Lp.Norm
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Function.Lp.Restriction
public import SuperconductorCurrentLaw.SobolevSupport.TauCeti.MeasureTheory.Measure.Restrict

/-!
# Uniform approximation by normalized bumps

Convolution with normalized smooth bumps whose radii tend to zero approximates uniformly
continuous Banach-valued functions uniformly. On a set `s`, uniform continuity on a fixed
thickening of `s` suffices, with no measurability assumption elsewhere. On a compact set,
continuity on a neighbourhood suffices
(`ContDiffBump.tendstoUniformlyOn_normed_convolution_of_continuousOn`).
For uniformly continuous functions, this upgrades the pointwise convergence of Mathlib's
`ContDiffBump.convolution_tendsto_right_of_continuous` to uniform convergence, and allows
simultaneous approximation of the derivatives of a compactly supported smooth function.
For translation-invariant measures, mollifying a locally integrable function gives a smooth one
(`ContDiffBump.contDiff_normed_convolution`).
Normalized-bump convolution also preserves an almost-everywhere bound on a function
(`ContDiffBump.norm_normed_convolution_le`), almost-everywhere membership in a closed convex set
(`ContDiffBump.normed_convolution_mem_of_convex`), and its Lipschitz constant, since it averages
the differences of translates (`ContDiffBump.dist_normed_convolution_le_of_dist_sub_le`).
For `K`-Lipschitz data, the pointwise approximation error is at most `K * ρ.rOut`
(`LipschitzWith.dist_normed_convolution_le`).
The convolution at a point only reads the function on the ball of radius `ρ.rOut` around it
(`ContDiffBump.normed_convolution_eq_of_eqOn`), so it commutes with every available derivative
of a `C^N` function whenever open sets are measurable, with no support or growth condition
(`ContDiffBump.iteratedFDeriv_normed_convolution`).

Integrals against the mollifications of a uniformly continuous function converge, along any filter
of bump indices with radii tending to zero, to the integral against the function
(`ContDiffBump.tendsto_integral_normed_convolution_smul`).

Along an arbitrary filter of bump indices, convolution with normalized bumps also converges
uniformly on a neighbourhood filter of a point of continuity of the function, and averages
`∫ ρ_i (c - t) • g t dt` of an almost-everywhere strongly measurable function `g` tend to `g c`
at every point `c` of continuity (`ContDiffBump.tendsto_integral_normed_sub_smul`). Integrating
a function `H` on a product `X × G` against normalized bumps in the second variable tends to the
integral of `H (·, 0)` when `H` is continuous on `X × ball 0 δ` for some `δ > 0` and, on that
tube, vanishes outside `K × G` for a compact set `K` of finite measure
(`ContDiffBump.tendsto_integral_prod_normed_smul`).

The file also bounds the topological support of `ρ.normed μ ⋆ g` by the Minkowski sum
`closedBall 0 ρ.rOut + tsupport g`, and provides the standard shrinking sequence of bumps
`ContDiffBump.shrinking`, of radii `R / (n + 1)` and `R / (2 * (n + 1))`. These bumps are all
rescalings of the first one (`ContDiffBump.shrinking_apply_eq`), so integrals against their
normalized forms reduce to one kernel (`ContDiffBump.integral_shrinking_normed_smul`).
For a compactly supported function, the entire sequence of convolutions can be supported in
one compact subset of any prescribed neighbourhood of its support
(`HasCompactSupport.exists_shrinking_normed_convolution_tsupport_subset`).
Mollifying a continuous function `h` with `‖h‖ ≤ M` along these bumps approximates it in `L¹` of
any finite measure by smooth functions with `‖ψ‖ ≤ M`, supported in a given closed thickening of
the support of `h` (`Continuous.exists_contDiff_norm_le_lintegral_sub_le`).

## References

* https://github.com/frenzymath/lean-eval-submissions
* https://github.com/frenzymath/PoincareConjecture
-/

public section

open ContinuousLinearMap _root_.MeasureTheory Filter Metric
open scoped Convolution Topology Pointwise NNReal ENNReal ContDiff

namespace ContDiffBump

section Shrinking

variable {X : Type*} {c : X} {R : ℝ}

/-- The bumps of outer radius `R / (n + 1)` and inner radius half of that. Their radii shrink to
zero while the outer radius stays twice the inner one, as Lebesgue differentiation along
normalized bump convolutions requires. -/
noncomputable def shrinking (hR : 0 < R) (n : ℕ) : ContDiffBump c where
  rIn := R / (2 * (n + 1))
  rOut := R / (n + 1)
  rIn_pos := by positivity
  rIn_lt_rOut := div_lt_div_of_pos_left hR (by positivity) (by linarith)

/-- The outer radius of `ContDiffBump.shrinking`. -/
@[simp]
theorem rOut_shrinking (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut = R / (n + 1) :=
  (rfl)

/-- The outer radius of `ContDiffBump.shrinking` is at most `R`. -/
theorem rOut_shrinking_le (hR : 0 < R) (n : ℕ) :
    (shrinking hR n : ContDiffBump c).rOut ≤ R := by
  rw [rOut_shrinking]
  exact div_le_self hR.le (by simp)

/-- The radii of `ContDiffBump.shrinking` tend to zero. -/
theorem tendsto_rOut_shrinking (hR : 0 < R) :
    Tendsto (fun n : ℕ => (shrinking hR n : ContDiffBump c).rOut) atTop (𝓝 0) := by
  simp only [rOut_shrinking]
  exact tendsto_const_nhds.div_atTop (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)

end Shrinking

end ContDiffBump


