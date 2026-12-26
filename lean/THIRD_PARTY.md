# Files from public libraries

This formalization includes code derived from two public Apache-2.0 Lean 4 sources (`LICENSE`). All copyright notices in the source files are preserved, and `NOTICE` in the repository root summarizes them.

| Path | Files | Source |
| --- | --- | --- |
| `SuperconductorCurrentLaw/SobolevSupport/TauCeti/` | 45 | [Tau Ceti](https://github.com/TauCetiProject/TauCeti), as used by [google-deepmind/formal-papers](https://github.com/google-deepmind/formal-papers) at commit `da9b15ab8c97` |
| `SuperconductorCurrentLaw/WeakTime.lean` | 1 | Adapted weak-time Bochner FTC and Hilbert-space energy-identity pattern from Yu Wang ([arXiv:2610.02983v2](https://arxiv.org/abs/2610.02983), Apache-2.0) |

## What the libraries provide

- **`SuperconductorCurrentLaw/SobolevSupport/TauCeti/`** provides distributional weak derivatives, interior mollification, approximate identities, and $W^{1,p}$ Sobolev calculus (`W1p.Basic`, `W1p.ChainRule`, `W1p.LevelSet`, `W1p.Restriction`, `W1p.Zero`). `SuperconductorCurrentLaw/SobolevBridge.lean` bridges these results to `WeakH1R` / `WeakH1C` / `WeakH1LinfR` / `WeakH1LinfC`, proving every bulk Sobolev calculus law (`weakH1LinfC_mul_exists` via polarization, `weakH1LinfR_compC1_exists`, `weakH1R_posPart_exists`, `weakH1R_grad_zero_on_zero`) directly from distributional weak gradients with no custom axioms.
- **`SuperconductorCurrentLaw/WeakTime.lean`** provides the Hilbert-space $H^1(0, T; H)$ weak time-derivative calculus (`HasWeakTimeDeriv`, Bochner fundamental theorem of calculus, absolute continuity, a.e. differentiability, norm-squared energy identity, symmetric-operator energy identity, and scalar FTC) used in the genuine 3D TDGL proofs (`Theorem6_Hilbert.lean`, `Theorem6_TDGL_PartA.lean`, `Theorem6_TDGL_PartB.lean`).

## What was changed

Every file in `SuperconductorCurrentLaw/SobolevSupport/TauCeti/` carries its original copyright header and a provenance/modification comment at the top:

- **Selective extraction.** Only the 45 extracted modules required by `SobolevBridge.lean` are included; unused upstream modules were omitted.
- **Namespace/module re-rooting.** Module imports were re-rooted under `SuperconductorCurrentLaw.SobolevSupport.TauCeti.*` and prefixed with `module` for Lean 4.37.1 compatibility.
- **Mathlib v4.37.1 adjustments.** Minor compatibility updates were applied where Mathlib v4.37.1 signatures differed from v4.37.0.
- **`WeakTime.lean`.** Adapted to Lean 4.37.1 `module` syntax and extended with `HasWeakTimeDeriv.symmOp_energy_identity` and `HasWeakTimeDeriv.scalar_ftc`.

[Mathlib](https://github.com/leanprover-community/mathlib4) v4.37.1 is a Lake dependency; none of its files is copied here.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
