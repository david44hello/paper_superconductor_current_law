# Reading guide: SuperconductorCurrentLaw

This guide explains how the Lean 4 formalization of *Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D Ginzburg-Landau Superconductors* (version 1) is organized, what each module proves, which classical textbook PDE inputs enter as explicit hypotheses, and how the verification checks work.

## Note on library comments

The comments above the compared theorems name all hypotheses. All other comments of the library, also those at the head of a file, are short descriptions. They do not always repeat each hypothesis. What is proved is the Lean statement below the comment.

## File structure

- `SuperconductorCurrentLaw/Defs.lean`: all shared definitions used by the compared statements (`Ed`, `E3`, anisotropic quadratic forms `matInnerR`, `matNormSqR`, `matInnerC`, `matNormSqC`, `IsSymmetricElliptic`, concave-quadratic maximizer `phiM`, genuine distributional weak gradients `HasWeakGradR`/`HasWeakGradC` against `C_c^∞(Ω)` test functions, `WeakH1R`/`WeakH1LinfR`/`WeakH1C`/`WeakH1LinfC`, covariant gradients `covGrad`/`covGradShift`, `supercurrent`, `GLDomain`, `GLCoeffs`, `TraceOp`, `ClassicalSobolevCalculus`, `IsWeakGLSolution`, `transportCurrent`, `IsHarmonicPotential`, `conductance`, `lambdaMix`, `muMix`, `IsWeakPeriodicGLSolution`, `lambdaBloch`, `periodicCurrent`, `lambdaNeuShift`, `ringCurrent`, `distInt`, `lpBranchCurrent`, `timeAvg`, `IsWeakTorsion`, `SeparatingSubdomain`, `GLCoeffs.restrict`, `uniaxialMatrix`, `uniaxialMatrixInv`, `tiltedDir`, `IsScreenedBarrier`).
- `SuperconductorCurrentLaw/PhiM.lean`: algebra, monotonicity, and exact analytical bounds for `phiM` (including `1.111`, `0.0884`, `cosh²(x) ≥ (1/4) e^{2x}`, and `3.932` SNS prefactor).
- `SuperconductorCurrentLaw/WeakGrad.lean`: anisotropic Cauchy–Schwarz inequalities, pointwise Master Identity A expansion (`covGradShift_expand`), integration by parts for compactly supported smooth functions, smooth complex multiplier product rule (`HasWeakGradC.mul_contDiff_complex`), and weak-gradient restriction (`HasWeakGradC.restrict`).
- `SuperconductorCurrentLaw/SobolevHelpers.lean` and `SuperconductorCurrentLaw/CalcDerived.lean`: `L²`/integrability helpers and derived `H¹ ∩ L^∞` operations from `ClassicalSobolevCalculus`.
- `SuperconductorCurrentLaw/Lemmas.lean`: Lemma 1 (`lem_cons_zero`, `lem_cons_invariance`), Lemma 2 (`lem_maxp`), and Lemma 3 (`lem_masterA_const_one`, `lem_masterA`).
- `SuperconductorCurrentLaw/LemmaB.lean`: Lemma 4 (`lem_masterB`) via the regularized `δ`-cutoff and Lebesgue Dominated Convergence without `C²` regularity.
- `SuperconductorCurrentLaw/Theorem1.lean` and `SuperconductorCurrentLaw/Theorem1c.lean`: Theorem 1(a) (`thm_master_a`), Theorem 1(b)/(b') (`thm_master_b`, `thm_master_b_paramfree`), and Theorem 1(c) (`thm_master_c`, `thm_master_c_uniform_bridge`).
- `SuperconductorCurrentLaw/Theorem2.lean` and `SuperconductorCurrentLaw/Theorem2b_3.lean`: Theorem 2(a) (`thm_magnetic_a`), Corollaries 2.1–2.2 (`cor_hc2hc3_bulk`, `cor_hc2hc3_surface`, `cor_selffield_mix`, `cor_selffield_bloch`), Theorem 2(b)/(b') (`thm_magnetic_b`, `thm_magnetic_b_closed`, `thm_magnetic_b_closed_current`), Theorem 1(d) (`thm_master_d_periodic`, `thm_master_d_bloch_current`), and Theorem 3(a)/(b) (`thm_bends_a`, `thm_bends_b`).
- `SuperconductorCurrentLaw/Theorem4.lean` and `SuperconductorCurrentLaw/Theorem4c_Barrier.lean`: Theorem 4(a) (`thm_inhom_a_mu`, `thm_inhom_pinning_corollary`), Theorem 4(b) (`thm_inhom_b_sheet`, `thm_inhom_b_wire`, `thm_inhom_b_strict_separation`), self-contained anisotropic regularized Kato diamagnetic inequality (`kato_diamagnetic_aniso`), Theorem 4(c)(1) weak screened barrier comparison (`thm_inhom_c_barrier` via `ε → 0⁺` DCT), and Theorem 4(c)(2) cylindrical SNS decay (`thm_inhom_c_slab`, `thm_inhom_c_slab_full`, `thm_inhom_c_exp`).
- `SuperconductorCurrentLaw/Theorem5.lean`: Theorem 5(a) (`thm_ring_a`) and Theorem 5(b) (`thm_ring_b_thin`, `thm_ring_b_half_flux_destruction`, `thm_ring_b_exact_attainment`, `thm_ring_b_nonreciprocity`).
- `SuperconductorCurrentLaw/Theorem6.lean` and `SuperconductorCurrentLaw/Theorem6_Steps13.lean`: Theorem 6(a) and 6(b) (`tdgl_scalar_potential_cancels`, `tdgl_temporal_gauge_algebra`, `space_time_cauchy_schwarz`, `tdgl_ohmic_potential_identity`, `tdgl_nsn_supercurrent_ceiling`, `tdgl_banks_supercurrent_ceiling`, and end-to-end `thm_tdgl_a_full`, `thm_tdgl_b_full`).
- `SuperconductorCurrentLaw/Witness.lean`: concrete 3D box domain `box3D L W H`, genuine `WeakH1LinfC` depairing Bloch wave `depairingBlochWave`, exact `1.000000` depairing attainment witness (`witness_depairing_exact_attainment`), and concrete YBCO anisotropy separation witness (`witness_anisotropy_ybco`).
- `RegistryChallenge.lean`, `RegistrySolution.lean`, `comparator.json`, `PrintAxioms.lean`, `CLAIM_MAP.tsv`, `formalization.yaml`: statement-comparison and audit interface for the 13 compared steady-state theorems (`lem_maxp`, `thm_master_a`, `thm_master_b`, `thm_master_b_paramfree`, `thm_master_c`, `thm_magnetic_a`, `cor_selffield_mix`, `cor_selffield_bloch`, `thm_bends_a`, `thm_inhom_a_mu`, `thm_inhom_b_sheet`, `thm_inhom_c_barrier`, `thm_ring_a`).

## External mathematical inputs and Mathlib dependencies

All proofs build directly on Lean 4 (`v4.37.1`) and Mathlib (`v4.37.1`), using Mathlib's Bochner integration, Lebesgue Dominated Convergence Theorem, Fundamental Theorem of Calculus, `Lp` spaces, Fréchet derivatives, and real/complex analysis.

Where classical PDE textbook results are not yet available in Mathlib, they enter strictly as explicit typed hypotheses (never custom axioms):

1. **Sobolev trace and calculus rules (O.2):** `TraceOp` (Lipschitz boundary trace, Evans 2010 §5.5 Theorem 1) and `ClassicalSobolevCalculus` (`H¹ ∩ L^∞` product rule, `C¹` chain rule, Stampacchia positive-part truncation and level-set zero-gradient lemmas; Evans 2010 §5.2.3, Gilbarg–Trudinger 2001 Lemmas 7.5–7.7, Kinderlehrer–Stampacchia 2000 Ch. II Lemma A.4). Theorems 2(a), 4(b)(i), 5(a), and Corollary 2.2 do not use `ClassicalSobolevCalculus`.
2. **Elliptic existence, `L^∞` comparison, and mixed Poincaré (O.1, O.3):** weak `M`-harmonic potential `IsHarmonicPotential`, weak torsion function `IsWeakTorsion`, weak screened barrier envelope `IsScreenedBarrier` (Evans 2010 §6.2.1; Gilbarg–Trudinger 2001 Theorems 5.8, 8.1, 8.15), and mixed-boundary Poincaré positivity `λ₁^mix > 0` in `thm_master_c` (Evans 2010 §5.8.1; Ziemer 1989 Corollary 4.5.2).
3. **Additional inputs used only in non-compared library reductions:** Fournais–Helffer Landau/surface inputs (O.5, Corollary 2.1), parabolic modulus bound and tested TDGL identities/shifted lower bounds/energy balance (Theorem 6), collar slice evaluation `hSlice` (Theorem 2(b)/(b')), `SeparatingSubdomain` extensions (Theorem 3(b)), transverse-multiplier invariance (Theorem 4(b)(ii)), slab barrier decay (Theorem 4(c)(2)), and exact thin-ring spectrum (Theorem 5(b)).

Kato's anisotropic regularized diamagnetic inequality (O.6) and the Lebesgue Dominated Convergence / Cauchy–Schwarz steps (O.7) are proved in full inside Lean (`kato_diamagnetic_aniso`, `lem_masterB`, `thm_inhom_c_barrier`, `space_time_cauchy_schwarz`).

## Verification checks

- `./scripts/check.sh` verifies frozen statement checksums, scans all `.lean` files for forbidden constructs, compiles the entire library, and verifies that every declaration in `CLAIM_MAP.tsv` depends only on Lean's three standard axioms.
- `lake comparator` compares every definition and theorem statement in `RegistryChallenge.lean` against `RegistrySolution.lean` and checks exported proof terms with Lean's kernel and the independent checker `nanoda`.
