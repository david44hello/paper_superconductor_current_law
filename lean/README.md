<!-- LIVE-LINKS-START -->
**Checked by two separate proof checkers: Lean 4 and nanoda. Statements compared with Comparator.**

The formalized main theorems are proved, given cited theorems from the literature (listed below; zero custom Lean axioms; scope exceptions listed below).

| Check | What it tells the reader | Result |
| --- | --- | --- |
| Lean 4 | the proofs pass Lean's kernel using only its three standard axioms | passed |
| nanoda | an independent proof checker, run alongside Comparator | passed |
| Comparator | the theorems that are proved are exactly the ones we state | passed |

Blog & proof news: https://mathpreprints.org/u/davegoel/lean/repo/paper_superconductor_current_law/
<!-- LIVE-LINKS-END -->

# Lean 4 formalization: Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D Ginzburg-Landau Superconductors

The paper's link is on the [front page of this repository](https://github.com/david44hello/paper_superconductor_current_law).

Theorem numbers as in version 1 of the paper.

This folder compares **13 core steady-state theorems** from the paper (Lemma 2, Theorems 1(a)–(c), 2(a), 3(a), 4(a), 4(b)(i), 4(c)(1), 5(a), and Corollary 2.2) for weak Ginzburg–Landau (GL) superconductors with bounded vector potential `A ∈ L^∞`. Six statements take `|ψ|² ≤ M_inf_sq` as a hypothesis (supplied by Lemma 2, compared here as `lem_maxp`); `thm_master_c` assumes `|α - β|ψ|²||ψ| ≤ F_max` a.e. (which the paper derives from Lemma 2); `thm_inhom_c_barrier` assumes that `ψ` solves `(GL-w)` directly on the barrier domain `D_N` (the restriction from `Ω` is not part of its statement); and `cor_selffield_mix` / `cor_selffield_bloch` assume a nonzero `L²` test function. The other hypotheses are classical textbook inputs or data of the problem, with no custom Lean axioms declared.

The library also contains **20 additional proved declarations** (not compared in `RegistryChallenge.lean`): supporting Lemmas 1 (without existence of `w`), 3, and 4; conditional reductions for Theorems 1(d) (untwisted periodic), 2(b) and 2(b'), 3(b), 4(a) pinning, 4(b)(ii), 4(c)(2), 5(b), and 6(a)–(b) and Corollary 2.1 (which take additional geometry, subdomain-extension, thin-ring spectrum, or tested TDGL reduction hypotheses); algebraic reductions (`thm_master_c_uniform_bridge`, `thm_inhom_b_strict_separation`, `thm_inhom_c_exp`, thin-ring branch attainment and non-reciprocity formulas); and the 3D Bloch-wave current density calculation on a box (without verifying the GL equation).

## Compared main theorems (`RegistryChallenge.lean`, 13 declarations)

- **Lemma 2** (`lem_maxp`): weak Stampacchia maximum principle `|ψ|² ≤ M_∞²` a.e., given (a).
- **Theorem 1(a)–(c)** (`thm_master_a`, `thm_master_b`, `thm_master_b_paramfree`, `thm_master_c`):
  - `thm_master_a` (T1a): 3D gauge-shift ceiling for `χ = 0` on `Γ₀ ∪ Γ₁` and any `θ, w ∈ H¹ ∩ L^∞` with `χ² ∇θ = q ∇w` (bounding `∫ ∇w · J`, which equals `I` for admissible `w`), given (a) and `|ψ|² ≤ M_∞²` a.e. (supplied by `lem_maxp`). Also covers (T4a-2), which has the same formula as (T1a).
  - `thm_master_b` (T1b) and `thm_master_b_paramfree` (T1b'): harmonic `η`-modulus ceiling and parameter-free corner-safe bound with exact constants `π / (2√2)`, `1 / (8√2)` and explicit upper bounds `1.111`, `0.0884`, given (a), (b), and `|ψ|² ≤ M_∞²` a.e. (supplied by `lem_maxp`).
  - `thm_master_c` (T1c): short-bridge Aslamazov–Larkin torsion ceiling (upper bound) given (a), `A = 0`, zero Robin measure, constant contact traces `ρ_j e^{i φ_j}` (`0 ≤ ρ_j ≤ M_inf`), bulk forcing bound `|α - β|ψ|²||ψ| ≤ F_max` a.e., weak harmonic potential and weak torsion function (b), and mixed-boundary Poincaré positivity `λ₁^mix > 0` (c).
- **Theorem 2(a) and Corollary 2.2** (`thm_magnetic_a`, `cor_selffield_mix`, `cor_selffield_bloch`):
  - `thm_magnetic_a` (T2a): for `M = I`, `α = β = 1` a.e., `Vol = A L`, unit `e`, and any predicate `IsPer` on a bounded connected open set, proves `|I| ≤ (2 / (3√3)) A (1 - λ₁^Bloch)_+^{3/2}` and `I = 0` when `λ₁^Bloch ≥ 1`, using `TraceOp` only (no `ClassicalSobolevCalculus`; flux equality not stated).
  - `cor_selffield_mix` and `cor_selffield_bloch` (T2d): for `M = I`, bounded measurable `A_ext`, and measurable `A_self` with `|A_self| ≤ c_self` a.e., proves `max(√(λ₁(A_ext)) - c_self, 0) ≤ √(λ₁(A_ext + A_self))` in mixed and Bloch settings using `TraceOp` and assuming the test space contains a function with positive `L²` norm (no `ClassicalSobolevCalculus`; `κ` does not appear in Lean).
- **Theorem 3(a)** (`thm_bends_a`): global harmonic-conductance ceilings (T1b) and the first line of (T1b') without `C²` regularity (decimal line in `thm_master_b_paramfree`), given (a), (b), and `|ψ|² ≤ M_∞²` a.e.
- **Theorem 4(a), 4(b)(i), and 4(c)(1)** (`thm_inhom_a_mu`, `thm_inhom_b_sheet`, `thm_inhom_c_barrier`):
  - `thm_inhom_a_mu` (T4a-1): inhomogeneous shifted-eigenvalue ceiling for `∫ ∇w · J` (contact case), given (a) and `|ψ|² ≤ M_∞²` a.e.
  - `thm_inhom_b_sheet` (T4b): in 3D for `M = uniaxialMatrix γ` (`γ ≥ 1`), `α = β = 1` a.e., `Vol = A L`, and any `IsPer`, proves the uniaxial anisotropy ceiling along the single direction `(cos ϑ, 0, sin ϑ)` using `TraceOp` only (no `ClassicalSobolevCalculus`; other azimuths at angle `ϑ`, the `√(e · M e)` form, and sharpness are not stated).
  - `thm_inhom_c_barrier` (Theorem 4(c)(1)): proves `|ψ| ≤ h` a.e. for a weak GL solution `ψ` on the barrier domain `D_N` directly via a self-contained anisotropic Kato diamagnetic inequality and dominated convergence, given (a), (b) (`h ∈ H¹ ∩ L^∞`), `α ≤ -κ_N²` a.e., and `|ψ| ≤ h` in trace on `Γ₀ ∪ Γ₁` of `D_N`.
- **Theorem 5(a)** (`thm_ring_a`): for `Γ₀ = Γ₁ = ∅`, `|ψ|² ≤ M_∞²` as a hypothesis, and any `ω ∈ L²`, proves the flux-shifted ceiling (T5a) for both signs `s = ±1` using `TraceOp` only (if `|ψ|² ≤ M_∞²` is taken from `lem_maxp`, `ClassicalSobolevCalculus` is also needed; existence and uniqueness of the closed `M`-harmonic circulation 1-form are not proved here).

## Cited textbook inputs for the 13 compared theorems (explicit typed hypotheses, no custom Lean axioms)

- (a) `TraceOp` and `ClassicalSobolevCalculus`: `TraceOp` is any pair of maps that is linear, preserves constants, conjugates, and real parts, and lands in `L²` on `Γ_R` (boundedness and agreement with boundary values are not required; the classical Lipschitz boundary trace theorem of Evans & Gariepy 2015 §4.3 Theorem 1 / Ziemer 1989 §4.4 is the intended case, with Evans 2010 §5.5 Theorem 1 for `C¹` boundaries). `ClassicalSobolevCalculus` bundles the `H¹ ∩ L^∞` product rule, `C¹` chain rule, and Stampacchia positive-part truncation and zero-gradient-on-level-set lemmas together with the matching trace rules (Evans 2010 §5.2.3; Gilbarg–Trudinger 2001 Lemmas 7.5–7.7; Kinderlehrer–Stampacchia 2000 Ch. II Lemma A.4).
- (b) Weak elliptic existence and `L^∞` comparison inputs (`IsHarmonicPotential`, `IsWeakTorsion`, `IsScreenedBarrier`; Evans 2010 §6.2.1; Gilbarg–Trudinger 2001 Theorems 5.8, 8.1, 8.15).
- (c) Mixed-boundary Poincaré positivity `λ₁^mix > 0` in `thm_master_c` (Evans 2010 §5.8.1; Ziemer 1989 Corollary 4.5.2).

## Domain conventions and scope exceptions (not compared / not formalized)

- **Domain generality (`GLDomain`):** `Ω` is open, bounded, and connected in arbitrary dimension `d` (`d = 3` in Theorem 4(b)(i)) and is not assumed Lipschitz; `surf` is an arbitrary measure; `Γ₀, Γ₁, Γ_N, Γ_R` are measurable with `Disjoint Γ₀ Γ₁` (closures may meet, either may have measure zero, `Γ_N` and `Γ_R` may overlap each other and the contacts, and the pieces need not cover or lie in `∂Ω`); `b ≥ b_min > 0` a.e. on `Γ_R` (no upper bound on `b` is required); and `Ω` need not be a cylinder in Theorems 2(a)/4(b)(i) or a ring in Theorem 5(a).
- **Not compared (conditional reductions in the library):** Theorems 1(d) (untwisted periodic), 2(b)/(b'), 3(b), 4(a) pinning, 4(b)(ii), 4(c)(2), 5(b), 6(a)–(b), and Corollary 2.1(i)–(ii) carry additional geometry, subdomain-extension, thin-ring spectrum, or tested TDGL hypotheses and are proved in the library without being included in `RegistryChallenge.lean`.
- **Not stated in Lean:** vector potentials `A ∈ H¹ \ L^∞`, the collar-separated and co-foliated examples in Theorem 1(a), the flux equality in Theorem 2(a), the explicit neck formula (T3b) and bottleneck ceilings/cut trace bound in Theorem 3(b), equality and sharpness in Theorems 1(c), 1(d), and 4(b), twisted periodic wires and the finite-wire `L → ∞` limit in Theorem 1(d), the second claim of Corollary 2.1(i), the periodic `μ^Bloch` and reduced-stiffness variants and integrated-ceiling pinning comparison in Theorem 4(a), other azimuths at angle `ϑ` and the `√(e · M e)` form in Theorem 4(b)(i), restriction from `Ω` to `Ω_N` in Theorem 4(c)(1) and outer-to-subslab barrier decay in Theorem 4(c)(2), existence and uniqueness of the closed harmonic circulation 1-form and thin-ring limit in Theorem 5, the weak TDGL PDE derivation, separate `b_c` Robin contact term, `T V̄ ∈ 2πℤ`, `T → ∞`, uniform-flux cylinder, and `R_w ≤ R_n` variants in Theorem 6, and numerical GPU simulations, figures, and tables. (Formula (T4a-2) is identical to (T1a) and is covered by `thm_master_a`.)

The one file with open proofs is `RegistryChallenge.lean`. It states the 13 compared theorems with all shared definitions for an independent check with Comparator. Start with [WHAT_TO_READ.md](WHAT_TO_READ.md). [CLAIM_MAP.tsv](CLAIM_MAP.tsv) has one row for each of the 13 compared theorems and 20 library results, with their main hypotheses.

## How to verify

Install Lean 4 with `elan` and run, in this folder:

```bash
./scripts/check.sh
```

The last line is `PASS Build, source scan and mapped declaration audit.` The script does not build `RegistryChallenge`; Comparator checks that file separately. To inspect the kernel axiom dependencies of the compared theorems, run `lake env lean PrintAxioms.lean`. All proved theorems depend only on Lean's three standard axioms.

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see LICENSE.
