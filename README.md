# Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D Ginzburg-Landau Superconductors

Lean 4 proofs of 13 core steady-state theorems from the paper with this title by Dave Goel ([doi:10.5281/zenodo.25640501](https://doi.org/10.5281/zenodo.25640501)) — Lemma 2, Theorems 1(a)–(c), 2(a), 3(a), 4(a), 4(b)(i), 4(c)(1), 5(a), and Corollary 2.2 — using explicit classical textbook Sobolev and elliptic PDE hypotheses (zero custom axioms; six statements take `|ψ|² ≤ M_inf_sq` supplied by `lem_maxp`, `thm_master_c` takes the forcing bound `F_max`, `thm_inhom_c_barrier` assumes `ψ` solves `(GL-w)` directly on `D_N`, and `cor_selffield_*` assume a nonzero `L²` test function). Additional supporting lemmas and conditional reductions for the remaining parts of Theorems 1–6 and Corollary 2.1 are also proved in the library; `lean/README.md` and `lean/CLAIM_MAP.tsv` record exact scope and hypotheses.

For a weak steady Ginzburg–Landau superconductor on a bounded connected domain with anisotropic stiffness tensor, bounded magnetic vector potential, inhomogeneous pinning, and insulating or de Gennes Robin cladding, the compared theorems establish the weak Stampacchia maximum principle, universal 3D depairing–Josephson supercurrent ceilings (including the parameter-free corner-safe bound and short-bridge Aslamazov–Larkin torsion ceiling), 3D magnetic-field suppression and self-field eigenvalue stability, sharp-corner ceilings without `C²` regularity, inhomogeneous shifted-eigenvalue and uniaxial anisotropy ceilings, weak screened normal-metal barrier comparison via a self-contained anisotropic Kato diamagnetic inequality, and the 3D multiply connected ring flux-shifted ceiling.

What is in this repository:

- [`lean`](lean/README.md): the Lean 4 proofs. The page there says what is proved, what is assumed, and what is not in Lean.

## Check it

```bash
cd lean
./scripts/check.sh
```

Copyright (C) Dave Goel 2026–now. Licensed under the Apache License 2.0; see `LICENSE`.
