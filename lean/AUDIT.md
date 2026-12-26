# Kernel axiom audit

Lean reported dependencies for 33 distinct declarations in 33 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SuperconductorCurrentLaw.cor_hc2hc3_bulk` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.cor_hc2hc3_surface` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.cor_selffield_bloch` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.cor_selffield_mix` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_cons_invariance` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_cons_zero` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_masterA` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_masterA_const_one` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_masterB` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_maxp` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_bends_a` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_bends_b` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_a_mu` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_b_sheet` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_b_wire` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_c_barrier` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_c_slab_full` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_pinning_corollary` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_magnetic_a` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_magnetic_b` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_magnetic_b_closed_current` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_a` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_b` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_b_paramfree` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_c` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_d_periodic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_ring_a` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_ring_b_half_flux_destruction` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_ring_b_thin` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_tdgl_a_full` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_tdgl_b_full` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_anisotropy_ybco` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_depairing_exact_attainment` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
