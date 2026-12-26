# Kernel axiom audit

Lean reported dependencies for 42 distinct declarations in 42 mapped rows of CLAIM_MAP.tsv. Rows without a declaration: 0.

The permitted kernel axioms are `propext`, `Classical.choice` and `Quot.sound`. CLAIM_MAP.tsv describes the scope of each statement.

| Lean declaration | CLAIM_MAP.tsv lines | Kernel axioms |
| --- | --- | --- |
| `SuperconductorCurrentLaw.cor_hc2hc3_bulk` | 16 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.cor_hc2hc3_surface` | 17 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.cor_selffield_bloch` | 19 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.cor_selffield_mix` | 18 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.kato_diamagnetic_aniso` | 26 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_cons_invariance` | 4 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_cons_zero` | 3 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_masterA` | 7 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_masterA_const_one` | 6 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_masterB` | 8 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_maxp` | 5 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.lem_parabolic_maxp` | 33 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.provedSobolevCalculus` | 2 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.tdgl_temporal_gauge_weak_deriv` | 36 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thinRing_spectrum_eq` | 30 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_bends_a` | 20 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_bends_b` | 21 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_a_mu_full` | 22 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_b_sheet` | 24 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_b_wire` | 25 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_c_barrier` | 27 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_c_slab_full` | 28 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_inhom_pinning_corollary` | 23 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_magnetic_a` | 13 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_magnetic_b` | 14 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_magnetic_b_closed_current` | 15 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_a_full` | 9 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_b_full` | 10 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_c_full` | 11 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_master_d_periodic` | 12 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_ring_a_full` | 29 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_ring_b_half_flux_destruction` | 32 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_ring_b_thin` | 31 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_tdgl_a_full` | 35 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_tdgl_a_genuine` | 34 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_tdgl_b_full` | 38 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.thm_tdgl_b_genuine` | 37 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_anisotropy_ybco` | 40 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_depairing_exact_attainment` | 39 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_floquet_pointwise` | 41 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_thinRing_half_flux_spectrum` | 42 | `Classical.choice`, `Quot.sound`, `propext` |
| `SuperconductorCurrentLaw.witness_weakTime_harmonic` | 43 | `Classical.choice`, `Quot.sound`, `propext` |
