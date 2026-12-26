-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import RegistrySolution

/-!
# Axiom Verification for All 12 Compared Main Theorems

Run `lake env lean PrintAxioms.lean` to verify that every compared theorem depends strictly on
Lean's three standard axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

#print axioms SuperconductorCurrentLaw.thm_master_a_full
#print axioms SuperconductorCurrentLaw.thm_master_b_full
#print axioms SuperconductorCurrentLaw.thm_master_c_full
#print axioms SuperconductorCurrentLaw.thm_magnetic_a
#print axioms SuperconductorCurrentLaw.cor_selffield_mix
#print axioms SuperconductorCurrentLaw.cor_selffield_bloch
#print axioms SuperconductorCurrentLaw.thm_inhom_a_mu_full
#print axioms SuperconductorCurrentLaw.thm_inhom_b_sheet
#print axioms SuperconductorCurrentLaw.thm_inhom_b_wire
#print axioms SuperconductorCurrentLaw.thm_inhom_c_barrier
#print axioms SuperconductorCurrentLaw.thm_ring_a_full
#print axioms SuperconductorCurrentLaw.thm_tdgl_a_genuine
