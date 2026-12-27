# Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D Ginzburg-Landau Superconductors

**Author:** Dave Goel ([ORCID 0009-0008-7568-1943](https://orcid.org/0009-0008-7568-1943))  
**Version:** `v2` (2026-12-27)  
**Permanent record:** https://mathpreprints.org/GVBCD.SFRCS  
**Preprint (Zenodo, v2):** https://doi.org/10.5281/zenodo.25679256  
**All versions (Zenodo):** https://doi.org/10.5281/zenodo.25640501

## Abstract

Classical exact supercurrent ceilings in Ginzburg–Landau (GL) theory cover 1D uniform wires (J_dep = 2/(3√3)), finite-L/ξ 1D bridges, short links (Aslamazov–Larkin I_c R_n), and 1D thin rings. We prove six exact, smoothness-free supercurrent ceilings and voltage/dissipation floors for weak H¹ ∩ L^∞ solutions of 3D nonlinear GL and time-dependent GL (TDGL) equations on bounded Lipschitz domains with separated contacts, inhomogeneity, anisotropy, total field A = A_ext + A_self (κ ∈ (0, ∞)), and 3D vortices. Two weak identities—a gauge-shift identity and a corner-safe harmonic-foliation inequality requiring no boundary smoothness or division by |ψ|—yield: (i) a depairing–Josephson family attaining 1.000000 sharpness in long-wire and zero-field, insulating-wall (Γ_R = ∅), constant-trace short-bridge (homothetic diam Ω ≪ ξ) limits; (ii) a ceiling |I| ≤ (2/(3√3)) A (1 − λ₁^Bloch(A))₊^{3/2} on homogeneous isotropic gauge-periodic conductors plus finite-length collar, capturing bulk H_{c2} and surface/corner sheaths (smooth limit H_{c3}/H_{c2} → Θ₀⁻¹ ≈ 1.695); (iii) a sharp-corner and bottleneck law from conductance G_M; (iv) fixed-stiffness, fixed-A pinning monotonicity, exact sheet/wire anisotropy, and exponential 3D SNS decay; (v) a 3D ring ceiling giving I = 0 at half-integer flux in the 1D thin-ring limit (R ≤ (1/2)ξ, hole-confined flux); and (vi) dynamic TDGL floors (|V̄| ≥ R_n (|Ī| − I_bound)₊ for NSN/Robin; static-A power floors for banks) amid vortices and phase slips. Across six numerical suites (to 45,000 voxels), zero violations occur; 18 cryogenic datasets serve as scale references.

## Lean 4 Verification

Lean source link (when available): https://github.com/david44hello/paper_superconductor_current_law/tree/main/lean

## Contents

- `paper/superconductor_current_law_v2.pdf`: the paper (v2, 27 pages).
- `paper/superconductor_current_law_v2.tex`: its LaTeX source.
- `paper/figure_law.pdf, paper/figure_data.pdf`: the figures.
- `lean/`: the Lean 4 formalization.
- `SHA256SUMS`: checksums of the files.

Earlier versions remain available at their tags.

## License

- The paper (`paper/`): Copyright (C) Dave Goel 2026–now. All rights reserved.
- The Lean 4 files and the documentation of this repository: Copyright (C) Dave Goel 2026–now, and for the files of other public libraries in `lean/` their authors, see `NOTICE`. Apache License, Version 2.0.

<!-- TIMESTAMP_PROOFS_START -->
## Cryptographic Timestamp Proofs

Independent RFC 3161 and OpenTimestamps (Bitcoin blockchain) cryptographic timestamp proofs for each public release:

- **`v1`** — [`timestamps/v1/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_superconductor_current_law/blob/main/timestamps/v1/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v1/SHA256SUMS.txt`](https://github.com/david44hello/paper_superconductor_current_law/blob/main/timestamps/v1/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-25 20:55:22 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981599** (`2026-12-25 21:15:04 UTC`)
- **`v2`** — [`timestamps/v2/TIMESTAMP_PROOF.md`](https://github.com/david44hello/paper_superconductor_current_law/blob/main/timestamps/v2/TIMESTAMP_PROOF.md) | signed manifest [`timestamps/v2/SHA256SUMS.txt`](https://github.com/david44hello/paper_superconductor_current_law/blob/main/timestamps/v2/SHA256SUMS.txt) (3 files: PDF, TeX source, source archive) | RFC 3161 (DigiCert): `2026-12-27 08:15:34 UTC` (verified) | Bitcoin (OpenTimestamps): **Confirmed in Bitcoin block #981815** (`2026-12-27 08:49:48 UTC`)

Each proof certifies its own signed `timestamps/<version>/SHA256SUMS.txt` manifest (distinct from any repository root `SHA256SUMS` file), listing the exact files covered by that release timestamp.

*Verify independently:* drag any `.ots` file together with its certified file onto [opentimestamps.org](https://opentimestamps.org), or verify any `.tsr` file with `openssl ts -verify`.
<!-- TIMESTAMP_PROOFS_END -->
