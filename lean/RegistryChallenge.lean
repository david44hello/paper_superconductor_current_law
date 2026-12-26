-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Function.LpSpace.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
public import Mathlib.Data.Matrix.Basic
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Algebra.Support
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-!
# Core Definitions for 3D Ginzburg–Landau Supercurrent Ceilings and TDGL Floors

This file collects all shared definitions used by the compared main statements
(Lemma 2, Theorems 1–6, Corollaries 2.1(i) and 2.2) of
*Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D
Ginzburg–Landau Superconductors*.

All Sobolev spaces are defined genuinely via distributional weak gradients against
`C_c^∞(Ω)` test functions. The classical Sobolev calculus rules cited in the paper
(Evans 2010 §§5.2, 5.5; Kinderlehrer–Stampacchia 2000 Ch. II Lemma A.4;
Gilbarg–Trudinger 2001 Lemmas 7.5–7.6) are isolated in `TraceOp` and
`ClassicalSobolevCalculus` and passed explicitly as typed hypotheses where used.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Ambient Euclidean Space and Anisotropic Quadratic Forms -/

/-- `d`-dimensional Euclidean space `ℝ^d`. -/
abbrev Ed (d : ℕ) : Type := EuclideanSpace ℝ (Fin d)

/-- Three-dimensional Euclidean space `ℝ^3`. -/
abbrev E3 : Type := Ed 3

/-- Euclidean dot product on `Fin d → ℝ`. -/
def vecDotR {d : ℕ} (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, u i * v i

/-- Real anisotropic inner product `uᵀ M v`. -/
def matInnerR {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℝ) : ℝ :=
  ∑ i : Fin d, ∑ j : Fin d, u i * M i j * v j

/-- Real anisotropic squared norm `|v|_M² = vᵀ M v`. -/
def matNormSqR {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℝ) : ℝ :=
  matInnerR M v v

/-- Complex sesquilinear anisotropic inner product `u* · (M v)` (conjugate-linear in `u`). -/
def matInnerC {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v : Fin d → ℂ) : ℂ :=
  ∑ i : Fin d, ∑ j : Fin d, star (u i) * (M i j : ℂ) * v j

/-- Real anisotropic squared norm `|v|_M² = Re(v* · M v)` for `v ∈ ℂ^d`. -/
def matNormSqC {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (v : Fin d → ℂ) : ℝ :=
  (matInnerC M v v).re

/-- Uniform ellipticity and real symmetry of a stiffness/conductivity tensor `M` (H1). -/
def IsSymmetricElliptic {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (m_min m_max : ℝ) : Prop :=
  (∀ i j : Fin d, M i j = M j i) ∧
  ∀ ξ : Fin d → ℝ, m_min * (∑ i : Fin d, ξ i ^ 2) ≤ matNormSqR M ξ ∧
    matNormSqR M ξ ≤ m_max * (∑ i : Fin d, ξ i ^ 2)

/-! ## 2. Concave-Quadratic Maximizer `Φ_M(a, b)` -/

/-- Pointwise concave-quadratic maximizer `Φ_M(a, b) = sup_{X ∈ [0, M]} (a X - b X²)` (eq. (4)). -/
noncomputable def phiM (M a b : ℝ) : ℝ :=
  if a ≤ 0 then 0
  else if a ≤ 2 * b * M then a ^ 2 / (4 * b)
  else a * M - b * M ^ 2

/-! ## 3. Genuine Distributional Weak Gradients and `H¹(Ω)` Spaces -/

/-- Distributional weak gradient `∇u = g` on an open set `Ω ⊆ ℝ^d` for real-valued `u`. -/
def HasWeakGradR {d : ℕ} (Ω : Set (Ed d)) (u : Ed d → ℝ) (g : Ed d → Fin d → ℝ) : Prop :=
  ∀ (i : Fin d) (φ : Ed d → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, u x * fderiv ℝ φ x (EuclideanSpace.single i 1) =
      - ∫ x in Ω, g x i * φ x

/-- Distributional weak gradient `∇ψ = g` on an open set `Ω ⊆ ℝ^d` for complex-valued `ψ`. -/
def HasWeakGradC {d : ℕ} (Ω : Set (Ed d)) (ψ : Ed d → ℂ) (g : Ed d → Fin d → ℂ) : Prop :=
  ∀ (i : Fin d) (φ : Ed d → ℝ),
    ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ω →
    ∫ x in Ω, ψ x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) =
      - ∫ x in Ω, g x i * (φ x : ℂ)

/-- Real Sobolev function `u ∈ H¹(Ω; ℝ)` bundled with its genuine weak gradient `∇u ∈ L²(Ω; ℝ^d)`. -/
structure WeakH1R {d : ℕ} (Ω : Set (Ed d)) where
  val : Ed d → ℝ
  grad : Ed d → Fin d → ℝ
  memLp_val : MemLp val 2 (volume.restrict Ω)
  memLp_grad : ∀ i : Fin d, MemLp (fun x => grad x i) 2 (volume.restrict Ω)
  hasGrad : HasWeakGradR Ω val grad

/-- Real bounded Sobolev function `u ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)`. -/
structure WeakH1LinfR {d : ℕ} (Ω : Set (Ed d)) extends WeakH1R Ω where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  ae_le : ∀ᵐ x ∂volume.restrict Ω, |val x| ≤ bound

/-- Complex Sobolev function `ψ ∈ H¹(Ω; ℂ)` bundled with its genuine weak gradient `∇ψ ∈ L²(Ω; ℂ^d)`. -/
structure WeakH1C {d : ℕ} (Ω : Set (Ed d)) where
  val : Ed d → ℂ
  grad : Ed d → Fin d → ℂ
  memLp_val : MemLp val 2 (volume.restrict Ω)
  memLp_grad : ∀ i : Fin d, MemLp (fun x => grad x i) 2 (volume.restrict Ω)
  hasGrad : HasWeakGradC Ω val grad

/-- Complex bounded Sobolev function `ψ ∈ H¹(Ω; ℂ) ∩ L^∞(Ω; ℂ)`. -/
structure WeakH1LinfC {d : ℕ} (Ω : Set (Ed d)) extends WeakH1C Ω where
  bound : ℝ
  bound_nonneg : 0 ≤ bound
  ae_le : ∀ᵐ x ∂volume.restrict Ω, ‖val x‖ ≤ bound

/-! ## 4. Covariant Gradient and Supercurrent Density -/

/-- Magnetic covariant gradient `D ψ = (∇ - i A) ψ`. -/
def covGrad {d : ℕ} (A : Ed d → Fin d → ℝ) (ψ : Ed d → ℂ) (g : Ed d → Fin d → ℂ)
    (x : Ed d) (i : Fin d) : ℂ :=
  g x i - Complex.I * (A x i : ℂ) * ψ x

/-- Gauge-shifted covariant gradient `D_ω ψ = (∇ - i (A + ω)) ψ`. -/
def covGradShift {d : ℕ} (A ω : Ed d → Fin d → ℝ) (ψ : Ed d → ℂ) (g : Ed d → Fin d → ℂ)
    (x : Ed d) (i : Fin d) : ℂ :=
  g x i - Complex.I * ((A x i + ω x i : ℝ) : ℂ) * ψ x

/-- Anisotropic supercurrent density `J = Im(ψ* M D ψ)` (H4). -/
def supercurrent {d : ℕ} (M : Ed d → Matrix (Fin d) (Fin d) ℝ) (A : Ed d → Fin d → ℝ)
    (ψ : Ed d → ℂ) (g : Ed d → Fin d → ℂ) (x : Ed d) (i : Fin d) : ℝ :=
  ∑ j : Fin d, M x i j * (star (ψ x) * covGrad A ψ g x j).im

/-! ## 5. Domain Geometry, Material Coefficients, and Classical Sobolev Calculus (O.2) -/

/-- Bounded connected open domain `Ω ⊆ ℝ^d` with boundary measure `surf`,
disjoint contact sets `Γ₀, Γ₁`, insulating set `Γ_N`, and
de Gennes Robin set `Γ_R` with extrapolation length `b ≥ b_min > 0` (§2.1). -/
structure GLDomain (d : ℕ) where
  Ω : Set (Ed d)
  isOpen_Ω : IsOpen Ω
  isBounded_Ω : Bornology.IsBounded Ω
  isConnected_Ω : IsConnected Ω
  vol_ne_top : volume Ω ≠ ⊤
  surf : Measure (Ed d)
  Γ₀ : Set (Ed d)
  Γ₁ : Set (Ed d)
  Γ_N : Set (Ed d)
  Γ_R : Set (Ed d)
  meas_Γ₀ : MeasurableSet Γ₀
  meas_Γ₁ : MeasurableSet Γ₁
  meas_Γ_N : MeasurableSet Γ_N
  meas_Γ_R : MeasurableSet Γ_R
  disj_01 : Disjoint Γ₀ Γ₁
  b : Ed d → ℝ
  b_min : ℝ
  b_min_pos : 0 < b_min
  b_meas : AEStronglyMeasurable b (surf.restrict Γ_R)
  b_ae_ge : ∀ᵐ x ∂surf.restrict Γ_R, b_min ≤ b x

/-- Material coefficients `(M, α, β, A)` satisfying (H1)–(H3) on `Ω`. -/
structure GLCoeffs (d : ℕ) (Ω : Set (Ed d)) where
  M : Ed d → Matrix (Fin d) (Fin d) ℝ
  m_min : ℝ
  m_max : ℝ
  m_min_pos : 0 < m_min
  m_le : m_min ≤ m_max
  M_meas : ∀ i j : Fin d, AEStronglyMeasurable (fun x => M x i j) (volume.restrict Ω)
  M_elliptic : ∀ᵐ x ∂volume.restrict Ω, IsSymmetricElliptic (M x) m_min m_max
  α : Ed d → ℝ
  α_bound : ℝ
  α_bound_nonneg : 0 ≤ α_bound
  α_meas : AEStronglyMeasurable α (volume.restrict Ω)
  α_ae_le : ∀ᵐ x ∂volume.restrict Ω, |α x| ≤ α_bound
  β : Ed d → ℝ
  β_min : ℝ
  β_max : ℝ
  β_min_pos : 0 < β_min
  β_meas : AEStronglyMeasurable β (volume.restrict Ω)
  β_ae_bounds : ∀ᵐ x ∂volume.restrict Ω, β_min ≤ β x ∧ β x ≤ β_max
  A : Ed d → Fin d → ℝ
  A_bound : ℝ
  A_bound_nonneg : 0 ≤ A_bound
  A_meas : ∀ i : Fin d, AEStronglyMeasurable (fun x => A x i) (volume.restrict Ω)
  A_ae_le : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, |A x i| ≤ A_bound

/-- Classical Lipschitz boundary trace operator `H¹(Ω) → L²(∂Ω, surf)` (Evans 2010 §5.5 Theorem 1). -/
structure TraceOp {d : ℕ} (D : GLDomain d) where
  traceC : WeakH1C D.Ω → (Ed d → ℂ)
  traceR : WeakH1R D.Ω → (Ed d → ℝ)
  memLp_traceC : ∀ u : WeakH1C D.Ω, MemLp (traceC u) 2 (D.surf.restrict D.Γ_R)
  memLp_traceR : ∀ u : WeakH1R D.Ω, MemLp (traceR u) 2 (D.surf.restrict D.Γ_R)
  traceC_add : ∀ (u v w : WeakH1C D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = u.val x + v.val x) →
    ∀ᵐ x ∂D.surf, traceC w x = traceC u x + traceC v x
  traceC_smul : ∀ (c : ℂ) (u w : WeakH1C D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = c * u.val x) →
    ∀ᵐ x ∂D.surf, traceC w x = c * traceC u x
  traceR_add : ∀ (u v w : WeakH1R D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = u.val x + v.val x) →
    ∀ᵐ x ∂D.surf, traceR w x = traceR u x + traceR v x
  traceR_smul : ∀ (c : ℝ) (u w : WeakH1R D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = c * u.val x) →
    ∀ᵐ x ∂D.surf, traceR w x = c * traceR u x
  traceR_const : ∀ (c : ℝ) (u : WeakH1R D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, u.val x = c) →
    ∀ᵐ x ∂D.surf, traceR u x = c
  trace_ofReal : ∀ (u : WeakH1R D.Ω) (uc : WeakH1C D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, uc.val x = (u.val x : ℂ)) →
    ∀ᵐ x ∂D.surf, traceC uc x = (traceR u x : ℂ)
  traceC_conj : ∀ (u v : WeakH1C D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, v.val x = star (u.val x)) →
    ∀ᵐ x ∂D.surf, traceC v x = star (traceC u x)
  traceC_re : ∀ (u : WeakH1C D.Ω) (ur : WeakH1R D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, ur.val x = (u.val x).re) →
    ∀ᵐ x ∂D.surf, traceR ur x = (traceC u x).re

/-- Predicate that `u ∈ H¹(Ω; ℂ)` vanishes in trace on `S ⊆ ∂Ω`. -/
def VanishesOnC {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (S : Set (Ed d)) (u : WeakH1C D.Ω) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S, tr.traceC u x = 0

/-- Predicate that `u ∈ H¹(Ω; ℝ)` vanishes in trace on `S ⊆ ∂Ω`. -/
def VanishesOnR {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (S : Set (Ed d)) (u : WeakH1R D.Ω) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S, tr.traceR u x = 0

/-- Predicate that `u ∈ H¹(Ω; ℝ)` has constant trace `c` on `S ⊆ ∂Ω`. -/
def HasConstTraceR {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (S : Set (Ed d)) (u : WeakH1R D.Ω) (c : ℝ) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S, tr.traceR u x = c

/-- Classical Sobolev product rule, `C¹` chain rule, and Stampacchia truncation lemma
(External input O.2: Evans 2010 §§5.2, 5.5; Kinderlehrer–Stampacchia 2000 Ch. II Lemma A.4;
Gilbarg–Trudinger 2001 Lemmas 7.5–7.6). -/
structure ClassicalSobolevCalculus {d : ℕ} (D : GLDomain d) (tr : TraceOp D) where
  /-- Product rule in `H¹(Ω; ℂ) ∩ L^∞(Ω; ℂ)` (Evans §5.2.3; Gilbarg–Trudinger §7.4). -/
  mulCC : ∀ (u v : WeakH1LinfC D.Ω),
    ∃ w : WeakH1LinfC D.Ω,
      (∀ x, w.val x = u.val x * v.val x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, w.grad x i = u.grad x i * v.val x + u.val x * v.grad x i) ∧
      (∀ᵐ x ∂D.surf, tr.traceC w.toWeakH1C x = tr.traceC u.toWeakH1C x * tr.traceC v.toWeakH1C x)
  /-- `C¹` composition chain rule in `H¹(Ω; ℝ) ∩ L^∞(Ω)` (Gilbarg–Trudinger Lemma 7.5). -/
  compC1 : ∀ (u : WeakH1LinfR D.Ω) (f f' : ℝ → ℝ),
    (∀ t ∈ Icc (-u.bound) u.bound, HasDerivAt f (f' t) t) →
    ContinuousOn f' (Icc (-u.bound) u.bound) →
    ∃ w : WeakH1LinfR D.Ω,
      (∀ x, w.val x = f (u.val x)) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, w.grad x i = f' (u.val x) * u.grad x i) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w.toWeakH1R x = f (tr.traceR u.toWeakH1R x))
  /-- Stampacchia positive-part truncation `(u)_+ = max(u, 0)` in `H¹(Ω; ℝ)` (O.2:
  Kinderlehrer–Stampacchia Ch. II Lemma A.4; Gilbarg–Trudinger Lemma 7.6). -/
  posPart : ∀ (u : WeakH1R D.Ω),
    ∃ w : WeakH1R D.Ω,
      (∀ x, w.val x = max (u.val x) 0) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, w.grad x i = if 0 < u.val x then u.grad x i else 0) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w x = max (tr.traceR u x) 0)
  /-- Stampacchia zero-gradient-on-level-set property `∇u = 0` a.e. on `{u = 0}` (O.2:
  Gilbarg–Trudinger Lemma 7.7). -/
  grad_zero_on_zero : ∀ (u : WeakH1R D.Ω) (i : Fin d),
    ∀ᵐ x ∂volume.restrict D.Ω, u.val x = 0 → u.grad x i = 0

/-! ## 6. Weak Steady GL Equation, Transport Current, Harmonic Potential, and Eigenvalues -/

/-- Weak steady Ginzburg–Landau equation (GL-w) on `D` with coefficients `C` (H4). -/
def IsWeakGLSolution {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (tr : TraceOp D) (ψ : WeakH1LinfC D.Ω) : Prop :=
  ∀ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ →
    (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)) +
    (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x ∂D.surf) =
    ∫ x in D.Ω, star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x

/-- Weak transport supercurrent `I_w = ∫_Ω ∇w · J dV` (eq. (6)). -/
noncomputable def transportCurrent {d : ℕ} (Ω : Set (Ed d))
    (M : Ed d → Matrix (Fin d) (Fin d) ℝ) (A : Ed d → Fin d → ℝ)
    (ψ : WeakH1C Ω) (w : WeakH1R Ω) : ℝ :=
  ∫ x in Ω, vecDotR (w.grad x) (supercurrent M A ψ.val ψ.grad x)

/-- Admissible voltage-ramp potential `w ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` with `w|_{Γ₀}=0, w|_{Γ₁}=1`. -/
def IsAdmissiblePotential {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (w : WeakH1LinfR D.Ω) : Prop :=
  HasConstTraceR tr D.Γ₀ w.toWeakH1R 0 ∧ HasConstTraceR tr D.Γ₁ w.toWeakH1R 1

/-- Weak `M`-harmonic normal-state potential `ψ_harm ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` (eq. (3)). -/
def IsHarmonicPotential {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (tr : TraceOp D) (ψh : WeakH1LinfR D.Ω) : Prop :=
  IsAdmissiblePotential tr ψh ∧
  (∀ᵐ x ∂volume.restrict D.Ω, 0 ≤ ψh.val x ∧ ψh.val x ≤ 1) ∧
  ∀ ζ : WeakH1R D.Ω, VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) ζ →
    ∫ x in D.Ω, matInnerR (M x) (ζ.grad x) (ψh.grad x) = 0

/-- Dimensionless geometric conductance `G_M = ∫_Ω |∇ψ_harm|_M² dV`. -/
noncomputable def conductance {d : ℕ} (Ω : Set (Ed d))
    (M : Ed d → Matrix (Fin d) (Fin d) ℝ) (ψh : WeakH1R Ω) : ℝ :=
  ∫ x in Ω, matNormSqR (M x) (ψh.grad x)

/-- Magnetic Schrödinger Rayleigh quotient `(∫_Ω |D φ|_M² + ∫_{Γ_R} b⁻¹ |φ|²) / ∫_Ω |φ|²`. -/
noncomputable def rayleighQuotient {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : Ed d → Fin d → ℝ) (tr : TraceOp D) (φ : WeakH1C D.Ω) : ℝ :=
  ((∫ x in D.Ω, matNormSqC (M x) (covGrad A φ.val φ.grad x)) +
   (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
  (∫ x in D.Ω, ‖φ.val x‖ ^ 2)

/-- Lowest mixed Dirichlet/Neumann/Robin magnetic Schrödinger eigenvalue `λ₁^mix` (§4). -/
noncomputable def lambdaMix {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : Ed d → Fin d → ℝ) (tr : TraceOp D) : ℝ :=
  sInf { r : ℝ | ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧
    0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧ r = rayleighQuotient D M A tr φ }

/-- Shifted mixed magnetic Schrödinger Rayleigh quotient
`(∫_Ω (|D φ|_M² - α |φ|²) + ∫_{Γ_R} b⁻¹ |φ|²) / ∫_Ω |φ|²` (§7, Theorem 4(a)). -/
noncomputable def shiftedRayleighQuotient {d : ℕ} (D : GLDomain d)
    (M : Ed d → Matrix (Fin d) (Fin d) ℝ) (A : Ed d → Fin d → ℝ) (α : Ed d → ℝ)
    (tr : TraceOp D) (φ : WeakH1C D.Ω) : ℝ :=
  ((∫ x in D.Ω, (matNormSqC (M x) (covGrad A φ.val φ.grad x) - α x * ‖φ.val x‖ ^ 2)) +
   (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
  (∫ x in D.Ω, ‖φ.val x‖ ^ 2)

/-- Lowest shifted magnetic Schrödinger eigenvalue `μ₁^mix` (Theorem 4(a)). -/
noncomputable def muMix {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : Ed d → Fin d → ℝ) (α : Ed d → ℝ) (tr : TraceOp D) : ℝ :=
  sInf { r : ℝ | ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧
    0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧ r = shiftedRayleighQuotient D M A α tr φ }

/-! ## 7. Gauge-Periodic Cylinders (Theorems 2 & 4(b)), Rings (Theorem 5), and TDGL (Theorem 6) -/

/-- Weak gauge-periodic GL space `H¹_{per,χ₀}(Ω)` on a cylindrical conductor `Ω = (0,L) × Σ`
(Theorem 2(a) & Theorem 4(b)), given as a predicate `IsPer : WeakH1C Ω → Prop` representing
the matching Floquet/gauge-periodic boundary condition `φ(L, ·) = e^{i χ₀} φ(0, ·)`. -/
def IsWeakPeriodicGLSolution {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (tr : TraceOp D) (IsPer : WeakH1C D.Ω → Prop) (ψ : WeakH1LinfC D.Ω) : Prop :=
  IsPer ψ.toWeakH1C ∧
  ∀ φ : WeakH1C D.Ω, IsPer φ →
    (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)) +
    (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x ∂D.surf) =
    ∫ x in D.Ω, star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x

/-- Floquet-minimized magnetic ground eigenvalue `λ₁^Bloch(Ω; A, M)` along direction `e`
(Theorem 2(a), Theorem 4(b)). -/
noncomputable def lambdaBloch {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : Ed d → Fin d → ℝ) (tr : TraceOp D) (IsPer : WeakH1C D.Ω → Prop) (e : Fin d → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℝ) (φ : WeakH1C D.Ω), IsPer φ ∧
    0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧
    r = ((∫ x in D.Ω, matNormSqC (M x) (covGradShift A (fun _ i => k * e i) φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
        (∫ x in D.Ω, ‖φ.val x‖ ^ 2) }

/-- Periodic transport supercurrent `I = (1/L) ∫_Ω (e · J) dV` along direction `e` on length `L`. -/
noncomputable def periodicCurrent {d : ℕ} (Ω : Set (Ed d)) (L : ℝ) (e : Fin d → ℝ)
    (M : Ed d → Matrix (Fin d) (Fin d) ℝ) (A : Ed d → Fin d → ℝ) (ψ : WeakH1C Ω) : ℝ :=
  (1 / L) * ∫ x in Ω, vecDotR e (supercurrent M A ψ.val ψ.grad x)

/-- Shifted Neumann/Robin eigenvalue `λ₁^Neu(Ω; A + ω, M, b)` on a closed ring (`Γ₀=Γ₁=∅`,
Theorem 5(a)), minimized over the magnetic form domain `𝒟(ω) = {φ ∈ H¹ : ω φ ∈ L²}`. -/
noncomputable def lambdaNeuShift {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A ω : Ed d → Fin d → ℝ) (tr : TraceOp D) : ℝ :=
  sInf { r : ℝ | ∃ φ : WeakH1C D.Ω,
    (∀ i : Fin d, MemLp (fun x => (ω x i : ℂ) * φ.val x) 2 (volume.restrict D.Ω)) ∧
    0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧
    r = ((∫ x in D.Ω, matNormSqC (M x) (covGradShift A ω φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf)) /
        (∫ x in D.Ω, ‖φ.val x‖ ^ 2) }

/-- Circulating supercurrent `I = (1 / (2π)) ∫_Ω ω · J dV` on a multiply connected ring (Theorem 5). -/
noncomputable def ringCurrent {d : ℕ} (Ω : Set (Ed d)) (ω : Ed d → Fin d → ℝ)
    (M : Ed d → Matrix (Fin d) (Fin d) ℝ) (A : Ed d → Fin d → ℝ) (ψ : WeakH1C Ω) : ℝ :=
  (1 / (2 * Real.pi)) * ∫ x in Ω, vecDotR (ω x) (supercurrent M A ψ.val ψ.grad x)

/-- Distance to the nearest integer `dist(x, ℤ) = inf_{n ∈ ℤ} |x - n|` (Theorem 5(b)). -/
noncomputable def distInt (x : ℝ) : ℝ :=
  |x - (round x : ℝ)|

/-- Exact 1D thin-ring Little–Parks branch current `I_n = A (1 - v_n²)_+ v_n` with `v_n = (n - f)/R`. -/
noncomputable def lpBranchCurrent (A R f : ℝ) (n : ℤ) : ℝ :=
  let v := ((n : ℝ) - f) / R
  A * max (1 - v ^ 2) 0 * v

/-- Time-average `(1/T) ∫_0^T g(t) dt` over `[0, T]` (Theorem 6). -/
noncomputable def timeAvg (T : ℝ) (g : ℝ → ℝ) : ℝ :=
  (1 / T) * ∫ t in (0 : ℝ)..T, g t

/-! ## 8. Specialized Problem Structures for Theorems 1(c), 3(b), 4(b), and 4(c) -/

/-- Weak torsion function `τ ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)` solving `-∇·(M ∇τ) = 1` in `Ω`,
`τ|_{Γ₀∪Γ₁} = 0`, `n·(M ∇τ)|_{Γ_N} = 0` (Theorem 1(c), O.1 + O.3). -/
def IsWeakTorsion {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (tr : TraceOp D) (τ : WeakH1LinfR D.Ω) (τ_max : ℝ) : Prop :=
  VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) τ.toWeakH1R ∧
  (∀ᵐ x ∂volume.restrict D.Ω, 0 ≤ τ.val x ∧ τ.val x ≤ τ_max) ∧
  ∀ ζ : WeakH1R D.Ω, VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) ζ →
    ∫ x in D.Ω, matInnerR (M x) (ζ.grad x) (τ.grad x) = ∫ x in D.Ω, ζ.val x

/-- Separating bottleneck subdomain `U ⊂ Ω` (Theorem 3(b)): `U` cleanly separates `Γ₀` from `Γ₁`
so that every `φ ∈ V₀(U)` extends by zero to `V₀(Ω)` (preserving the Robin trace on `∂U ∩ Γ_R`),
and every admissible potential `w_U` on `U` extends by `0`/`1` on `Ω₀ ⊔ Ω₁` to an admissible
potential `w` on `Ω` with `∇w = 0` a.e. on `Ω \ U`. -/
structure SeparatingSubdomain {d : ℕ} (D : GLDomain d) (tr : TraceOp D)
    (D_U : GLDomain d) (tr_U : TraceOp D_U) where
  subset_Ω : D_U.Ω ⊆ D.Ω
  subset_ΓR : D_U.Γ_R ⊆ D.Γ_R
  surf_eq : D_U.surf = D.surf
  b_eq : ∀ x, D_U.b x = D.b x
  /-- Zero-extension of `φ ∈ V₀(U)` to `V₀(Ω)` (Step 2 of Theorem 3(b)). -/
  extZero : ∀ φ : WeakH1C D_U.Ω, VanishesOnC tr_U (D_U.Γ₀ ∪ D_U.Γ₁) φ →
    ∃ φ_ext : WeakH1C D.Ω,
      VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ_ext ∧
      (∀ᵐ x ∂volume.restrict D_U.Ω, φ_ext.val x = φ.val x ∧ ∀ i, φ_ext.grad x i = φ.grad x i) ∧
      (∀ᵐ x ∂volume.restrict (D.Ω \ D_U.Ω), φ_ext.val x = 0 ∧ ∀ i, φ_ext.grad x i = 0) ∧
      (∀ᵐ x ∂D.surf.restrict D_U.Γ_R, tr.traceC φ_ext x = tr_U.traceC φ x) ∧
      (∀ᵐ x ∂D.surf.restrict (D.Γ_R \ D_U.Γ_R), tr.traceC φ_ext x = 0)
  /-- `0`/`1`-extension of any admissible `w_U` on `U` to an admissible `w` on `Ω` (Step 3). -/
  extPot : ∀ w_U : WeakH1LinfR D_U.Ω, IsAdmissiblePotential tr_U w_U →
    ∃ w_ext : WeakH1LinfR D.Ω,
      IsAdmissiblePotential tr w_ext ∧
      (∀ᵐ x ∂volume.restrict D_U.Ω, ∀ i, w_ext.grad x i = w_U.grad x i) ∧
      (∀ᵐ x ∂volume.restrict (D.Ω \ D_U.Ω), ∀ i, w_ext.grad x i = 0)

/-- Restrict a `GLCoeffs` from `Ω` to an open subset `U ⊆ Ω`. -/
def GLCoeffs.restrict {d : ℕ} {U Ω : Set (Ed d)} (hU : U ⊆ Ω) (C : GLCoeffs d Ω) : GLCoeffs d U where
  M := C.M
  m_min := C.m_min
  m_max := C.m_max
  m_min_pos := C.m_min_pos
  m_le := C.m_le
  M_meas := fun i j => (C.M_meas i j).mono_measure (Measure.restrict_mono hU le_rfl)
  M_elliptic := ae_mono (Measure.restrict_mono hU le_rfl) C.M_elliptic
  α := C.α
  α_bound := C.α_bound
  α_bound_nonneg := C.α_bound_nonneg
  α_meas := C.α_meas.mono_measure (Measure.restrict_mono hU le_rfl)
  α_ae_le := ae_mono (Measure.restrict_mono hU le_rfl) C.α_ae_le
  β := C.β
  β_min := C.β_min
  β_max := C.β_max
  β_min_pos := C.β_min_pos
  β_meas := C.β_meas.mono_measure (Measure.restrict_mono hU le_rfl)
  β_ae_bounds := ae_mono (Measure.restrict_mono hU le_rfl) C.β_ae_bounds
  A := C.A
  A_bound := C.A_bound
  A_bound_nonneg := C.A_bound_nonneg
  A_meas := fun i => (C.A_meas i).mono_measure (Measure.restrict_mono hU le_rfl)
  A_ae_le := fun i => ae_mono (Measure.restrict_mono hU le_rfl) (C.A_ae_le i)

/-- Uniaxial anisotropic stiffness matrix `M = diag(1, 1, γ⁻²)` in 3D (Theorem 4(b)). -/
noncomputable def uniaxialMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, γ⁻¹ ^ 2]

/-- Inverse uniaxial stiffness matrix `M⁻¹ = diag(1, 1, γ²)` in 3D (Theorem 4(b)). -/
noncomputable def uniaxialMatrixInv (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, γ ^ 2]

/-- Unit transport direction `e(ϑ) = (cos ϑ, 0, sin ϑ)` at angle `ϑ` to the `ab`-plane (Theorem 4(b)). -/
noncomputable def tiltedDir (ϑ : ℝ) : Fin 3 → ℝ :=
  ![Real.cos ϑ, 0, Real.sin ϑ]

/-- Weak screened barrier envelope `h ∈ H¹(Ω_N; ℝ) ∩ L^∞(Ω_N)` solving
`-∇·(M ∇h) + κ_N² h = 0` in `Ω_N`, `n·(M ∇h) + b⁻¹ h = 0` on `Γ_R`, `h ≥ 0` a.e. (Theorem 4(c), O.1 + O.3). -/
def IsScreenedBarrier {d : ℕ} (D_N : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (tr : TraceOp D_N) (κ_N : ℝ) (h : WeakH1LinfR D_N.Ω) : Prop :=
  (∀ᵐ x ∂volume.restrict D_N.Ω, 0 ≤ h.val x) ∧
  ∀ ζ : WeakH1R D_N.Ω, VanishesOnR tr (D_N.Γ₀ ∪ D_N.Γ₁) ζ →
    (∫ x in D_N.Ω, matInnerR (M x) (ζ.grad x) (h.grad x)) +
    κ_N ^ 2 * (∫ x in D_N.Ω, ζ.val x * h.val x) +
    (∫ x in D_N.Γ_R, (1 / D_N.b x) * tr.traceR ζ x * tr.traceR h.toWeakH1R x ∂D_N.surf) = 0

/-! ## 9. Compared Main Statements (13 Core Steady-State Theorems, Zero Own-Paper Steps) -/

/-- **Lemma 2 (`lem:maxp`)**: Every weak steady GL solution `ψ ∈ H¹(Ω; ℂ) ∩ L^∞(Ω; ℂ)` satisfies
`|ψ(x)|² ≤ M_∞²` a.e. in `Ω`, where `M_∞² ≥ max(0, ess sup_Ω α/β, ess sup_{Γ₀∪Γ₁} |ψ|²)`. -/
theorem lem_maxp {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr) {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hM_bulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hM_bdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq) :
    ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq := by
  sorry

/-- **Theorem 1(a) (`thm:master`, eq. (T1a))**: For every weak steady GL solution `ψ` with
`|ψ|² ≤ M_∞²` a.e. and every admissible `(χ, θ, w)` with `χ² ∇θ = q ∇w` a.e. (`q > 0`),
`|I| ≤ (1 / (2 q)) ∫_Ω Φ_{M_∞²}(χ² (α - λ₁^mix + |∇θ|_M²) + |∇χ|_M², χ² β) dV`. -/
theorem thm_master_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    {q : ℝ} (hq : 0 < q)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  sorry

/-- **Theorem 1(b) (`thm:master`, eq. (T1b))**: For every `λ > 0`,
`|I| ≤ (π M_∞² G_M) / (2 λ) + ∫_Ω sin(π ψh) Φ_{M_∞²}(α/(2λ) + (λ/8 - 1/(4λ)) π² |∇ψh|_M², β/(2λ)) dV`. -/
theorem thm_master_b {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    {lam : ℝ} (hlam : 0 < lam) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
    (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * lam) +
    ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
      phiM M_inf_sq
        (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
        (C.β x / (2 * lam)) := by
  sorry

/-- **Theorem 1(b') (`thm:master`, eq. (T1b'))**: Setting `λ = √2` eliminates `|∇ψh|_M²`
identically and yields the parameter-free corner-safe closed-form 3D bound (both exact and
with explicit numerical constants `1.111` and `0.0884`). -/
theorem thm_master_b_paramfree {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (Real.pi / (2 * Real.sqrt 2)) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      (1 / (8 * Real.sqrt 2)) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ((1111 : ℝ) / 1000) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      ((884 : ℝ) / 10000) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
  sorry

/-- **Theorem 1(c) (`thm:master` (c), eq. (T1c))**: Exact Short-Bridge Aslamazov–Larkin Law.
Given `ClassicalSobolevCalculus`, `TraceOp`, a weak GL solution `ψ` with zero vector potential
`C.A = 0` a.e. and zero Robin measure `D.surf.restrict D.Γ_R = 0`, constant-modulus/phase boundary
traces `ρ₀ e^{i φ₀}` on `Γ₀` and `ρ₁ e^{i φ₁}` on `Γ₁` (`0 ≤ ρ₀, ρ₁ ≤ M_inf`), bulk forcing bound
`|α - β |ψ|²| |ψ| ≤ F_max` a.e., weak `M`-harmonic potential `ψh`, weak torsion function `τ`
bounded by `τ_max ≥ 0`, and mixed-boundary Poincaré positivity `0 < lambdaMix` (Evans §5.8.1;
Ziemer Cor. 4.5.2), proves (T1c). -/
theorem thm_master_c {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    (hA0 : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, C.A x i = 0)
    (hΓR : D.surf.restrict D.Γ_R = 0)
    {ρ₀ ρ₁ φ₀ φ₁ M_inf F_max τ_max : ℝ}
    (hρ₀_nn : 0 ≤ ρ₀) (hρ₁_nn : 0 ≤ ρ₁) (hρ₀_le : ρ₀ ≤ M_inf) (hρ₁_le : ρ₁ ≤ M_inf)
    (hM_nn : 0 ≤ M_inf) (hF_nn : 0 ≤ F_max) (hτ_nn : 0 ≤ τ_max)
    (hψ_bdry0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceC ψ.toWeakH1C x = (ρ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
    (hψ_bdry1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceC ψ.toWeakH1C x = (ρ₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hF_ae : ∀ᵐ x ∂volume.restrict D.Ω, |C.α x - C.β x * ‖ψ.val x‖ ^ 2| * ‖ψ.val x‖ ≤ F_max)
    {τ : WeakH1LinfR D.Ω} (hτ : IsWeakTorsion D C.M tr τ τ_max)
    (hPoincare : 0 < lambdaMix D C.M C.A tr) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ρ₀ * ρ₁ * conductance D.Ω C.M ψh.toWeakH1R +
      4 * M_inf * F_max * τ_max * conductance D.Ω C.M ψh.toWeakH1R +
      F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) *
        Real.sqrt ((volume D.Ω).toReal * conductance D.Ω C.M ψh.toWeakH1R) := by
  sorry

/-- **Theorem 2(a) (`thm:magnetic`, eq. (T2a))**: Exact 3D Magnetic-Field Suppression Ceiling.
Given `TraceOp`, a weak periodic GL solution `ψ` for predicate `IsPer` with `C.M = 1`, `C.α = 1`,
`C.β = 1` a.e., `0 < A`, `0 < L`, `(volume D.Ω).toReal = A * L`, and unit direction `e`
(`∑ i, e i ^ 2 = 1`), proves `|I| ≤ (2 / (3√3)) A (max (1 - λ₁^Bloch) 0)^{3/2}` and `I = 0` when
`1 ≤ λ₁^Bloch` (no `ClassicalSobolevCalculus` required). -/
theorem thm_magnetic_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {IsPer : WeakH1C D.Ω → Prop} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr IsPer ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {A L : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hVol : (volume D.Ω).toReal = A * L)
    {e : Fin d → ℝ} (he_unit : ∑ i : Fin d, e i ^ 2 = 1) :
    let lam := lambdaBloch D C.M C.A tr IsPer e
    |periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * (max (1 - lam) 0) ^ ((3 : ℝ) / 2) ∧
    (1 ≤ lam → periodicCurrent D.Ω L e C.M C.A ψ.toWeakH1C = 0) := by
  sorry

/-- **Corollary 2.2 (`cor:selffield`, eq. (T2d), mixed Dirichlet/Neumann/Robin case)**:
Given `TraceOp`, measurable `L^∞`-bounded fields `A_ext` (`|A_ext x i| ≤ A_ext_bd`, `0 ≤ A_ext_bd`)
and `A_self` (`∑ i, A_self x i ^ 2 ≤ c_self ^ 2`, `0 ≤ c_self`), and a nonzero `L²` test function
`φ` vanishing on `Γ₀ ∪ Γ₁` (`hNonempty`), proves
`max (√(λ₁^mix(A_ext)) - c_self) 0 ≤ √(λ₁^mix(A_ext + A_self))` (no `ClassicalSobolevCalculus`). -/
theorem cor_selffield_mix {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {A_ext A_self : Ed d → Fin d → ℝ} {A_ext_bd c_self : ℝ}
    (hAext_bd_nn : 0 ≤ A_ext_bd) (hc_nn : 0 ≤ c_self)
    (hAext_meas : ∀ i, AEStronglyMeasurable (fun x => A_ext x i) (volume.restrict D.Ω))
    (hAext_le : ∀ i, ∀ᵐ x ∂volume.restrict D.Ω, |A_ext x i| ≤ A_ext_bd)
    (hAself_meas : ∀ i, AEStronglyMeasurable (fun x => A_self x i) (volume.restrict D.Ω))
    (hAself_bd : ∀ᵐ x ∂volume.restrict D.Ω, ∑ i : Fin d, A_self x i ^ 2 ≤ c_self ^ 2)
    (hNonempty : ∃ φ : WeakH1C D.Ω, VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ ∧ 0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2) :
    max (Real.sqrt (lambdaMix D (fun _ => 1) A_ext tr) - c_self) 0 ≤
    Real.sqrt (lambdaMix D (fun _ => 1) (fun x i => A_ext x i + A_self x i) tr) := by
  sorry

/-- **Corollary 2.2 (`cor:selffield`, eq. (T2d), Bloch gauge-periodic case)**:
Given `TraceOp`, predicate `IsPer`, direction `e`, measurable `L^∞`-bounded fields `A_ext`
(`|A_ext x i| ≤ A_ext_bd`, `0 ≤ A_ext_bd`) and `A_self` (`∑ i, A_self x i ^ 2 ≤ c_self ^ 2`,
`0 ≤ c_self`), and a nonzero `L²` test function `φ` satisfying `IsPer` (`hNonempty`), proves
`max (√(λ₁^Bloch(A_ext)) - c_self) 0 ≤ √(λ₁^Bloch(A_ext + A_self))` (no `ClassicalSobolevCalculus`). -/
theorem cor_selffield_bloch {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {IsPer : WeakH1C D.Ω → Prop} {e : Fin d → ℝ}
    {A_ext A_self : Ed d → Fin d → ℝ} {A_ext_bd c_self : ℝ}
    (hAext_bd_nn : 0 ≤ A_ext_bd) (hc_nn : 0 ≤ c_self)
    (hAext_meas : ∀ i, AEStronglyMeasurable (fun x => A_ext x i) (volume.restrict D.Ω))
    (hAext_le : ∀ i, ∀ᵐ x ∂volume.restrict D.Ω, |A_ext x i| ≤ A_ext_bd)
    (hAself_meas : ∀ i, AEStronglyMeasurable (fun x => A_self x i) (volume.restrict D.Ω))
    (hAself_bd : ∀ᵐ x ∂volume.restrict D.Ω, ∑ i : Fin d, A_self x i ^ 2 ≤ c_self ^ 2)
    (hNonempty : ∃ φ : WeakH1C D.Ω, IsPer φ ∧ 0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2) :
    max (Real.sqrt (lambdaBloch D (fun _ => 1) A_ext tr IsPer e) - c_self) 0 ≤
    Real.sqrt (lambdaBloch D (fun _ => 1) (fun x i => A_ext x i + A_self x i) tr IsPer e) := by
  sorry

/-- **Theorem 3(a) (`thm:bends` (a))**: Given `ClassicalSobolevCalculus`, `TraceOp`, a weak GL
solution `ψ` with `‖ψ‖² ≤ M_inf_sq` a.e. (`0 ≤ M_inf_sq`), and a weak `M`-harmonic potential `ψh`,
proves `(T1b)` (for every `lam > 0`) and the first (exact-constant) line of `(T1b')` without `C²`
regularity or `∇ψ_harm ∈ L^∞` (the decimal line of `(T1b')` is proved in `thm_master_b_paramfree`). -/
theorem thm_bends_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) :
    (∀ lam : ℝ, 0 < lam →
      |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
        (Real.pi * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R) / (2 * lam) +
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) *
          phiM M_inf_sq
            (C.α x / (2 * lam) + (lam / 8 - 1 / (4 * lam)) * Real.pi ^ 2 * matNormSqR (C.M x) (ψh.grad x))
            (C.β x / (2 * lam))) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      (Real.pi / (2 * Real.sqrt 2)) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      (1 / (8 * Real.sqrt 2)) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
  sorry

/-- **Theorem 4(a), eq. (T4a-1)**: Given `ClassicalSobolevCalculus`, `TraceOp`, a weak GL solution
`ψ` with `‖ψ‖² ≤ M_inf_sq` a.e. (`0 ≤ M_inf_sq`), `χ, θ, w ∈ WeakH1LinfR D.Ω` with `χ = 0` in trace
on `Γ₀ ∪ Γ₁`, `q > 0`, and `χ² ∇θ = q ∇w` a.e., proves the shifted-eigenvalue ceiling (T4a-1) for
`transportCurrent` (which equals `I` when `w` is admissible). -/
theorem thm_inhom_a_mu {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    (hSob : ClassicalSobolevCalculus D tr)
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    {q : ℝ} (hq : 0 < q)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i) :
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (-muMix D C.M C.A C.α tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  sorry

/-- **Theorem 4(b)(i) (`thm:inhom` (b)(i), eq. (T4b))**: Given `TraceOp`, a weak periodic GL
solution `ψ` in 3D for predicate `IsPer`, `1 ≤ γ`, `0 < A`, `0 < L`, `C.M = uniaxialMatrix γ`,
`C.α = 1`, `C.β = 1` a.e., and `(volume D.Ω).toReal = A * L`, proves the uniaxial anisotropic
ceiling (T4b) along `tiltedDir ϑ` (no `ClassicalSobolevCalculus` required). -/
theorem thm_inhom_b_sheet {D : GLDomain 3} {C : GLCoeffs 3 D.Ω}
    {tr : TraceOp D} {IsPer : WeakH1C D.Ω → Prop} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr IsPer ψ)
    {γ ϑ A L : ℝ} (hγ : 1 ≤ γ) (hA : 0 < A) (hL : 0 < L)
    (hM_aniso : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = uniaxialMatrix γ)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hVol : (volume D.Ω).toReal = A * L) :
    let lam := lambdaBloch D C.M C.A tr IsPer (tiltedDir ϑ)
    |periodicCurrent D.Ω L (tiltedDir ϑ) C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * Real.sqrt (Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2) *
        (max (1 - lam) 0) ^ ((3 : ℝ) / 2) := by
  sorry

/-- **Theorem 4(c)(1) (`thm:inhom` (c)(1))**: On a normal-metal barrier `Ω_N` where `α ≤ -κ_N² < 0`
a.e., every weak GL solution `ψ` with `‖ψ‖ ≤ h` on the interfaces `Γ₀ ∪ Γ₁` satisfies
`‖ψ(x)‖ ≤ h(x)` a.e. in `Ω_N`, independent of `A` and vortices! -/
theorem thm_inhom_c_barrier {d : ℕ} {D_N : GLDomain d} {C : GLCoeffs d D_N.Ω} {tr : TraceOp D_N}
    (hSob : ClassicalSobolevCalculus D_N tr)
    {ψ : WeakH1LinfC D_N.Ω} (hψ : IsWeakGLSolution D_N C tr ψ)
    {κ_N : ℝ} (hκ : 0 < κ_N)
    (hα_neg : ∀ᵐ x ∂volume.restrict D_N.Ω, C.α x ≤ -(κ_N ^ 2))
    {h : WeakH1LinfR D_N.Ω} (hh : IsScreenedBarrier D_N C.M tr κ_N h)
    (hbdry : ∀ᵐ x ∂D_N.surf.restrict (D_N.Γ₀ ∪ D_N.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ≤ tr.traceR h.toWeakH1R x) :
    ∀ᵐ x ∂volume.restrict D_N.Ω, ‖ψ.val x‖ ≤ h.val x := by
  sorry

/-- **Theorem 5(a) (`thm:ring` (a), eq. (T5a))**: Given `TraceOp`, a weak GL solution `ψ` on a
domain with `Γ₀ = Γ₁ = ∅` and `‖ψ‖² ≤ M_inf_sq` a.e. (`0 ≤ M_inf_sq`), any vector field `ω ∈ L²`,
sign `s` with `s² = 1`, and `q > 0`, proves the flux-shifted ceiling (T5a) (no
`ClassicalSobolevCalculus` required). -/
theorem thm_ring_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hClosed : D.Γ₀ = ∅ ∧ D.Γ₁ = ∅)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hψ_le : ∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω))
    {s q : ℝ} (hs2 : s ^ 2 = 1) (hq : 0 < q) :
    let ω_sq : Ed d → Fin d → ℝ := fun x i => (s * q) * ω x i
    s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C ≤
    (1 / (4 * Real.pi * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (C.α x - lambdaNeuShift D C.M C.A ω_sq tr + q ^ 2 * matNormSqR (C.M x) (ω x))
        (C.β x) := by
  sorry

end SuperconductorCurrentLaw
