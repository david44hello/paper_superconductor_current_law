-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.WeakTime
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

/-!
# Core Definitions for 3D Ginzburg–Landau Supercurrent Ceilings and TDGL Floors

This file collects all shared definitions used by the compared main statements
(Lemma 2, Theorems 1–6, Corollaries 2.1(i) and 2.2) of
*Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D
Ginzburg–Landau Superconductors*.

All Sobolev spaces are defined genuinely via distributional weak gradients against
`C_c^∞(Ω)` test functions. The bulk Sobolev calculus rules (`mulCC`, `compC1`,
Stampacchia `posPart`, and `grad_zero_on_zero`) are proved directly in `SobolevBridge.lean`
from `HasWeakGradR` via `TauCeti.W1p`. Only the cited Lipschitz boundary trace operator
(Evans 2010 §5.5 Theorem 1) is passed explicitly via `TraceOp`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology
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
  /-- Multiplicative trace compatibility on `H¹(Ω; ℂ) ∩ L^∞(Ω; ℂ)` (Evans §§5.3, 5.5). -/
  traceC_mul : ∀ (u v w : WeakH1LinfC D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = u.val x * v.val x) →
    ∀ᵐ x ∂D.surf, traceC w.toWeakH1C x = traceC u.toWeakH1C x * traceC v.toWeakH1C x
  /-- Smooth-multiplier trace compatibility on `H¹(Ω; ℂ)` (Evans §§5.3, 5.5). -/
  traceC_mul_contDiff : ∀ (f : Ed d → ℂ), ContDiff ℝ (⊤ : ℕ∞) f →
    ∀ (u w : WeakH1C D.Ω),
      (∀ᵐ x ∂volume.restrict D.Ω, w.val x = f x * u.val x) →
      ∀ᵐ x ∂D.surf, traceC w x = f x * traceC u x
  /-- `C¹`-composition trace compatibility on `H¹(Ω; ℝ) ∩ L^∞(Ω)` (Evans §§5.3, 5.5). -/
  traceR_compC1 : ∀ (u w : WeakH1LinfR D.Ω) (f f' : ℝ → ℝ),
    (∀ t ∈ Icc (-u.bound) u.bound, HasDerivAt f (f' t) t) →
    ContinuousOn f' (Icc (-u.bound) u.bound) →
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = f (u.val x)) →
    ∀ᵐ x ∂D.surf, traceR w.toWeakH1R x = f (traceR u.toWeakH1R x)
  /-- Positive-part trace compatibility on `H¹(Ω; ℝ)` (Evans §§5.3, 5.5). -/
  traceR_posPart : ∀ (u w : WeakH1R D.Ω),
    (∀ᵐ x ∂volume.restrict D.Ω, w.val x = max (u.val x) 0) →
    ∀ᵐ x ∂D.surf, traceR w x = max (traceR u x) 0

/-- Predicate that `u ∈ H¹(Ω; ℂ)` vanishes in trace on `S ⊆ ∂Ω`. -/
def VanishesOnC {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (S : Set (Ed d)) (u : WeakH1C D.Ω) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S, tr.traceC u x = 0

/-- Predicate that `u ∈ H¹(Ω; ℝ)` vanishes in trace on `S ⊆ ∂Ω`. -/
def VanishesOnR {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (S : Set (Ed d)) (u : WeakH1R D.Ω) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S, tr.traceR u x = 0

/-- Predicate that `u ∈ H¹(Ω; ℝ)` has constant trace `c` on `S ⊆ ∂Ω`. -/
def HasConstTraceR {d : ℕ} {D : GLDomain d} (tr : TraceOp D) (S : Set (Ed d)) (u : WeakH1R D.Ω) (c : ℝ) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S, tr.traceR u x = c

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

/-- Concrete magnetic-Floquet gauge-periodic boundary condition
`φ(x + L e) = e^{i χ₀(x)} φ(x)` a.e. on the entrance face `Σ₀` (`H¹_{per,χ₀}(Ω)`),
matching Theorems 2(a) and 4(b) of the paper. -/
def IsFloquetPeriodic {d : ℕ} {D : GLDomain d} (tr : TraceOp D)
    (S₀ : Set (Ed d)) (L : ℝ) (e : Fin d → ℝ) (χ₀ : Ed d → ℝ) (φ : WeakH1C D.Ω) : Prop :=
  ∀ᵐ x ∂D.surf.restrict S₀,
    tr.traceC φ (x + WithLp.toLp 2 (fun i => L * e i)) =
      Complex.exp (Complex.I * (χ₀ x : ℂ)) * tr.traceC φ x

/-- Weak gauge-periodic GL solution in `H¹_{per,χ₀}(Ω)` on a cylindrical conductor
of length `L` along `e` with entrance face `S₀` and transition phase `χ₀`
(Theorems 2(a) and 4(b)). -/
def IsWeakPeriodicGLSolution {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (tr : TraceOp D) (S₀ : Set (Ed d)) (L : ℝ) (e : Fin d → ℝ) (χ₀ : Ed d → ℝ)
    (ψ : WeakH1LinfC D.Ω) : Prop :=
  IsFloquetPeriodic tr S₀ L e χ₀ ψ.toWeakH1C ∧
  ∀ φ : WeakH1C D.Ω, IsFloquetPeriodic tr S₀ L e χ₀ φ →
    (∫ x in D.Ω, matInnerC (C.M x) (covGrad C.A φ.val φ.grad x) (covGrad C.A ψ.val ψ.grad x)) +
    (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x ∂D.surf) =
    ∫ x in D.Ω, star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x

/-- Floquet-minimized magnetic ground eigenvalue `λ₁^Bloch(Ω; A, M)` over `H¹_{per,χ₀}(Ω)`
along direction `e` (Theorem 2(a), Theorem 4(b)). -/
noncomputable def lambdaBloch {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : Ed d → Fin d → ℝ) (tr : TraceOp D) (S₀ : Set (Ed d)) (L : ℝ) (e : Fin d → ℝ)
    (χ₀ : Ed d → ℝ) : ℝ :=
  sInf { r : ℝ | ∃ (k : ℝ) (φ : WeakH1C D.Ω), IsFloquetPeriodic tr S₀ L e χ₀ φ ∧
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

/-! ## 9. Genuine Weak 3D Time-Dependent Ginzburg–Landau (TDGL) System (Theorem 6) -/

/-- Contact boundary condition on `Γ₀ ∪ Γ₁` for Theorem 6(a) (NSN normal-metal Dirichlet
`ψ|_{Γ₀∪Γ₁} = 0` or de Gennes Robin `n·M Dψ + b_c⁻¹ ψ = 0` with `b_c ≥ b_{c,-} > 0`). -/
inductive NSNContactBC {d : ℕ} (D : GLDomain d) where
  | dirichlet
  | robin (b_c : Ed d → ℝ) (b_c_min : ℝ) (b_c_min_pos : 0 < b_c_min)
      (b_c_meas : AEStronglyMeasurable b_c (D.surf.restrict (D.Γ₀ ∪ D.Γ₁)))
      (b_c_ae_ge : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), b_c_min ≤ b_c x)

/-- Admissible test-space membership for NSN contact boundary conditions:
`V₀` for homogeneous Dirichlet contacts, full `H¹(Ω; ℂ)` for Robin contacts. -/
def nsnAdmissible {d : ℕ} {D : GLDomain d} (tr : TraceOp D) :
    NSNContactBC D → WeakH1C D.Ω → Prop
  | .dirichlet, φ => VanishesOnC tr (D.Γ₀ ∪ D.Γ₁) φ
  | .robin _ _ _ _ _, _ => True

/-- Complex contact Robin sesquilinear form `∫_{Γ₀∪Γ₁} b_c⁻¹ φ* ψ dS` (`0` for Dirichlet). -/
noncomputable def nsnContactForm {d : ℕ} (D : GLDomain d) (tr : TraceOp D) :
    NSNContactBC D → WeakH1C D.Ω → WeakH1C D.Ω → ℂ
  | .dirichlet, _, _ => 0
  | .robin b_c _ _ _ _, φ, ψ =>
      ∫ x in D.Γ₀ ∪ D.Γ₁, ((1 / b_c x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ x ∂D.surf

/-- Real contact Robin quadratic form `∫_{Γ₀∪Γ₁} b_c⁻¹ |φ|² dS` (`0` for Dirichlet). -/
noncomputable def nsnContactEnergy {d : ℕ} (D : GLDomain d) (tr : TraceOp D) :
    NSNContactBC D → WeakH1C D.Ω → ℝ
  | .dirichlet, _ => 0
  | .robin b_c _ _ _ _, φ =>
      ∫ x in D.Γ₀ ∪ D.Γ₁, (1 / b_c x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf

/-- Lowest NSN Dirichlet/Robin magnetic Schrödinger eigenvalue `λ₁^NSN(Ω; A, M, b, b_c)` (Theorem 6(a)). -/
noncomputable def lambdaNSN {d : ℕ} (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : Ed d → Fin d → ℝ) (tr : TraceOp D) (bc : NSNContactBC D) : ℝ :=
  sInf { r : ℝ | ∃ φ : WeakH1C D.Ω, nsnAdmissible tr bc φ ∧
    0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2 ∧
    r = ((∫ x in D.Ω, matNormSqC (M x) (covGrad A φ.val φ.grad x)) +
         (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC φ x‖ ^ 2 ∂D.surf) +
         nsnContactEnergy D tr bc φ) /
        (∫ x in D.Ω, ‖φ.val x‖ ^ 2) }

/-- Time-infimum NSN eigenvalue `λ₁^NSN := inf_{t ∈ [0, T]} λ₁^NSN(Ω; A(t), M, b, b_c)`. -/
noncomputable def lambdaNSNInf {d : ℕ} (T : ℝ) (D : GLDomain d) (M : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (A : ℝ → Ed d → Fin d → ℝ) (tr : TraceOp D) (bc : NSNContactBC D) : ℝ :=
  sInf { r : ℝ | ∃ t ∈ Icc (0 : ℝ) T, r = lambdaNSN D M (A t) tr bc }

/-- Infimal NSN supercurrent ceiling `I_bound^NSN` (Theorem 6(a)). -/
noncomputable def tdglNSNBound {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (M_inf_sq lam_nsn : ℝ) (w : WeakH1LinfR D.Ω) : ℝ :=
  sInf { r : ℝ | ∃ q : ℝ, 0 < q ∧
    r = (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq (C.α x - lam_nsn + q ^ 2 * matNormSqR (C.M x) (w.grad x)) (C.β x) }

/-- Normal-current density `J_n = σ E` for symmetric elliptic conductivity tensor `σ`. -/
def normalCurrent {d : ℕ} (σ : Ed d → Matrix (Fin d) (Fin d) ℝ)
    (E : Ed d → Fin d → ℝ) (x : Ed d) (i : Fin d) : ℝ :=
  ∑ j : Fin d, σ x i j * E x j

/-- Total current `I_w(t) = ∫_Ω ∇w · (J_s + J_n) dV` (TDGL-2). -/
noncomputable def tdglTotalCurrent {d : ℕ} (Ω : Set (Ed d))
    (M σ : Ed d → Matrix (Fin d) (Fin d) ℝ) (A E : Ed d → Fin d → ℝ)
    (ψ : WeakH1C Ω) (w : WeakH1R Ω) : ℝ :=
  ∫ x in Ω, vecDotR (w.grad x) (fun i => supercurrent M A ψ.val ψ.grad x i + normalCurrent σ E x i)

/-- Ginzburg–Landau free energy `F_GL[ψ] = ∫_Ω (|Dψ|_M² - α|ψ|² + (β/2)|ψ|⁴) dV + ∫_{Γ_R} b⁻¹ |ψ|² dS`. -/
noncomputable def glFreeEnergy {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (tr : TraceOp D) (ψ : WeakH1LinfC D.Ω) : ℝ :=
  (∫ x in D.Ω, (matNormSqC (C.M x) (covGrad C.A ψ.val ψ.grad x) -
    C.α x * ‖ψ.val x‖ ^ 2 + (C.β x / 2) * (‖ψ.val x‖ ^ 2) ^ 2)) +
  (∫ x in D.Γ_R, (1 / D.b x) * ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ∂D.surf)

/-- Weak form of the 3D gauge-invariant TDGL equation (TDGL-1) at time `t` with contact BC `bc`:
`γ ∫ φ* (∂_t ψ + i Φ_el ψ) + ∫ (Dφ)* · M Dψ + ∫_{Γ_R} b⁻¹ φ* ψ + contactForm = ∫ φ* (α - β |ψ|²) ψ`. -/
def SatisfiesWeakTDGL1At {d : ℕ} (D : GLDomain d) (C : GLCoeffs d D.Ω)
    (tr : TraceOp D) (bc : NSNContactBC D) (γ : ℝ)
    (A : Ed d → Fin d → ℝ) (ψ : WeakH1LinfC D.Ω) (dtψ : Ed d → ℂ) (Φ_el : WeakH1R D.Ω) : Prop :=
  ∀ φ : WeakH1C D.Ω, nsnAdmissible tr bc φ →
    (γ : ℂ) * (∫ x in D.Ω, star (φ.val x) * (dtψ x + Complex.I * (Φ_el.val x : ℂ) * ψ.val x)) +
    (∫ x in D.Ω, matInnerC (C.M x) (covGrad A φ.val φ.grad x) (covGrad A ψ.val ψ.grad x)) +
    (∫ x in D.Γ_R, ((1 / D.b x : ℝ) : ℂ) * star (tr.traceC φ x) * tr.traceC ψ.toWeakH1C x ∂D.surf) +
    nsnContactForm D tr bc φ ψ.toWeakH1C =
    ∫ x in D.Ω, star (φ.val x) * ((C.α x - C.β x * ‖ψ.val x‖ ^ 2 : ℝ) : ℂ) * ψ.val x

/-- Weak charge conservation (TDGL-2) at time `t`: `∫_Ω ∇ζ · (J_s + σ E) dV = 0` for every
`ζ ∈ H¹(Ω; ℝ)` vanishing in trace on `Γ₀ ∪ Γ₁`. -/
def SatisfiesWeakChargeConsAt {d : ℕ} (D : GLDomain d)
    (M σ : Ed d → Matrix (Fin d) (Fin d) ℝ) (tr : TraceOp D)
    (A E : Ed d → Fin d → ℝ) (ψ : WeakH1C D.Ω) : Prop :=
  ∀ ζ : WeakH1R D.Ω, VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) ζ →
    ∫ x in D.Ω, vecDotR (ζ.grad x) (fun i => supercurrent M A ψ.val ψ.grad x i + normalCurrent σ E x i) = 0

/-! ## 10. Real-Hilbert Embeddings and 1D Thin-Ring Spectrum -/

/-- Real-Hilbert embedding `ℂ ≃ ℝ²` preserving Euclidean norm and `Re(z* w)`. -/
def toR2 (z : ℂ) : EuclideanSpace ℝ (Fin 2) :=
  WithLp.toLp 2 ![z.re, z.im]

/-- Real-Hilbert embedding `(Fin d → ℂ) ≃ ℝ^{d × 2}` preserving Euclidean norm and `∑ i Re(u_i* v_i)`. -/
def toRVec {d : ℕ} (v : Fin d → ℂ) : EuclideanSpace ℝ (Fin d × Fin 2) :=
  WithLp.toLp 2 fun p => if p.2 = 0 then (v p.1).re else (v p.1).im

/-- 1D thin-ring Rayleigh quotient on the circle `[0, 2 π R]` with magnetic flux shift `α = f + q`. -/
noncomputable def thinRingRayleigh (R α : ℝ) (u du : ℝ → ℂ) : ℝ :=
  (∫ x in (0 : ℝ)..(2 * Real.pi * R), ‖du x - Complex.I * ((α / R : ℝ) : ℂ) * u x‖ ^ 2) /
  (∫ x in (0 : ℝ)..(2 * Real.pi * R), ‖u x‖ ^ 2)

/-- Exact 1D thin-ring shifted magnetic Schrödinger eigenvalue `λ₁^ring(R; α)` minimized over
nonzero `2 π R`-periodic `C¹` functions on `ℝ`. -/
noncomputable def thinRingLambda (R α : ℝ) : ℝ :=
  sInf { r : ℝ | ∃ u : ℝ → ℂ, ContDiff ℝ 1 u ∧ Function.Periodic u (2 * Real.pi * R) ∧
    0 < (∫ x in (0 : ℝ)..(2 * Real.pi * R), ‖u x‖ ^ 2) ∧
    r = thinRingRayleigh R α u (deriv u) }

end SuperconductorCurrentLaw
