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
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Topology.Algebra.Support

/-!
# Core Definitions and Compared Statements for 3D Ginzburg–Landau Supercurrent Ceilings and TDGL Floors

Collects all shared definitions and the 12 compared main theorems (Lemma 2 elliptic and parabolic,
Theorems 1(a)–(c), 2(a), 3(a), 4(a), 4(b)(i)–(ii), 4(c)(1), 5(a), 6(a), and Corollary 2.2) of
*Six Exact Laws Cap Supercurrent and Set Voltage Floors in 3D Ginzburg–Landau Superconductors*.
All Sobolev spaces are defined via distributional weak gradients (`HasWeakGradR`/`HasWeakGradC`)
and distributional weak time derivatives (`HasWeakTimeDeriv`), with concrete magnetic-Floquet
periodicity (`IsFloquetPeriodic`) and zero bulk Sobolev axioms (every bulk Sobolev product,
`C¹` chain, positive-part truncation, and level-set zero-gradient law is proved internally via
`SobolevBridge`). Both the elliptic Stampacchia maximum principle (`lem_maxp`) and the parabolic
Stampacchia maximum principle (`lem_parabolic_maxp`) are proved internally with zero assumed bulk
`M_∞` bounds. Classical textbook inputs passed explicitly as typed hypotheses are: the Lipschitz
boundary trace operator `TraceOp` (Evans–Gariepy 2015 §4.3 Thm 1; Ziemer 1989 §4.4; Evans 2010
§5.5 Thm 1), weak elliptic potential/torsion/barrier existence and `L^∞` comparison
(`IsHarmonicPotential`, `IsWeakTorsion`, `IsScreenedBarrier`; Evans 2010 §6.2.1;
Gilbarg–Trudinger 2001 Thms 5.8, 8.1, 8.15), mixed-boundary Poincaré positivity `hPoincare` in
`thm_master_c_full` (Evans 2010 §5.8.1; Ziemer 1989 Cor. 4.5.2), and a nonzero admissible `L²`
test function in `cor_selffield_mix` / `cor_selffield_bloch`.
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

/-- Pointwise concave-quadratic maximizer `Φ_M(a, b) = sup_{X ∈ [0, M]} (a X - b X²)` (eq. (5)). -/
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

/-- Weak transport supercurrent `I_w = ∫_Ω ∇w · J dV` (eq. (7)). -/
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

/-- Uniaxial anisotropic stiffness matrix `M = diag(1, 1, γ⁻²)` in 3D (Theorem 4(b)). -/
noncomputable def uniaxialMatrix (γ : ℝ) : Matrix (Fin 3) (Fin 3) ℝ :=
  Matrix.diagonal ![1, 1, γ⁻¹ ^ 2]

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


/-! ## 10. Weak Time Derivative, Real-Hilbert Embeddings, and 1D Thin-Ring Spectrum -/

/-- Distributional weak time derivative `∂_t u = du` on `(0, T)` for an `H`-valued trajectory. -/
def HasWeakTimeDeriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℝ) (u du : ℝ → H) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
    ∫ t in Ioo 0 T, deriv φ t • u t = - ∫ t in Ioo 0 T, φ t • du t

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

/-! ## 11. Compared Main Theorems (12 Declarations Covering Lemma 2, Theorems 1–6, and Corollary 2.2) -/

/-- **End-to-End Lemma 2 + Theorem 1(a) (`thm_master_a_full`, eq. (T1a))**:
Inlines `lem_maxp` so `‖ψ‖² ≤ M_inf_sq` is proved rather than assumed. -/
theorem thm_master_a_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hBdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    {q : ℝ} (hq : 0 < q)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (C.α x - lambdaMix D C.M C.A tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  sorry

/-- **End-to-End Lemma 2 + Theorem 1(b)/(b') + Theorem 3(a) (`thm_master_b_full`)**:
Given ONLY a weak GL solution `ψ`, a weak `M`-harmonic normal-state potential `ψh`, and
`M_inf_sq ≥ 0` bounding `α / β` in bulk (`hBulk`) and `|ψ|²` on contacts `Γ₀ ∪ Γ₁` (`hBdry`),
with ZERO bulk Sobolev axioms (`ClassicalSobolevCalculus` proved via `SobolevBridge`) and
ZERO `C²` regularity or assumed bulk `L^∞` bound `hψ_le`:
1. Proves the weak Stampacchia maximum principle `‖ψ(x)‖² ≤ M_inf_sq` a.e. (Lemma 2);
2. Proves the corner-safe 1-parameter harmonic-foliation ceiling `(T1b)` for all `λ > 0`;
3. Proves the parameter-free corner-safe ceiling `(T1b')` with exact constants `π/(2√2)`,
   `1/(8√2)` and explicit upper bounds `1.111`, `0.0884` (Theorem 1(b') & Theorem 3(a)). -/
theorem thm_master_b_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hBdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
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
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ((1111 : ℝ) / 1000) * M_inf_sq * conductance D.Ω C.M ψh.toWeakH1R +
      ((884 : ℝ) / 10000) *
        ∫ x in D.Ω, Real.sin (Real.pi * ψh.val x) * ((max (C.α x) 0) ^ 2 / C.β x) := by
  sorry

/-- **End-to-End Lemma 2 + Theorem 1(c) (`thm_master_c_full`, eq. (T1c))**:
Exact Short-Bridge Aslamazov–Larkin Law with `lem_maxp` inlined: derives the bulk modulus bound
`‖ψ‖ ≤ M_inf` and forcing bound `|α - β |ψ|²| |ψ| ≤ F_max` directly from `hBulk : α / β ≤ M_inf²`
and the pure coefficient bound `hF_coeff`, with ZERO assumed `hF_ae` and ZERO `ClassicalSobolevCalculus`. -/
theorem thm_master_c_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {ψh : WeakH1LinfR D.Ω} (hψh : IsHarmonicPotential D C.M tr ψh)
    (hA0 : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, C.A x i = 0)
    (hΓR : D.surf.restrict D.Γ_R = 0)
    {ρ₀ ρ₁ φ₀ φ₁ M_inf F_max τ_max : ℝ}
    (hρ₀_nn : 0 ≤ ρ₀) (hρ₁_nn : 0 ≤ ρ₁) (hρ₀_le : ρ₀ ≤ M_inf) (hρ₁_le : ρ₁ ≤ M_inf)
    (hM_nn : 0 ≤ M_inf) (hF_nn : 0 ≤ F_max) (hτ_nn : 0 ≤ τ_max)
    (hψ_bdry0 : ∀ᵐ x ∂D.surf.restrict D.Γ₀, tr.traceC ψ.toWeakH1C x = (ρ₀ : ℂ) * Complex.exp (Complex.I * (φ₀ : ℂ)))
    (hψ_bdry1 : ∀ᵐ x ∂D.surf.restrict D.Γ₁, tr.traceC ψ.toWeakH1C x = (ρ₁ : ℂ) * Complex.exp (Complex.I * (φ₁ : ℂ)))
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf ^ 2)
    (hF_coeff : ∀ᵐ x ∂volume.restrict D.Ω, ∀ r : ℝ, 0 ≤ r → r ≤ M_inf → |C.α x - C.β x * r ^ 2| * r ≤ F_max)
    {τ : WeakH1LinfR D.Ω} (hτ : IsWeakTorsion D C.M tr τ τ_max)
    (hPoincare : 0 < lambdaMix D C.M C.A tr) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf ^ 2) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C ψh.toWeakH1R| ≤
      ρ₀ * ρ₁ * conductance D.Ω C.M ψh.toWeakH1R +
      4 * M_inf * F_max * τ_max * conductance D.Ω C.M ψh.toWeakH1R +
      F_max ^ 2 * τ_max ^ ((3 : ℝ) / 2) *
        Real.sqrt ((volume D.Ω).toReal * conductance D.Ω C.M ψh.toWeakH1R) := by
  sorry

/-- **Theorem 2(a) (`thm:magnetic`, eq. (T2a))**: Exact 3D Magnetic-Field Suppression Ceiling.
Given `TraceOp`, a weak magnetic-Floquet gauge-periodic GL solution `ψ ∈ H¹_{per,χ₀}(Ω)` on a
channel of length `L > 0` along unit direction `e` with entrance face `S₀`, transition phase `χ₀`,
`C.M = 1`, `C.α = 1`, `C.β = 1` a.e., `0 < A`, and `(volume D.Ω).toReal = A * L`, proves
`|I| ≤ (2 / (3√3)) A (max (1 - λ₁^Bloch) 0)^{3/2}` and `I = 0` when `1 ≤ λ₁^Bloch`. -/
theorem thm_magnetic_a {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω}
    {tr : TraceOp D} {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L e χ₀ ψ)
    (hM_one : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = 1)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    {A : ℝ} (hA : 0 < A) (hL : 0 < L)
    (hVol : (volume D.Ω).toReal = A * L)
    (he_unit : ∑ i : Fin d, e i ^ 2 = 1) :
    let lam := lambdaBloch D C.M C.A tr S₀ L e χ₀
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
Given `TraceOp`, concrete magnetic-Floquet periodicity `IsFloquetPeriodic` along `L e`,
measurable `L^∞`-bounded fields `A_ext` (`|A_ext x i| ≤ A_ext_bd`, `0 ≤ A_ext_bd`) and `A_self`
(`∑ i, A_self x i ^ 2 ≤ c_self ^ 2`, `0 ≤ c_self`), and a nonzero `L²` test function `φ`
satisfying `IsFloquetPeriodic` (`hNonempty`), proves
`max (√(λ₁^Bloch(A_ext)) - c_self) 0 ≤ √(λ₁^Bloch(A_ext + A_self))`. -/
theorem cor_selffield_bloch {d : ℕ} {D : GLDomain d} {tr : TraceOp D}
    {S₀ : Set (Ed d)} {L : ℝ} {e : Fin d → ℝ} {χ₀ : Ed d → ℝ}
    {A_ext A_self : Ed d → Fin d → ℝ} {A_ext_bd c_self : ℝ}
    (hAext_bd_nn : 0 ≤ A_ext_bd) (hc_nn : 0 ≤ c_self)
    (hAext_meas : ∀ i, AEStronglyMeasurable (fun x => A_ext x i) (volume.restrict D.Ω))
    (hAext_le : ∀ i, ∀ᵐ x ∂volume.restrict D.Ω, |A_ext x i| ≤ A_ext_bd)
    (hAself_meas : ∀ i, AEStronglyMeasurable (fun x => A_self x i) (volume.restrict D.Ω))
    (hAself_bd : ∀ᵐ x ∂volume.restrict D.Ω, ∑ i : Fin d, A_self x i ^ 2 ≤ c_self ^ 2)
    (hNonempty : ∃ φ : WeakH1C D.Ω, IsFloquetPeriodic tr S₀ L e χ₀ φ ∧ 0 < ∫ x in D.Ω, ‖φ.val x‖ ^ 2) :
    max (Real.sqrt (lambdaBloch D (fun _ => 1) A_ext tr S₀ L e χ₀) - c_self) 0 ≤
    Real.sqrt (lambdaBloch D (fun _ => 1) (fun x i => A_ext x i + A_self x i) tr S₀ L e χ₀) := by
  sorry

/-- **End-to-End Lemma 2 + Theorem 4(a) (`thm_inhom_a_mu_full`, eq. (T4a-1))**:
Inlines `lem_maxp` so `‖ψ‖² ≤ M_inf_sq` is proved rather than assumed. -/
theorem thm_inhom_a_mu_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hBdry : ∀ᵐ x ∂D.surf.restrict (D.Γ₀ ∪ D.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ^ 2 ≤ M_inf_sq)
    (χ θ w : WeakH1LinfR D.Ω)
    (hχ : VanishesOnR tr (D.Γ₀ ∪ D.Γ₁) χ.toWeakH1R)
    {q : ℝ} (hq : 0 < q)
    (hrel : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, χ.val x ^ 2 * θ.grad x i = q * w.grad x i) :
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
    |transportCurrent D.Ω C.M C.A ψ.toWeakH1C w.toWeakH1R| ≤
    (1 / (2 * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (χ.val x ^ 2 * (-muMix D C.M C.A C.α tr + matNormSqR (C.M x) (θ.grad x)) +
          matNormSqR (C.M x) (χ.grad x))
        (χ.val x ^ 2 * C.β x) := by
  sorry

/-- **Theorem 4(b)(i) (`thm:inhom` (b)(i), eq. (T4b))**: Given `TraceOp`, a weak Floquet-periodic GL
solution `ψ` in 3D with `IsFloquetPeriodic` along `L · tiltedDir ϑ`, `1 ≤ γ`, `0 < A`, `0 < L`,
`C.M = uniaxialMatrix γ`, `C.α = 1`, `C.β = 1` a.e., and `(volume D.Ω).toReal = A * L`, proves the
uniaxial anisotropic ceiling (T4b) along `tiltedDir ϑ`. -/
theorem thm_inhom_b_sheet {D : GLDomain 3} {C : GLCoeffs 3 D.Ω}
    {tr : TraceOp D} {S₀ : Set E3} {γ ϑ A L : ℝ} {χ₀ : E3 → ℝ} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L (tiltedDir ϑ) χ₀ ψ)
    (hγ : 1 ≤ γ) (hA : 0 < A) (hL : 0 < L)
    (hM_aniso : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = uniaxialMatrix γ)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hVol : (volume D.Ω).toReal = A * L) :
    let lam := lambdaBloch D C.M C.A tr S₀ L (tiltedDir ϑ) χ₀
    |periodicCurrent D.Ω L (tiltedDir ϑ) C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * A * Real.sqrt (Real.cos ϑ ^ 2 + γ⁻¹ ^ 2 * Real.sin ϑ ^ 2) *
        (max (1 - lam) 0) ^ ((3 : ℝ) / 2) := by
  sorry

/-- **Theorem 4(b)(ii) (`thm:inhom` (b)(ii), eq. (T4b'))**: Finite-width insulated / Robin-clad
anisotropic wire ceiling. Uses concrete magnetic-Floquet periodicity `IsFloquetPeriodic` and
PROVES both transverse-multiplier invariances (`i (u_⊥ · x)` and `e^{-i c (u_⊥ · x)}`) directly
from `u_⊥ ⊥ e(ϑ)`, `tr.traceC_mul_contDiff`, and opposite-face surface-measure compatibility
`hFace : QuasiMeasurePreserving (· + L e(ϑ)) (surf.restrict S₀) surf`. -/
theorem thm_inhom_b_wire {D : GLDomain 3} {C : GLCoeffs 3 D.Ω}
    {tr : TraceOp D} {S₀ : Set E3} {γ ϑ A L : ℝ} {χ₀ : E3 → ℝ} {ψ : WeakH1LinfC D.Ω}
    (hψ : IsWeakPeriodicGLSolution D C tr S₀ L (tiltedDir ϑ) χ₀ ψ)
    (hFace : Measure.QuasiMeasurePreserving
      (fun x : E3 => x + WithLp.toLp 2 (fun i => L * tiltedDir ϑ i))
      (D.surf.restrict S₀) D.surf)
    (hγ : 1 ≤ γ) (hA : 0 < A) (hL : 0 < L)
    (hM_aniso : ∀ᵐ x ∂volume.restrict D.Ω, C.M x = uniaxialMatrix γ)
    (hα_one : ∀ᵐ x ∂volume.restrict D.Ω, C.α x = 1)
    (hβ_one : ∀ᵐ x ∂volume.restrict D.Ω, C.β x = 1)
    (hVol : (volume D.Ω).toReal = A * L) :
    let lam := lambdaBloch D C.M C.A tr S₀ L (tiltedDir ϑ) χ₀
    |periodicCurrent D.Ω L (tiltedDir ϑ) C.M C.A ψ.toWeakH1C| ≤
      (2 / (3 * Real.sqrt 3)) * (A / Real.sqrt (Real.cos ϑ ^ 2 + γ ^ 2 * Real.sin ϑ ^ 2)) *
        (max (1 - lam) 0) ^ ((3 : ℝ) / 2) := by
  sorry

/-- **Theorem 4(c)(1) (`thm:inhom` (c)(1))**: On a normal-metal barrier `Ω_N` where `α ≤ -κ_N² < 0`
a.e., every weak GL solution `ψ` with `‖ψ‖ ≤ h` on the interfaces `Γ₀ ∪ Γ₁` satisfies
`‖ψ(x)‖ ≤ h(x)` a.e. in `Ω_N`, independent of `A` and vortices! -/
theorem thm_inhom_c_barrier {d : ℕ} {D_N : GLDomain d} {C : GLCoeffs d D_N.Ω} {tr : TraceOp D_N}
    {ψ : WeakH1LinfC D_N.Ω} (hψ : IsWeakGLSolution D_N C tr ψ)
    {κ_N : ℝ} (hκ : 0 < κ_N)
    (hα_neg : ∀ᵐ x ∂volume.restrict D_N.Ω, C.α x ≤ -(κ_N ^ 2))
    {h : WeakH1LinfR D_N.Ω} (hh : IsScreenedBarrier D_N C.M tr κ_N h)
    (hbdry : ∀ᵐ x ∂D_N.surf.restrict (D_N.Γ₀ ∪ D_N.Γ₁), ‖tr.traceC ψ.toWeakH1C x‖ ≤ tr.traceR h.toWeakH1R x) :
    ∀ᵐ x ∂volume.restrict D_N.Ω, ‖ψ.val x‖ ≤ h.val x := by
  sorry

/-- **End-to-End Lemma 2 + Theorem 5(a) (`thm_ring_a_full`, eq. (T5a))**:
On a closed ring (`Γ₀ = Γ₁ = ∅`), inlines `lem_maxp` (with vacuous contact boundary) so
`‖ψ‖² ≤ M_inf_sq` is proved directly from `α / β ≤ M_inf_sq` a.e. -/
theorem thm_ring_a_full {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {ψ : WeakH1LinfC D.Ω} (hψ : IsWeakGLSolution D C tr ψ)
    (hClosed : D.Γ₀ = ∅ ∧ D.Γ₁ = ∅)
    {M_inf_sq : ℝ} (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (ω : Ed d → Fin d → ℝ) (hω : ∀ i, MemLp (fun x => ω x i) 2 (volume.restrict D.Ω))
    {s q : ℝ} (hs2 : s ^ 2 = 1) (hq : 0 < q) :
    let ω_sq : Ed d → Fin d → ℝ := fun x i => (s * q) * ω x i
    (∀ᵐ x ∂volume.restrict D.Ω, ‖ψ.val x‖ ^ 2 ≤ M_inf_sq) ∧
    s * ringCurrent D.Ω ω C.M C.A ψ.toWeakH1C ≤
    (1 / (4 * Real.pi * q)) * ∫ x in D.Ω,
      phiM M_inf_sq
        (C.α x - lambdaNeuShift D C.M C.A ω_sq tr + q ^ 2 * matNormSqR (C.M x) (ω x))
        (C.β x) := by
  sorry

/-- **Theorem 6(a) (`thm:tdgl` (a), eq. (T6a)) — Genuine Weak 3D TDGL Proof**:
From the genuine weak 3D gauge-invariant TDGL system `(TDGL-1)` (`SatisfiesWeakTDGL1At`, a.e. `t`)
and weak charge conservation `(TDGL-2)` (`SatisfiesWeakChargeConsAt`, a.e. `t`), Bochner
`H¹(0, T; L²)` weak time derivatives for `ψ` and `A`, `ψ(t) ∈ H¹ ∩ L^∞` at every `t` with uniform
bulk bound `hψ_Linf`, `T`-periodicity up to global phase `ψ(T) = e^{i α_T} ψ(0)` and `A(T) = A(0)`,
weak `σ`-harmonic potential `w` with positive conductance `0 < conductance D.Ω σ w`, equipotential
contacts `Φ_el(t)|_{Γ₀} = V(t)`, `Φ_el(t)|_{Γ₁} = 0`, observable time-integrability, and any
admissible ramp potential `w_any` (`IsAdmissiblePotential tr w_any`):
1. Proves the parabolic Stampacchia maximum principle `‖ψ(t)‖² ≤ M_∞²` a.e. for every `t ∈ [0, T]`
   directly from `α / β ≤ M_∞²` (`hBulk`) (the `γ ∂_t` term integrates to zero by `T`-periodicity);
2. Proves all four voltage and Joule-dissipation floors of `(T6a)` with `I_tot` computed from any
   admissible ramp `w_any` (ramp-invariance via `(TDGL-2)` is used in the proof), with the genuine
   infimal supercurrent ceiling `I_bound^NSN = inf_{q > 0} ...` and
   `λ₁^NSN = inf_{t ∈ [0, T]} λ₁^NSN(A(t))`. -/
theorem thm_tdgl_a_genuine {d : ℕ} {D : GLDomain d} {C : GLCoeffs d D.Ω} {tr : TraceOp D}
    {bc : NSNContactBC D}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T γ M_inf_sq : ℝ}
    (hσ_pos : 0 < σ_min) (hσ_le : σ_min ≤ σ_max) (hT : 0 < T) (hM0 : 0 ≤ M_inf_sq)
    (hBulk : ∀ᵐ x ∂volume.restrict D.Ω, C.α x / C.β x ≤ M_inf_sq)
    (hσ_m : ∀ i j : Fin d, AEStronglyMeasurable (fun x => σ x i j) (volume.restrict D.Ω))
    (hσ_ell : ∀ᵐ x ∂volume.restrict D.Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    {w : WeakH1LinfR D.Ω} (hw_harm : IsHarmonicPotential D σ tr w)
    (hG_pos : 0 < conductance D.Ω σ w.toWeakH1R)
    (hI_ww : Integrable (fun x => matNormSqR (σ x) (w.grad x)) (volume.restrict D.Ω))
    (w_any : WeakH1LinfR D.Ω) (hw_any : IsAdmissiblePotential tr w_any)
    (ψ : ℝ → WeakH1LinfC D.Ω) (dtψ : ℝ → Ed d → ℂ)
    (Φ_el : ℝ → WeakH1R D.Ω) (A dA : ℝ → Ed d → Fin d → ℝ) (V : ℝ → ℝ)
    -- Uniform `L^∞(Ω × [0, T])` bound, admissibility, and genuine weak `(TDGL-1)` & `(TDGL-2)` a.e. `t`
    (hψ_Linf : ∃ B : ℝ, 0 ≤ B ∧ ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ≤ B)
    (hψ_adm : ∀ᵐ t ∂volume.restrict (Ioo 0 T), nsnAdmissible tr bc (ψ t).toWeakH1C)
    (hTDGL1 : ∀ᵐ t ∂volume.restrict (Ioo 0 T), SatisfiesWeakTDGL1At D C tr bc γ (A t) (ψ t) (dtψ t) (Φ_el t))
    (hTDGL2 : ∀ᵐ t ∂volume.restrict (Ioo 0 T),
      SatisfiesWeakChargeConsAt D C.M σ tr (A t) (fun x i => -((Φ_el t).grad x i) - dA t x i) (ψ t).toWeakH1C)
    -- Genuine Bochner `H¹(0, T; L²)` regularity for `ψ` and `A`
    (hψ_lp : ∀ t, MemLp (fun x => toR2 ((ψ t).val x)) 2 (volume.restrict D.Ω))
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 (volume.restrict D.Ω))
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_ψ : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 ((ψ t).val x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))))
    (hA_lp : ∀ t, MemLp (fun x => WithLp.toLp 2 (A t x) : Ed d → Ed d) 2 (volume.restrict D.Ω))
    (hdA_lp : ∀ t, MemLp (fun x => WithLp.toLp 2 (dA t x) : Ed d → Ed d) 2 (volume.restrict D.Ω))
    (hA_cont : ContinuousOn (fun t => (hA_lp t).toLp (fun x => WithLp.toLp 2 (A t x))) (Icc 0 T))
    (hdA_mem : MemLp (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw_A : HasWeakTimeDeriv T
      (fun t => (hA_lp t).toLp (fun x => WithLp.toLp 2 (A t x)))
      (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))))
    (hA_bd : ∀ t ∈ Icc (0 : ℝ) T, ∃ B : ℝ, 0 ≤ B ∧ ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, |A t x i| ≤ B)
    (hA_meas : ∀ t ∈ Icc (0 : ℝ) T, ∀ i : Fin d, AEStronglyMeasurable (fun x => A t x i) (volume.restrict D.Ω))
    -- `T`-periodicity up to global phase `α_T`
    (hψ_per : ∃ α_T : ℝ, ∀ᵐ x ∂volume.restrict D.Ω, (ψ T).val x = Complex.exp (Complex.I * (α_T : ℂ)) * (ψ 0).val x)
    (hA_per : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω, A T x i = A 0 x i)
    -- Equipotential contacts and time-integrability of macroscopic observables
    (hΦ0 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₀ (Φ_el t) (V t))
    (hΦ1 : ∀ t ∈ Icc (0 : ℝ) T, HasConstTraceR tr D.Γ₁ (Φ_el t) 0)
    (hI_wΦ : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) ((Φ_el t).grad x)) (volume.restrict D.Ω))
    (hI_wdA : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matInnerR (σ x) (w.grad x) (dA t x)) (volume.restrict D.Ω))
    (hI_E : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) (volume.restrict D.Ω))
    (hInt_dA : IntervalIntegrable (fun t => ∫ x in D.Ω, matInnerR (σ x) (w.grad x) (dA t x)) volume 0 T)
    (hInt_V : IntervalIntegrable V volume 0 T)
    (hInt_Is : IntervalIntegrable (fun t => ∫ x in D.Ω, vecDotR (w.grad x) (supercurrent C.M (A t) (ψ t).val (ψ t).grad x)) volume 0 T)
    (hInt_PJ : IntervalIntegrable (fun t => ∫ x in D.Ω, matNormSqR (σ x) (fun i => -((Φ_el t).grad x i) - dA t x i)) volume 0 T)
    (hInt_dtMass : IntervalIntegrable (fun t => ∫ x in D.Ω, (star ((ψ t).val x) * dtψ t x).re) volume 0 T) :
    let E : ℝ → Ed d → Fin d → ℝ := fun t x i => -((Φ_el t).grad x i) - dA t x i
    let lam_nsn := lambdaNSNInf T D C.M A tr bc
    let I_bound := tdglNSNBound D C M_inf_sq lam_nsn w
    let R_n := (conductance D.Ω σ w.toWeakH1R)⁻¹
    let I_tot : ℝ → ℝ := fun t => tdglTotalCurrent D.Ω C.M σ (A t) (E t) (ψ t).toWeakH1C w_any.toWeakH1R
    let P_Joule : ℝ → ℝ := fun t => ∫ x in D.Ω, matNormSqR (σ x) (E t x)
    (∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict D.Ω, ‖(ψ t).val x‖ ^ 2 ≤ M_inf_sq) ∧
    R_n * (timeAvg T I_tot - I_bound) ≤ timeAvg T V ∧
    R_n * max (|timeAvg T I_tot| - I_bound) 0 ≤ |timeAvg T V| ∧
    (timeAvg T V) ^ 2 / R_n ≤ timeAvg T P_Joule ∧
    R_n * (max (|timeAvg T I_tot| - I_bound) 0) ^ 2 ≤ timeAvg T P_Joule := by
  sorry

end SuperconductorCurrentLaw
