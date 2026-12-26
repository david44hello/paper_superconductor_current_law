-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Defs
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Analysis.Real.Pi.Bounds
public import Mathlib.Analysis.Complex.ExponentialBounds
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Algebraic Properties of `Φ_M(a, b)` and Elementary Optimization Inequalities

Proves all pointwise properties of the concave-quadratic maximizer `phiM` (eq. (4)),
the depairing optimization identity `inf_{q > 0} (a + q²)² / (8 q) = (2 / (3√3)) a^{3/2}`,
the self-field reverse-triangle inequality `√((v - c)_+² + r) ≥ (√(v² + r) - c)_+`,
and the explicit numerical bounds used in Theorems 1(b'), 4(c), and 5(b).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open Real

/-! ## 1. Properties of `phiM` -/

theorem phiM_nonneg {M a b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) : 0 ≤ phiM M a b := by
  unfold phiM
  split_ifs with h1 h2
  · exact le_rfl
  · positivity
  · push Not at h1 h2
    have h1' : 0 ≤ a - b * M := by nlinarith
    nlinarith

theorem quad_le_phiM {M a b X : ℝ} (hb : 0 ≤ b) (hX0 : 0 ≤ X) (hXM : X ≤ M) :
    a * X - b * X ^ 2 ≤ phiM M a b := by
  unfold phiM
  split_ifs with h1 h2
  · nlinarith [sq_nonneg X]
  · push Not at h1
    have hbpos : 0 < b := by
      by_contra h
      push Not at h
      have hb0 : b = 0 := le_antisymm h hb
      rw [hb0] at h2
      linarith
    have h4b : 0 < 4 * b := by positivity
    rw [le_div_iff₀ h4b]
    nlinarith [sq_nonneg (a - 2 * b * X)]
  · push Not at h1 h2
    have hdiff : (a * M - b * M ^ 2) - (a * X - b * X ^ 2) = (M - X) * (a - b * (M + X)) := by ring
    have hMX : 0 ≤ M - X := by linarith
    have hfac : 0 ≤ a - b * (M + X) := by nlinarith
    nlinarith

/-- Attainment witness for `phiM M a b`: there exists `X ∈ [0, M]` with `a X - b X² = phiM M a b`. -/
theorem exists_attains_phiM {M a b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) :
    ∃ X : ℝ, 0 ≤ X ∧ X ≤ M ∧ a * X - b * X ^ 2 = phiM M a b := by
  unfold phiM
  split_ifs with h1 h2
  · exact ⟨0, le_rfl, hM, by ring⟩
  · push Not at h1
    have hbpos : 0 < b := by
      by_contra h; push Not at h
      have hb0 : b = 0 := le_antisymm h hb
      rw [hb0] at h2; linarith
    refine ⟨a / (2 * b), by positivity, ?_, ?_⟩
    · rw [div_le_iff₀ (by positivity)]; linarith
    · field_simp [hbpos.ne']; ring
  · exact ⟨M, hM, le_rfl, rfl⟩

theorem phiM_le_iff {M a b C : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) :
    phiM M a b ≤ C ↔ ∀ X : ℝ, 0 ≤ X → X ≤ M → a * X - b * X ^ 2 ≤ C := by
  constructor
  · intro h X hX0 hXM
    exact le_trans (quad_le_phiM hb hX0 hXM) h
  · intro h
    rcases exists_attains_phiM hM hb with ⟨X, hX0, hXM, hXeq⟩
    rw [← hXeq]
    exact h X hX0 hXM

theorem phiM_le_sq_div {M a b : ℝ} (hb : 0 < b) :
    phiM M a b ≤ (max a 0) ^ 2 / (4 * b) := by
  unfold phiM
  split_ifs with h1 h2
  · positivity
  · rw [max_eq_left (le_of_lt (lt_of_not_ge h1))]
  · push Not at h1 h2
    rw [max_eq_left (le_of_lt h1)]
    have h4b : 0 < 4 * b := by positivity
    rw [le_div_iff₀ h4b]
    nlinarith [sq_nonneg (a - 2 * b * M)]

theorem phiM_le_mul_pos {M a b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) :
    phiM M a b ≤ max a 0 * M := by
  rw [phiM_le_iff hM hb]
  intro X hX0 hXM
  have h1 : a * X ≤ max a 0 * X := mul_le_mul_of_nonneg_right (le_max_left a 0) hX0
  have h2 : max a 0 * X ≤ max a 0 * M := mul_le_mul_of_nonneg_left hXM (le_max_right a 0)
  nlinarith [sq_nonneg X]

theorem phiM_mono_a {M a₁ a₂ b : ℝ} (hM : 0 ≤ M) (hb : 0 ≤ b) (ha : a₁ ≤ a₂) :
    phiM M a₁ b ≤ phiM M a₂ b := by
  rw [phiM_le_iff hM hb]
  intro X hX0 hXM
  exact le_trans (by nlinarith) (quad_le_phiM hb hX0 hXM)

theorem phiM_antitone_b {M a b₁ b₂ : ℝ} (hM : 0 ≤ M) (hb₁ : 0 ≤ b₁) (hb : b₁ ≤ b₂) :
    phiM M a b₂ ≤ phiM M a b₁ := by
  rw [phiM_le_iff hM (le_trans hb₁ hb)]
  intro X hX0 hXM
  exact le_trans (by nlinarith [sq_nonneg X]) (quad_le_phiM hb₁ hX0 hXM)

theorem phiM_mono_M {M₁ M₂ a b : ℝ} (hM₁ : 0 ≤ M₁) (hM : M₁ ≤ M₂) (hb : 0 ≤ b) :
    phiM M₁ a b ≤ phiM M₂ a b := by
  rw [phiM_le_iff hM₁ hb]
  intro X hX0 hXM
  exact quad_le_phiM hb hX0 (le_trans hXM hM)

theorem phiM_scale {M a b c : ℝ} (hc : 0 < c) :
    phiM M (c * a) (c * b) = c * phiM M a b := by
  unfold phiM
  have h1 : c * a ≤ 0 ↔ a ≤ 0 := ⟨fun h => by nlinarith, fun h => by nlinarith⟩
  have h2 : c * a ≤ 2 * (c * b) * M ↔ a ≤ 2 * b * M := by
    have : 2 * (c * b) * M = c * (2 * b * M) := by ring
    rw [this, mul_le_mul_iff_right₀ hc]
  simp only [h1, h2]
  split_ifs with ha hb
  · ring
  · field_simp [hc.ne']
  · ring

theorem phiM_eq_zero_of_nonpos {M a b : ℝ} (ha : a ≤ 0) : phiM M a b = 0 := by
  unfold phiM
  simp [ha]

/-! ## 2. Depairing Optimization Identity and Elementary Inequalities -/

/-- Exact depairing optimum: for `a > 0`, `q = √(a / 3)` gives `(a + q²)² / (8 q) = (2 / (3√3)) a^{3/2}`. -/
theorem depairing_opt_eq {a : ℝ} (ha : 0 < a) :
    let q := Real.sqrt (a / 3)
    (a + q ^ 2) ^ 2 / (8 * q) = (2 / (3 * Real.sqrt 3)) * a ^ ((3 : ℝ) / 2) := by
  dsimp only
  have hq2 : Real.sqrt (a / 3) ^ 2 = a / 3 := Real.sq_sqrt (by positivity)
  have hq_eq : Real.sqrt (a / 3) = Real.sqrt a / Real.sqrt 3 := Real.sqrt_div ha.le 3
  have h3pos : (0 : ℝ) < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hapos : (0 : ℝ) < Real.sqrt a := Real.sqrt_pos.mpr ha
  have hrpow : a ^ ((3 : ℝ) / 2) = a * Real.sqrt a := by
    rw [show (3 : ℝ) / 2 = 1 + (1 / 2 : ℝ) by norm_num, Real.rpow_add ha, Real.rpow_one,
      ← Real.sqrt_eq_rpow]
  rw [hq2, hq_eq, hrpow]
  have hsqa : Real.sqrt a ^ 2 = a := Real.sq_sqrt ha.le
  have hsq3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  field_simp [h3pos.ne', hapos.ne']
  rw [hsq3, hsqa]
  ring

/-- Elementary inequality for Corollary 2.2:
`√((max (v - c) 0)² + r) ≥ max (√(v² + r) - c) 0` for `v, c, r ≥ 0`. -/
theorem sqrt_sub_posPart_add_ge {v c r : ℝ} (hv : 0 ≤ v) (hc : 0 ≤ c) (hr : 0 ≤ r) :
    max (Real.sqrt (v ^ 2 + r) - c) 0 ≤ Real.sqrt ((max (v - c) 0) ^ 2 + r) := by
  apply max_le
  · by_cases hvc : c ≤ v
    · rw [max_eq_left (sub_nonneg.mpr hvc)]
      rw [sub_le_iff_le_add]
      have hlhs : 0 ≤ Real.sqrt ((v - c) ^ 2 + r) + c := by positivity
      rw [← Real.sqrt_sq hlhs]
      apply Real.sqrt_le_sqrt
      have h1 : v - c ≤ Real.sqrt ((v - c) ^ 2 + r) :=
        calc v - c = Real.sqrt ((v - c) ^ 2) := (Real.sqrt_sq (sub_nonneg.mpr hvc)).symm
          _ ≤ Real.sqrt ((v - c) ^ 2 + r) := Real.sqrt_le_sqrt (by linarith)
      have hsq : Real.sqrt ((v - c) ^ 2 + r) ^ 2 = (v - c) ^ 2 + r :=
        Real.sq_sqrt (by positivity)
      nlinarith [h1, hsq, sq_nonneg (Real.sqrt ((v - c) ^ 2 + r) - (v - c))]
    · push Not at hvc
      rw [max_eq_right (by linarith : v - c ≤ 0), zero_pow (by norm_num), zero_add]
      have htri : Real.sqrt (v ^ 2 + r) ≤ v + Real.sqrt r := by
        have hrhs : 0 ≤ v + Real.sqrt r := by positivity
        rw [← Real.sqrt_sq hrhs]
        apply Real.sqrt_le_sqrt
        have hsqr : Real.sqrt r ^ 2 = r := Real.sq_sqrt hr
        nlinarith [Real.sqrt_nonneg r, hsqr]
      linarith
  · exact Real.sqrt_nonneg _

/-! ## 3. Explicit Numerical Bounds for Theorems 1(b') and 4(c) -/

/-- `π / (2 √2) ≤ 1.111` (Theorem 1(b')). -/
theorem pi_div_two_sqrt_two_le : Real.pi / (2 * Real.sqrt 2) ≤ (1111 : ℝ) / 1000 := by
  have hpi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have hsqrt2 : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hden : 0 < 2 * Real.sqrt 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

/-- `1 / (8 √2) ≤ 0.0884` (Theorem 1(b')). -/
theorem one_div_eight_sqrt_two_le : 1 / (8 * Real.sqrt 2) ≤ (884 : ℝ) / 10000 := by
  have hsqrt2 : (14142 : ℝ) / 10000 < Real.sqrt 2 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hden : 0 < 8 * Real.sqrt 2 := by positivity
  rw [div_le_iff₀ hden]
  nlinarith

/-- `cosh²(x) ≥ (1 / 4) * exp(2 x)` for all `x ∈ ℝ` (Theorem 4(c)). -/
theorem cosh_sq_ge_quarter_exp (x : ℝ) : (1 / 4 : ℝ) * Real.exp (2 * x) ≤ Real.cosh x ^ 2 := by
  rw [Real.cosh_eq]
  have hpos : 0 < Real.exp (-x) := Real.exp_pos (-x)
  have h2 : Real.exp (2 * x) = Real.exp x ^ 2 := by
    rw [two_mul, Real.exp_add, sq]
  rw [h2]
  nlinarith [Real.exp_pos x, sq_nonneg (Real.exp (-x))]

/-- Explicit prefactor bound in Theorem 4(c):
`π * cosh(1)² / √(2 + 16 / π²) ≤ 3.932`. -/
theorem sns_prefactor_le :
    Real.pi * Real.cosh 1 ^ 2 / Real.sqrt (2 + 16 / Real.pi ^ 2) ≤ (3932 : ℝ) / 1000 := by
  have hpi_lo : (31415 : ℝ) / 10000 < Real.pi := by linarith [Real.pi_gt_d4]
  have hpi_hi : Real.pi < (31416 : ℝ) / 10000 := by linarith [Real.pi_lt_d4]
  have he_lo : (2718281828 : ℝ) / 1000000000 < Real.exp 1 := by linarith [Real.exp_one_gt_d9]
  have he_hi : Real.exp 1 < (2718281829 : ℝ) / 1000000000 := by linarith [Real.exp_one_lt_d9]
  have hcosh_hi : Real.cosh 1 < (15431 : ℝ) / 10000 := by
    rw [Real.cosh_eq, Real.exp_neg]
    have hinv : (Real.exp 1)⁻¹ < (3679 : ℝ) / 10000 := by
      rw [inv_lt_comm₀ (Real.exp_pos 1) (by norm_num)]
      linarith
    linarith
  have hrad_lo : (3621 : ℝ) / 1000 < 2 + 16 / Real.pi ^ 2 := by
    have hpi2 : Real.pi ^ 2 < ((31416 : ℝ) / 10000) ^ 2 := by nlinarith
    have hdiv : (16 : ℝ) / ((31416 : ℝ) / 10000) ^ 2 < 16 / Real.pi ^ 2 := by
      apply div_lt_div_of_pos_left (by norm_num) (by positivity) hpi2
    norm_num at hdiv
    linarith
  have hsqrt_lo : (19028 : ℝ) / 10000 < Real.sqrt (2 + 16 / Real.pi ^ 2) := by
    rw [Real.lt_sqrt (by norm_num)]
    linarith
  have hden : 0 < Real.sqrt (2 + 16 / Real.pi ^ 2) := by positivity
  rw [div_le_iff₀ hden]
  have hcosh_nn : 0 ≤ Real.cosh 1 := by positivity
  have hcosh2 : Real.cosh 1 ^ 2 < ((15431 : ℝ) / 10000) ^ 2 := by nlinarith
  nlinarith

end SuperconductorCurrentLaw
