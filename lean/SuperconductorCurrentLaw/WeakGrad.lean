-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Defs
public import Mathlib.Analysis.Calculus.FDeriv.Mul
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Calculus.ParametricIntegral
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Integral.Bochner.L1
public import Mathlib.MeasureTheory.Group.Integral
public import Mathlib.MeasureTheory.Function.LpSpace.Complete
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Basic Algebra and Linear-Algebraic Properties of Weak Gradients and Anisotropic Forms

Proves:
- Linearity, conjugation, real/imaginary parts, and restriction of `HasWeakGradR` and `HasWeakGradC`.
- Vanishing of `∫_Ω ∂_i φ` for `φ ∈ C_c^∞(Ω)` (hence constant functions have weak gradient `0`).
- The product rule for multiplying a weak `H¹` function by a smooth (`C^∞`) bounded function
  (proved directly from the distributional definition without any external theorem).
- Pointwise anisotropic quadratic-form identities, real symmetry, positivity, Cauchy–Schwarz,
  and the covariant square completion used in Master Identity A (Lemma 3).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal BigOperators

/-! ## 1. Anisotropic Quadratic-Form Identities -/

theorem matInnerR_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (u v : Fin d → ℝ) :
    matInnerR M u v = matInnerR M v u := by
  unfold matInnerR
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM j i]
  ring

theorem matInnerR_add_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u₁ u₂ v : Fin d → ℝ) :
    matInnerR M (fun i => u₁ i + u₂ i) v = matInnerR M u₁ v + matInnerR M u₂ v := by
  unfold matInnerR
  simp_rw [add_mul, Finset.sum_add_distrib]

theorem matInnerR_add_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v₁ v₂ : Fin d → ℝ) :
    matInnerR M u (fun i => v₁ i + v₂ i) = matInnerR M u v₁ + matInnerR M u v₂ := by
  unfold matInnerR
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem matInnerR_smul_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    matInnerR M (fun i => c * u i) v = c * matInnerR M u v := by
  unfold matInnerR
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matInnerR_smul_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (u v : Fin d → ℝ) :
    matInnerR M u (fun i => c * v i) = c * matInnerR M u v := by
  unfold matInnerR
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matNormSqR_smul {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) (v : Fin d → ℝ) :
    matNormSqR M (fun i => c * v i) = c ^ 2 * matNormSqR M v := by
  unfold matNormSqR
  rw [matInnerR_smul_left, matInnerR_smul_right]
  ring

theorem matNormSqR_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hM : IsSymmetricElliptic M m_min m_max) (v : Fin d → ℝ) :
    0 ≤ matNormSqR M v := by
  have h1 := (hM.2 v).1
  have hsq : 0 ≤ ∑ i : Fin d, v i ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg (v i)
  nlinarith

/-- Real Cauchy–Schwarz inequality for a symmetric positive-semidefinite matrix `M`. -/
theorem matInnerR_sq_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hM : IsSymmetricElliptic M m_min m_max) (u v : Fin d → ℝ) :
    (matInnerR M u v) ^ 2 ≤ matNormSqR M u * matNormSqR M v := by
  have hquad : ∀ t : ℝ, 0 ≤ matNormSqR M (fun i => u i + t * v i) := fun t =>
    matNormSqR_nonneg hm hM _
  have hexp : ∀ t : ℝ, matNormSqR M (fun i => u i + t * v i) =
      matNormSqR M u + 2 * t * matInnerR M u v + t ^ 2 * matNormSqR M v := by
    intro t
    unfold matNormSqR
    rw [matInnerR_add_left, matInnerR_add_right, matInnerR_add_right,
      matInnerR_smul_left, matInnerR_smul_right, matInnerR_smul_left, matInnerR_smul_right,
      matInnerR_symm hM.1 v u]
    ring
  have hpoly : ∀ t : ℝ, 0 ≤ matNormSqR M v * t ^ 2 + (2 * matInnerR M u v) * t + matNormSqR M u := by
    intro t
    linarith [hquad t, hexp t]
  by_cases hv : matNormSqR M v = 0
  · have hlin : ∀ t : ℝ, 0 ≤ (2 * matInnerR M u v) * t + matNormSqR M u := by
      intro t; simpa [hv] using hpoly t
    have huv : matInnerR M u v = 0 := by
      by_contra hne
      have hbad := hlin (-(matNormSqR M u + 1) / (2 * matInnerR M u v))
      have hmul : (2 * matInnerR M u v) * (-(matNormSqR M u + 1) / (2 * matInnerR M u v)) =
          -(matNormSqR M u + 1) := by field_simp [hne]
      linarith
    simp [hv, huv]
  · have hvpos : 0 < matNormSqR M v := lt_of_le_of_ne (matNormSqR_nonneg hm hM v) (Ne.symm hv)
    have hmin := hpoly (-(matInnerR M u v) / matNormSqR M v)
    have hsimp : matNormSqR M v * (-(matInnerR M u v) / matNormSqR M v) ^ 2 +
        2 * matInnerR M u v * (-(matInnerR M u v) / matNormSqR M v) + matNormSqR M u =
        (matNormSqR M u * matNormSqR M v - (matInnerR M u v) ^ 2) / matNormSqR M v := by
      field_simp [hvpos.ne']
      ring
    rw [hsimp, le_div_iff₀ hvpos] at hmin
    linarith

/-- Decomposition of `matNormSqC M v` into real and imaginary parts when `M` is real symmetric. -/
theorem matNormSqC_eq_re_add_im {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (_hM : ∀ i j, M i j = M j i) (v : Fin d → ℂ) :
    matNormSqC M v = matNormSqR M (fun i => (v i).re) + matNormSqR M (fun i => (v i).im) := by
  unfold matNormSqC matInnerC matNormSqR matInnerR
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  ring

theorem matInnerC_self_im {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (v : Fin d → ℂ) :
    (matInnerC M v v).im = 0 := by
  unfold matInnerC
  simp only [Complex.im_sum, Complex.star_def, Complex.mul_im, Complex.mul_re,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero, zero_add]
  have hanti : ∑ i : Fin d, ∑ j : Fin d,
      ((v i).re * M i j * (v j).im + -(v i).im * M i j * (v j).re) =
      -(∑ i : Fin d, ∑ j : Fin d,
      ((v i).re * M i j * (v j).im + -(v i).im * M i j * (v j).re)) := by
    conv_lhs => rw [Finset.sum_comm]
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hM j i]
    ring
  linarith

theorem matNormSqC_nonneg {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hM : IsSymmetricElliptic M m_min m_max) (v : Fin d → ℂ) :
    0 ≤ matNormSqC M v := by
  rw [matNormSqC_eq_re_add_im hM.1]
  exact add_nonneg (matNormSqR_nonneg hm hM _) (matNormSqR_nonneg hm hM _)

theorem matInnerC_add_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u₁ u₂ v : Fin d → ℂ) :
    matInnerC M (fun i => u₁ i + u₂ i) v = matInnerC M u₁ v + matInnerC M u₂ v := by
  unfold matInnerC
  simp_rw [star_add, add_mul, Finset.sum_add_distrib]

theorem matInnerC_add_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (u v₁ v₂ : Fin d → ℂ) :
    matInnerC M u (fun i => v₁ i + v₂ i) = matInnerC M u v₁ + matInnerC M u v₂ := by
  unfold matInnerC
  simp_rw [mul_add, Finset.sum_add_distrib]

theorem matInnerC_smul_left {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (u v : Fin d → ℂ) :
    matInnerC M (fun i => c * u i) v = star c * matInnerC M u v := by
  unfold matInnerC
  simp_rw [Finset.mul_sum, star_mul']
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matInnerC_smul_right {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℂ) (u v : Fin d → ℂ) :
    matInnerC M u (fun i => c * v i) = c * matInnerC M u v := by
  unfold matInnerC
  simp_rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring

theorem matInnerC_conj_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (u v : Fin d → ℂ) :
    (matInnerC M u v).re = (matInnerC M v u).re := by
  unfold matInnerC
  simp only [Complex.re_sum, Complex.star_def, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.ofReal_re, Complex.ofReal_im,
    mul_zero, sub_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM j i]
  ring

/-- Complex polarization identity for real symmetric `M`. -/
theorem matNormSqC_add {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (a b : Fin d → ℂ) :
    matNormSqC M (fun i => a i + b i) =
      matNormSqC M a + matNormSqC M b + 2 * (matInnerC M a b).re := by
  unfold matNormSqC
  rw [matInnerC_add_left, matInnerC_add_right, matInnerC_add_right]
  simp only [Complex.add_re]
  rw [matInnerC_conj_symm hM b a]
  ring

/-- Complex Cauchy–Schwarz for real symmetric elliptic `M`. -/
theorem matInnerC_re_sq_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hM : IsSymmetricElliptic M m_min m_max) (u v : Fin d → ℂ) :
    ((matInnerC M u v).re) ^ 2 ≤ matNormSqC M u * matNormSqC M v := by
  have hpoly : ∀ t : ℝ, 0 ≤ matNormSqC M v * t ^ 2 + (2 * (matInnerC M u v).re) * t + matNormSqC M u := by
    intro t
    have hnn := matNormSqC_nonneg hm hM (fun i => u i + (t : ℂ) * v i)
    rw [matNormSqC_add hM.1, matInnerC_smul_right] at hnn
    have htv : matNormSqC M (fun i => (t : ℂ) * v i) = t ^ 2 * matNormSqC M v := by
      unfold matNormSqC
      rw [matInnerC_smul_left, matInnerC_smul_right]
      simp [sq, mul_assoc]
    have hre : ((t : ℂ) * matInnerC M u v).re = t * (matInnerC M u v).re := by simp
    rw [htv, hre] at hnn
    linarith
  by_cases hv : matNormSqC M v = 0
  · have hlin : ∀ t : ℝ, 0 ≤ (2 * (matInnerC M u v).re) * t + matNormSqC M u := by
      intro t; simpa [hv] using hpoly t
    have huv : (matInnerC M u v).re = 0 := by
      by_contra hne
      have hbad := hlin (-(matNormSqC M u + 1) / (2 * (matInnerC M u v).re))
      have hmul : (2 * (matInnerC M u v).re) * (-(matNormSqC M u + 1) / (2 * (matInnerC M u v).re)) =
          -(matNormSqC M u + 1) := by field_simp [hne]
      linarith
    simp [hv, huv]
  · have hvpos : 0 < matNormSqC M v := lt_of_le_of_ne (matNormSqC_nonneg hm hM v) (Ne.symm hv)
    have hmin := hpoly (-(matInnerC M u v).re / matNormSqC M v)
    have hsimp : matNormSqC M v * (-(matInnerC M u v).re / matNormSqC M v) ^ 2 +
        2 * (matInnerC M u v).re * (-(matInnerC M u v).re / matNormSqC M v) + matNormSqC M u =
        (matNormSqC M u * matNormSqC M v - ((matInnerC M u v).re) ^ 2) / matNormSqC M v := by
      field_simp [hvpos.ne']
      ring
    rw [hsimp, le_div_iff₀ hvpos] at hmin
    linarith

/-- Pointwise Cauchy–Schwarz for real vector `w` dotted with supercurrent `Im(ψ* M Dψ)`. -/
theorem vecDot_supercurrent_sq_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hM : IsSymmetricElliptic M m_min m_max)
    (w : Fin d → ℝ) (ψ : ℂ) (Dψ : Fin d → ℂ) :
    (∑ i : Fin d, w i * (∑ j : Fin d, M i j * (star ψ * Dψ j).im)) ^ 2 ≤
      ‖ψ‖ ^ 2 * matNormSqR M w * matNormSqC M Dψ := by
  let u : Fin d → ℂ := fun i => Complex.I * (w i : ℂ) * ψ
  have hEq : (matInnerC M u Dψ).re =
      ∑ i : Fin d, w i * (∑ j : Fin d, M i j * (star ψ * Dψ j).im) := by
    unfold matInnerC
    simp only [u, Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hterm : (-Complex.I * (w i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * Dψ j).re =
        w i * (M i j * ((starRingEnd ℂ) ψ * Dψ j).im) := by
      have : -Complex.I * (w i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * Dψ j =
          ((w i * M i j : ℝ) : ℂ) * (-Complex.I * ((starRingEnd ℂ) ψ * Dψ j)) := by push_cast; ring
      rw [this, Complex.re_ofReal_mul]
      simp [Complex.mul_re, mul_assoc]
    exact hterm
  have hNu : matNormSqC M u = ‖ψ‖ ^ 2 * matNormSqR M w := by
    unfold matNormSqC matInnerC matNormSqR matInnerR
    simp only [u, Complex.re_sum, Complex.star_def, map_mul, Complex.conj_I, Complex.conj_ofReal]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    have hI : -Complex.I * Complex.I = (1 : ℂ) := by simp
    have hψ : (starRingEnd ℂ) ψ * ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hterm : -Complex.I * (w i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * (Complex.I * (w j : ℂ) * ψ) =
        ((‖ψ‖ ^ 2 * (w i * M i j * w j) : ℝ) : ℂ) := by
      calc -Complex.I * (w i : ℂ) * (starRingEnd ℂ) ψ * (M i j : ℂ) * (Complex.I * (w j : ℂ) * ψ)
          = (-Complex.I * Complex.I) * ((starRingEnd ℂ) ψ * ψ) * ((w i : ℂ) * (M i j : ℂ) * (w j : ℂ)) := by ring
        _ = 1 * ((‖ψ‖ ^ 2 : ℝ) : ℂ) * ((w i * M i j * w j : ℝ) : ℂ) := by rw [hI, hψ]; push_cast; ring
        _ = ((‖ψ‖ ^ 2 * (w i * M i j * w j) : ℝ) : ℂ) := by push_cast; ring
    rw [hterm, Complex.ofReal_re]
  rw [← hEq, ← hNu]
  exact matInnerC_re_sq_le hm hM u Dψ

/-- Pointwise algebraic identity of Lemma 3 Step 3 (Master Identity A). -/
theorem covGradShift_expand {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i)
    (χ : ℝ) (gχ ω : Fin d → ℝ) (ψ : ℂ) (Dψ : Fin d → ℂ) :
    matNormSqC M (fun i => (χ : ℂ) * Dψ i + ((gχ i : ℂ) - Complex.I * (χ : ℂ) * (ω i : ℂ)) * ψ) =
      χ ^ 2 * matNormSqC M Dψ +
      (matNormSqR M gχ + χ ^ 2 * matNormSqR M ω) * ‖ψ‖ ^ 2 +
      2 * χ * (∑ i : Fin d, gχ i * (∑ j : Fin d, M i j * (star ψ * Dψ j).re)) -
      2 * χ ^ 2 * (∑ i : Fin d, ω i * (∑ j : Fin d, M i j * (star ψ * Dψ j).im)) := by
  let a : Fin d → ℂ := fun i => (χ : ℂ) * Dψ i
  let b : Fin d → ℂ := fun i => ((gχ i : ℂ) - Complex.I * (χ : ℂ) * (ω i : ℂ)) * ψ
  have hadd := matNormSqC_add hM a b
  have ha : matNormSqC M a = χ ^ 2 * matNormSqC M Dψ := by
    unfold matNormSqC a
    rw [matInnerC_smul_left, matInnerC_smul_right]
    simp [Complex.star_def, sq, mul_assoc]
  have hb : matNormSqC M b = (matNormSqR M gχ + χ ^ 2 * matNormSqR M ω) * ‖ψ‖ ^ 2 := by
    unfold matNormSqC matInnerC matNormSqR matInnerR b
    simp only [Complex.re_sum]
    have hψ : (starRingEnd ℂ) ψ * ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    have hinner : ∀ i j : Fin d,
        (star (((gχ i : ℂ) - Complex.I * (χ : ℂ) * (ω i : ℂ)) * ψ) * (M i j : ℂ) *
          (((gχ j : ℂ) - Complex.I * (χ : ℂ) * (ω j : ℂ)) * ψ)).re =
        (gχ i * M i j * gχ j + χ ^ 2 * (ω i * M i j * ω j)) * ‖ψ‖ ^ 2 := by
      intro i j
      simp only [Complex.star_def, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
      have hfac : ((gχ i : ℂ) - -Complex.I * (χ : ℂ) * (ω i : ℂ)) * (starRingEnd ℂ) ψ *
            (M i j : ℂ) * (((gχ j : ℂ) - Complex.I * (χ : ℂ) * (ω j : ℂ)) * ψ) =
          (((‖ψ‖ ^ 2 * M i j : ℝ) : ℂ)) *
            (((gχ i * gχ j + χ ^ 2 * ω i * ω j : ℝ) : ℂ) +
              Complex.I * ((χ * (ω i * gχ j - gχ i * ω j) : ℝ) : ℂ)) := by
        calc ((gχ i : ℂ) - -Complex.I * (χ : ℂ) * (ω i : ℂ)) * (starRingEnd ℂ) ψ *
              (M i j : ℂ) * (((gχ j : ℂ) - Complex.I * (χ : ℂ) * (ω j : ℂ)) * ψ)
            = ((starRingEnd ℂ) ψ * ψ) * (M i j : ℂ) *
                (((gχ i : ℂ) + Complex.I * (χ : ℂ) * (ω i : ℂ)) *
                 ((gχ j : ℂ) - Complex.I * (χ : ℂ) * (ω j : ℂ))) := by ring
          _ = (((‖ψ‖ ^ 2 : ℝ) : ℂ)) * (M i j : ℂ) *
                (((gχ i : ℂ) * (gχ j : ℂ) - Complex.I ^ 2 * ((χ : ℂ) ^ 2 * (ω i : ℂ) * (ω j : ℂ))) +
                  Complex.I * ((χ : ℂ) * ((ω i : ℂ) * (gχ j : ℂ) - (gχ i : ℂ) * (ω j : ℂ)))) := by
                rw [hψ]; ring
          _ = (((‖ψ‖ ^ 2 * M i j : ℝ) : ℂ)) *
                (((gχ i * gχ j + χ ^ 2 * ω i * ω j : ℝ) : ℂ) +
                  Complex.I * ((χ * (ω i * gχ j - gχ i * ω j) : ℝ) : ℂ)) := by
                rw [Complex.I_sq]; push_cast; ring
      rw [hfac, Complex.re_ofReal_mul]
      simp only [Complex.add_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re, Complex.I_im,
        Complex.ofReal_im, zero_mul, mul_zero, sub_zero, add_zero]
      ring
    simp_rw [hinner, add_mul, Finset.sum_add_distrib, ← Finset.sum_mul, Finset.mul_sum]
  have hab : (matInnerC M a b).re =
      χ * (∑ i : Fin d, gχ i * (∑ j : Fin d, M i j * (star ψ * Dψ j).re)) -
      χ ^ 2 * (∑ i : Fin d, ω i * (∑ j : Fin d, M i j * (star ψ * Dψ j).im)) := by
    rw [matInnerC_conj_symm hM a b]
    unfold matInnerC a b
    simp only [Complex.re_sum, Complex.star_def, map_mul, map_sub, Complex.conj_ofReal, Complex.conj_I]
    have hterm : ∀ i j : Fin d,
        (((gχ i : ℂ) - -Complex.I * (χ : ℂ) * (ω i : ℂ)) * (starRingEnd ℂ) ψ *
          (M i j : ℂ) * ((χ : ℂ) * Dψ j)).re =
        χ * (gχ i * (M i j * ((starRingEnd ℂ) ψ * Dψ j).re)) -
        χ ^ 2 * (ω i * (M i j * ((starRingEnd ℂ) ψ * Dψ j).im)) := by
      intro i j
      have h1 : ((gχ i : ℂ) - -Complex.I * (χ : ℂ) * (ω i : ℂ)) * (starRingEnd ℂ) ψ *
            (M i j : ℂ) * ((χ : ℂ) * Dψ j) =
          (((χ * gχ i * M i j : ℝ) : ℂ) + Complex.I * ((χ ^ 2 * ω i * M i j : ℝ) : ℂ)) *
            ((starRingEnd ℂ) ψ * Dψ j) := by push_cast; ring
      rw [h1, add_mul, Complex.add_re, Complex.re_ofReal_mul]
      have h2 : (Complex.I * ((χ ^ 2 * ω i * M i j : ℝ) : ℂ) * ((starRingEnd ℂ) ψ * Dψ j)).re =
          -(χ ^ 2 * ω i * M i j * ((starRingEnd ℂ) ψ * Dψ j).im) := by
        have : Complex.I * ((χ ^ 2 * ω i * M i j : ℝ) : ℂ) * ((starRingEnd ℂ) ψ * Dψ j) =
            ((χ ^ 2 * ω i * M i j : ℝ) : ℂ) * (Complex.I * ((starRingEnd ℂ) ψ * Dψ j)) := by ring
        rw [this, Complex.re_ofReal_mul]
        simp [Complex.mul_re]
        ring
      rw [h2]; ring
    simp_rw [hterm, Finset.sum_sub_distrib, ← Finset.mul_sum]
  rw [hadd, ha, hb, hab]
  ring

/-! ## 2. Genuine Weak-Gradient Algebra (Directly from Distributional Definition) -/

theorem hasCompactSupport_fderiv_apply {d : ℕ} {φ : Ed d → ℝ}
    (hsupp : HasCompactSupport φ) (i : Fin d) :
    HasCompactSupport (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) :=
  (hsupp.fderiv ℝ).comp_left (g := fun L : Ed d →L[ℝ] ℝ => L (EuclideanSpace.single i 1)) rfl

/-- For any `φ ∈ C_c^∞(ℝ^d)` with `tsupport φ ⊆ Ω`, `∫ x in Ω, ∂_i φ x = 0`.
Proved by differentiating the translation-invariant integral `t ↦ ∫ x, φ (x + t • e_i)`. -/
theorem integral_fderiv_eq_zero_of_hasCompactSupport {d : ℕ} {Ω : Set (Ed d)}
    (i : Fin d) (φ : Ed d → ℝ) (hφ : ContDiff ℝ (⊤ : ℕ∞) φ)
    (hsupp : HasCompactSupport φ) (hsub : tsupport φ ⊆ Ω) :
    ∫ x in Ω, fderiv ℝ φ x (EuclideanSpace.single i 1) = 0 := by
  let e : Ed d := EuclideanSpace.single i 1
  have htsupp_d : tsupport (fun x => fderiv ℝ φ x e) ⊆ Ω :=
    (tsupport_comp_subset (g := fun L : Ed d →L[ℝ] ℝ => L e) rfl (fderiv ℝ φ)).trans
      ((tsupport_fderiv_subset ℝ).trans hsub)
  have hset_eq : ∫ x in Ω, fderiv ℝ φ x e = ∫ x : Ed d, fderiv ℝ φ x e :=
    setIntegral_eq_integral_of_forall_compl_eq_zero fun x hx =>
      image_eq_zero_of_notMem_tsupport (f := fun y => fderiv ℝ φ y e) (fun hm => hx (htsupp_d hm))
  rw [hset_eq]
  have hF_const : ∀ t : ℝ, (∫ x : Ed d, φ (x + t • e)) = ∫ x : Ed d, φ x := fun t =>
    integral_add_right_eq_self φ (t • e)
  have hconst_deriv : HasDerivAt (fun t : ℝ => ∫ x : Ed d, φ (x + t • e)) 0 0 := by
    have heq : (fun t : ℝ => ∫ x : Ed d, φ (x + t • e)) = fun _ => ∫ x : Ed d, φ x :=
      funext hF_const
    rw [heq]
    exact hasDerivAt_const 0 _
  -- Differentiate under the integral sign at `t = 0`.
  have hcont_d : Continuous (fun x => fderiv ℝ φ x e) :=
    (hφ.continuous_fderiv (by simp)).clm_apply continuous_const
  have hcs_d : HasCompactSupport (fun x => fderiv ℝ φ x e) :=
    hasCompactSupport_fderiv_apply hsupp i
  obtain ⟨C, hC⟩ := hcont_d.bounded_above_of_compact_support hcs_d
  obtain ⟨R, hR⟩ := hsupp.isBounded.subset_closedBall (0 : Ed d)
  let K : Set (Ed d) := Metric.closedBall (0 : Ed d) (max R 0 + 1)
  have hK_comp : IsCompact K := isCompact_closedBall _ _
  let bound : Ed d → ℝ := K.indicator (fun _ => max C 0)
  have hbound_int : Integrable bound volume := by
    have hfin : volume K < ⊤ := hK_comp.measure_lt_top
    exact (integrableOn_const (hs := hfin.ne)).integrable_indicator hK_comp.measurableSet
  have hdiff : HasDerivAt (fun t : ℝ => ∫ x : Ed d, φ (x + t • e))
      (∫ x : Ed d, fderiv ℝ φ (x + (0 : ℝ) • e) e) 0 := by
    refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (F := fun (t : ℝ) (x : Ed d) => φ (x + t • e))
      (F' := fun (t : ℝ) (x : Ed d) => fderiv ℝ φ (x + t • e) e)
      (s := Metric.ball (0 : ℝ) 1)
      (bound := bound) (Metric.ball_mem_nhds (0 : ℝ) zero_lt_one) ?_ ?_ ?_ ?_ hbound_int ?_).2
    · exact Eventually.of_forall fun t =>
        (hφ.continuous.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · simpa using hφ.continuous.integrable_of_hasCompactSupport hsupp
    · exact (hcont_d.comp (continuous_id.add continuous_const)).aestronglyMeasurable
    · refine ae_of_all _ fun x t ht => ?_
      rw [Metric.mem_ball, Real.dist_eq, sub_zero] at ht
      by_cases hx : x + t • e ∈ tsupport φ
      · have hxK : x ∈ K := by
          have h1 : ‖x + t • e‖ ≤ R := by
            have := hR hx
            rwa [Metric.mem_closedBall, dist_zero_right] at this
          have h2 : ‖t • e‖ ≤ 1 := by
            rw [norm_smul, Real.norm_eq_abs]
            have he : ‖e‖ ≤ 1 := by simp [e]
            nlinarith [abs_nonneg t]
          rw [Metric.mem_closedBall, dist_zero_right]
          have htri : ‖x‖ ≤ ‖x + t • e‖ + ‖-(t • e)‖ := by
            calc ‖x‖ = ‖(x + t • e) + -(t • e)‖ := by abel_nf
              _ ≤ ‖x + t • e‖ + ‖-(t • e)‖ := norm_add_le _ _
          rw [norm_neg] at htri
          linarith [le_max_left R 0]
        dsimp only [bound]
        rw [Set.indicator_of_mem hxK]
        exact le_trans (by simpa [Real.norm_eq_abs] using hC (x + t • e)) (le_max_left C 0)
      · have hzero : fderiv ℝ φ (x + t • e) e = 0 := by
          have : fderiv ℝ φ (x + t • e) = 0 := by
            have hev : φ =ᶠ[𝓝 (x + t • e)] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hx
            rw [hev.fderiv_eq, fderiv_const_apply]
          simp [this]
        rw [hzero, norm_zero]
        exact Set.indicator_nonneg (fun _ _ => le_max_right C 0) x
    · refine ae_of_all _ fun x t _ => ?_
      have h1 : HasDerivAt (fun s : ℝ => x + s • e) e t := by
        simpa using (hasDerivAt_id t).smul_const e |>.const_add x
      exact ((hφ.differentiable (by simp) (x + t • e)).hasFDerivAt.comp_hasDerivAt t h1)
  have heq0 : ∫ x : Ed d, fderiv ℝ φ (x + (0 : ℝ) • e) e = ∫ x : Ed d, fderiv ℝ φ x e := by
    simp
  rw [heq0] at hdiff
  exact hdiff.unique hconst_deriv

theorem HasWeakGradR.add {d : ℕ} {Ω : Set (Ed d)} {u₁ u₂ : Ed d → ℝ}
    {g₁ g₂ : Ed d → Fin d → ℝ}
    (hu₁ : MemLp u₁ 2 (volume.restrict Ω)) (hu₂ : MemLp u₂ 2 (volume.restrict Ω))
    (hg₁ : ∀ i, MemLp (fun x => g₁ x i) 2 (volume.restrict Ω))
    (hg₂ : ∀ i, MemLp (fun x => g₂ x i) 2 (volume.restrict Ω))
    (h₁ : HasWeakGradR Ω u₁ g₁) (h₂ : HasWeakGradR Ω u₂ g₂) :
    HasWeakGradR Ω (fun x => u₁ x + u₂ x) (fun x i => g₁ x i + g₂ x i) := by
  intro i φ hφ hsupp hsub
  have hd_mem : MemLp (fun x => fderiv ℝ φ x (EuclideanSpace.single i 1)) 2 (volume.restrict Ω) :=
    (((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).memLp_of_hasCompactSupport
      (hasCompactSupport_fderiv_apply hsupp i) (μ := volume)).restrict Ω
  have hφ_mem : MemLp φ 2 (volume.restrict Ω) :=
    (hφ.continuous.memLp_of_hasCompactSupport hsupp (μ := volume)).restrict Ω
  have hL1 : Integrable (fun x => u₁ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    hu₁.integrable_mul hd_mem
  have hL2 : Integrable (fun x => u₂ x * fderiv ℝ φ x (EuclideanSpace.single i 1)) (volume.restrict Ω) :=
    hu₂.integrable_mul hd_mem
  have hR1 : Integrable (fun x => g₁ x i * φ x) (volume.restrict Ω) := (hg₁ i).integrable_mul hφ_mem
  have hR2 : Integrable (fun x => g₂ x i * φ x) (volume.restrict Ω) := (hg₂ i).integrable_mul hφ_mem
  simp_rw [add_mul]
  rw [integral_add hL1 hL2, integral_add hR1 hR2, h₁ i φ hφ hsupp hsub, h₂ i φ hφ hsupp hsub]
  ring

theorem HasWeakGradR.smul {d : ℕ} {Ω : Set (Ed d)} {u : Ed d → ℝ}
    {g : Ed d → Fin d → ℝ} (c : ℝ) (h : HasWeakGradR Ω u g) :
    HasWeakGradR Ω (fun x => c * u x) (fun x i => c * g x i) := by
  intro i φ hφ hsupp hsub
  simp_rw [mul_assoc, integral_const_mul, h i φ hφ hsupp hsub]
  ring

theorem HasWeakGradC.add {d : ℕ} {Ω : Set (Ed d)} {u₁ u₂ : Ed d → ℂ}
    {g₁ g₂ : Ed d → Fin d → ℂ}
    (hu₁ : MemLp u₁ 2 (volume.restrict Ω)) (hu₂ : MemLp u₂ 2 (volume.restrict Ω))
    (hg₁ : ∀ i, MemLp (fun x => g₁ x i) 2 (volume.restrict Ω))
    (hg₂ : ∀ i, MemLp (fun x => g₂ x i) 2 (volume.restrict Ω))
    (h₁ : HasWeakGradC Ω u₁ g₁) (h₂ : HasWeakGradC Ω u₂ g₂) :
    HasWeakGradC Ω (fun x => u₁ x + u₂ x) (fun x i => g₁ x i + g₂ x i) := by
  intro i φ hφ hsupp hsub
  have hd_mem : MemLp (fun x => (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) 2 (volume.restrict Ω) :=
    ((Complex.continuous_ofReal.comp ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const)).memLp_of_hasCompactSupport
      ((hasCompactSupport_fderiv_apply hsupp i).comp_left Complex.ofReal_zero) (μ := volume)).restrict Ω
  have hφ_mem : MemLp (fun x => (φ x : ℂ)) 2 (volume.restrict Ω) :=
    ((Complex.continuous_ofReal.comp hφ.continuous).memLp_of_hasCompactSupport
      (hsupp.comp_left Complex.ofReal_zero) (μ := volume)).restrict Ω
  have hL1 : Integrable (fun x => u₁ x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) (volume.restrict Ω) :=
    hu₁.integrable_mul hd_mem
  have hL2 : Integrable (fun x => u₂ x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ)) (volume.restrict Ω) :=
    hu₂.integrable_mul hd_mem
  have hR1 : Integrable (fun x => g₁ x i * (φ x : ℂ)) (volume.restrict Ω) := (hg₁ i).integrable_mul hφ_mem
  have hR2 : Integrable (fun x => g₂ x i * (φ x : ℂ)) (volume.restrict Ω) := (hg₂ i).integrable_mul hφ_mem
  simp_rw [add_mul]
  rw [integral_add hL1 hL2, integral_add hR1 hR2, h₁ i φ hφ hsupp hsub, h₂ i φ hφ hsupp hsub]
  ring

theorem HasWeakGradC.smul {d : ℕ} {Ω : Set (Ed d)} {u : Ed d → ℂ}
    {g : Ed d → Fin d → ℂ} (c : ℂ) (h : HasWeakGradC Ω u g) :
    HasWeakGradC Ω (fun x => c * u x) (fun x i => c * g x i) := by
  intro i φ hφ hsupp hsub
  simp_rw [mul_assoc, integral_const_mul, h i φ hφ hsupp hsub]
  ring

/-- Genuine `C^∞` multiplier product rule proved directly from the distributional weak gradient
(used unconditionally in Theorem 4(b) for transverse coordinates and gauge shifts `e^{-i η}`). -/
theorem HasWeakGradC.mul_contDiff_complex {d : ℕ} {Ω : Set (Ed d)}
    {u : Ed d → ℂ} {g : Ed d → Fin d → ℂ}
    (hu : MemLp u 2 (volume.restrict Ω))
    (hg : ∀ i, MemLp (fun x => g x i) 2 (volume.restrict Ω))
    (h : HasWeakGradC Ω u g)
    (f : Ed d → ℝ) (hf : ContDiff ℝ (⊤ : ℕ∞) f) :
    HasWeakGradC Ω (fun x => (f x : ℂ) * u x)
      (fun x i => (fderiv ℝ f x (EuclideanSpace.single i 1) : ℂ) * u x + (f x : ℂ) * g x i) := by
  intro i φ hφ hsupp hsub
  have hfφ : ContDiff ℝ (⊤ : ℕ∞) (fun x => f x * φ x) := hf.mul hφ
  have hsupp_mul : HasCompactSupport (fun x => f x * φ x) := hsupp.mul_left
  have hsub_mul : tsupport (fun x => f x * φ x) ⊆ Ω :=
    (tsupport_mul_subset_right (f := f) (g := φ)).trans hsub
  have hderiv : ∀ x : Ed d,
      fderiv ℝ (fun y => f y * φ y) x (EuclideanSpace.single i 1) =
        fderiv ℝ f x (EuclideanSpace.single i 1) * φ x +
        f x * fderiv ℝ φ x (EuclideanSpace.single i 1) := by
    intro x
    have hmul : HasFDerivAt (fun y => f y * φ y)
        (f x • fderiv ℝ φ x + φ x • fderiv ℝ f x) x :=
      (hf.differentiable (by simp) x).hasFDerivAt.mul (hφ.differentiable (by simp) x).hasFDerivAt
    rw [hmul.fderiv]
    change f x * fderiv ℝ φ x (EuclideanSpace.single i 1) +
        φ x * fderiv ℝ f x (EuclideanSpace.single i 1) = _
    ring
  have hweak := h i (fun x => f x * φ x) hfφ hsupp_mul hsub_mul
  have hterm1 : MemLp (fun x => ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) 2 (volume.restrict Ω) := by
    have hc : Continuous (fun x => ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (((hf.continuous_fderiv (by simp)).clm_apply continuous_const).mul hφ.continuous)
    have hcs : HasCompactSupport (fun x => ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) :=
      (hsupp.mul_left (f := fun x => fderiv ℝ f x (EuclideanSpace.single i 1))).comp_left Complex.ofReal_zero
    exact (hc.memLp_of_hasCompactSupport hcs (μ := volume)).restrict Ω
  have hterm2 : MemLp (fun x => ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) 2 (volume.restrict Ω) := by
    have hc : Continuous (fun x => ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp
        (hf.continuous.mul ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const))
    have hcs : HasCompactSupport (fun x => ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) :=
      ((hasCompactSupport_fderiv_apply hsupp i).mul_left (f := f)).comp_left Complex.ofReal_zero
    exact (hc.memLp_of_hasCompactSupport hcs (μ := volume)).restrict Ω
  have hterm3 : MemLp (fun x => ((f x * φ x : ℝ) : ℂ)) 2 (volume.restrict Ω) := by
    have hc : Continuous (fun x => ((f x * φ x : ℝ) : ℂ)) :=
      Complex.continuous_ofReal.comp (hf.continuous.mul hφ.continuous)
    have hcs : HasCompactSupport (fun x => ((f x * φ x : ℝ) : ℂ)) :=
      hsupp_mul.comp_left Complex.ofReal_zero
    exact (hc.memLp_of_hasCompactSupport hcs (μ := volume)).restrict Ω
  have hI1 : Integrable (fun x => u x * ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) (volume.restrict Ω) :=
    hu.integrable_mul hterm1
  have hI2 : Integrable (fun x => u x * ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) (volume.restrict Ω) :=
    hu.integrable_mul hterm2
  have hI3 : Integrable (fun x => g x i * ((f x * φ x : ℝ) : ℂ)) (volume.restrict Ω) :=
    (hg i).integrable_mul hterm3
  have hLHS : ∫ x in Ω, u x * (fderiv ℝ (fun y => f y * φ y) x (EuclideanSpace.single i 1) : ℂ) =
      (∫ x in Ω, u x * ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) +
      (∫ x in Ω, u x * ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) := by
    rw [← integral_add hI1 hI2]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only; rw [hderiv x]; push_cast; ring
  have hRHS : ∫ x in Ω, ((fderiv ℝ f x (EuclideanSpace.single i 1) : ℂ) * u x + (f x : ℂ) * g x i) * (φ x : ℂ) =
      (∫ x in Ω, u x * ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) +
      (∫ x in Ω, g x i * ((f x * φ x : ℝ) : ℂ)) := by
    rw [← integral_add hI1 hI3]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    push_cast; ring
  have hgoal : ∫ x in Ω, (f x : ℂ) * u x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) =
      ∫ x in Ω, u x * ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ) := by
    refine integral_congr_ae (ae_of_all _ fun x => ?_); push_cast; ring
  rw [hLHS] at hweak
  rw [hRHS, hgoal]
  have hsum : (∫ x in Ω, u x * ((f x * fderiv ℝ φ x (EuclideanSpace.single i 1) : ℝ) : ℂ)) +
      ((∫ x in Ω, u x * ((fderiv ℝ f x (EuclideanSpace.single i 1) * φ x : ℝ) : ℂ)) +
       (∫ x in Ω, g x i * ((f x * φ x : ℝ) : ℂ))) = 0 := by
    have h1 := hweak
    linear_combination h1
  exact eq_neg_of_add_eq_zero_left hsum

/-- Restriction of a distributional weak gradient to a measurable subset `U ⊆ Ω` (Theorem 3(b)). -/
theorem HasWeakGradC.restrict {d : ℕ} {U Ω : Set (Ed d)} (hΩ_meas : MeasurableSet Ω) (hU : U ⊆ Ω)
    {u : Ed d → ℂ} {g : Ed d → Fin d → ℂ} (h : HasWeakGradC Ω u g) :
    HasWeakGradC U u g := by
  intro i φ hφ hsupp hsub
  have h1 := h i φ hφ hsupp (hsub.trans hU)
  have hL : ∫ x in U, u x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) =
      ∫ x in Ω, u x * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) := by
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ_meas.nullMeasurableSet hU ?_
    refine ae_of_all _ fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun hmem => hx.2 (hsub hmem)
    have hzero : fderiv ℝ φ x = 0 := by
      have hev : φ =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := notMem_tsupport_iff_eventuallyEq.mp hnot
      rw [hev.fderiv_eq, fderiv_const_apply]
    simp [hzero]
  have hR : ∫ x in U, g x i * (φ x : ℂ) = ∫ x in Ω, g x i * (φ x : ℂ) := by
    symm
    refine setIntegral_eq_of_subset_of_ae_sdiff_eq_zero hΩ_meas.nullMeasurableSet hU ?_
    refine ae_of_all _ fun x hx => ?_
    have hnot : x ∉ tsupport φ := fun hmem => hx.2 (hsub hmem)
    simp [image_eq_zero_of_notMem_tsupport hnot]
  rw [hL, hR]
  exact h1

end SuperconductorCurrentLaw
