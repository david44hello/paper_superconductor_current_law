-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem6
public import SuperconductorCurrentLaw.Theorem6_TDGL_PartA
public import SuperconductorCurrentLaw.Theorem6_TDGL_PartB
public import SuperconductorCurrentLaw.Theorem5
public import SuperconductorCurrentLaw.Theorem5b_CircleSpec
public import SuperconductorCurrentLaw.Theorem4c_Barrier
public import SuperconductorCurrentLaw.WeakTime
public import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp

/-!
# Concrete 3D Examples and Non-Vacuity Witnesses

Constructs explicit, compiled 3D objects and calculations checking core definitions and examples:
1. **3D Box Domain `box3D L W H`** (`IsOpen`, `IsBounded`, `IsConnected`, finite volume).
2. **Concrete `GLDomain 3`, `GLCoeffs 3`, and zero-surface consistency `TraceOp`** (`surf = 0`)
   for homogeneous isotropic zero-field GL (`M = I, α = β = 1, A = 0`).
3. **Genuine `WeakH1LinfC (box3D L W H)` depairing Bloch wave**
   `ψ(x) = √(2/3) exp(i x₀ / √3)` with genuine distributional `HasWeakGradC` proved directly from Mathlib.
4. **Depairing current calculation**: proves `periodicCurrent = (2 / (3√3)) * A` given `Vol = A * L`
   (does not verify the GL equation).
5. **Additional concrete witnesses**: Theorem 4(b) strict anisotropy separation (`γ = 5, ϑ = π/4`),
   pointwise magnetic-Floquet periodicity, 1D thin-ring half-flux eigenvalue (`R = 1/3, α = 1/2`,
   giving `9/4 > 1`), and a non-constant periodic harmonic `HasWeakTimeDeriv` trajectory.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Concrete 3D Open Box `(0, L) × (0, W) × (0, H)` -/

/-- Open 3D rectangular wire `Ω = (0, L) × (0, W) × (0, H) ⊆ ℝ³`. -/
def box3D (L W H : ℝ) : Set E3 :=
  { x : E3 | x 0 ∈ Ioo 0 L ∧ x 1 ∈ Ioo 0 W ∧ x 2 ∈ Ioo 0 H }

theorem isOpen_box3D (L W H : ℝ) : IsOpen (box3D L W H) := by
  have h0 : IsOpen { x : E3 | x 0 ∈ Ioo 0 L } := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 0)
  have h1 : IsOpen { x : E3 | x 1 ∈ Ioo 0 W } := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 1)
  have h2 : IsOpen { x : E3 | x 2 ∈ Ioo 0 H } := isOpen_Ioo.preimage (PiLp.continuous_apply 2 _ 2)
  exact h0.inter (h1.inter h2)

theorem isBounded_box3D {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) :
    Bornology.IsBounded (box3D L W H) := by
  refine (Metric.isBounded_closedBall (x := (0 : E3)) (r := L + W + H)).subset ?_
  intro x ⟨hx0, hx1, hx2⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  have hnorm : ‖x‖ ^ 2 = x 0 ^ 2 + x 1 ^ 2 + x 2 ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp [Fin.sum_univ_three, Real.norm_eq_abs, sq_abs]
  have hle : ‖x‖ ^ 2 ≤ (L + W + H) ^ 2 := by
    rw [hnorm]
    nlinarith [hx0.1, hx0.2, hx1.1, hx1.2, hx2.1, hx2.2]
  nlinarith [norm_nonneg x]

theorem isConvex_box3D (L W H : ℝ) : Convex ℝ (box3D L W H) := by
  intro x ⟨hx0, hx1, hx2⟩ y ⟨hy0, hy1, hy2⟩ a b ha hb hab
  have hcomb_gt : ∀ {u v : ℝ}, 0 < u → 0 < v → 0 < a * u + b * v := by
    intro u v hu hv
    rcases eq_or_lt_of_le ha with rfl | ha'
    · have hb1 : b = 1 := by linarith
      rw [hb1]; linarith
    · nlinarith
  have hcomb_lt : ∀ {u v B : ℝ}, u < B → v < B → a * u + b * v < B := by
    intro u v B hu hv
    have h1 : 0 < a * (B - u) + b * (B - v) := hcomb_gt (by linarith) (by linarith)
    have h2 : a * (B - u) + b * (B - v) = B - (a * u + b * v) := by linear_combination B * hab
    linarith
  exact ⟨⟨hcomb_gt hx0.1 hy0.1, hcomb_lt hx0.2 hy0.2⟩,
         ⟨hcomb_gt hx1.1 hy1.1, hcomb_lt hx1.2 hy1.2⟩,
         ⟨hcomb_gt hx2.1 hy2.1, hcomb_lt hx2.2 hy2.2⟩⟩

theorem isConnected_box3D {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) :
    IsConnected (box3D L W H) := by
  refine ⟨⟨WithLp.toLp 2 ![L / 2, W / 2, H / 2], ?_⟩, (isConvex_box3D L W H).isPreconnected⟩
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ⟨?_, ?_⟩⟩ <;>
    simp only [WithLp.ofLp_toLp, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] <;>
    linarith

theorem volume_box3D_ne_top {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) :
    volume (box3D L W H) ≠ ⊤ :=
  (isBounded_box3D hL hW hH).measure_lt_top.ne

/-- Concrete 3D box `GLDomain 3` with insulating walls (`Γ₀ = Γ₁ = Γ_R = ∅`, closed/periodic). -/
noncomputable def boxDomain {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) : GLDomain 3 where
  Ω := box3D L W H
  isOpen_Ω := isOpen_box3D L W H
  isBounded_Ω := isBounded_box3D hL hW hH
  isConnected_Ω := isConnected_box3D hL hW hH
  vol_ne_top := volume_box3D_ne_top hL hW hH
  surf := 0
  Γ₀ := ∅
  Γ₁ := ∅
  Γ_N := frontier (box3D L W H)
  Γ_R := ∅
  meas_Γ₀ := MeasurableSet.empty
  meas_Γ₁ := MeasurableSet.empty
  meas_Γ_N := isClosed_frontier.measurableSet
  meas_Γ_R := MeasurableSet.empty
  disj_01 := disjoint_empty _
  b := fun _ => 1
  b_min := 1
  b_min_pos := zero_lt_one
  b_meas := aestronglyMeasurable_const
  b_ae_ge := ae_of_all _ fun _ => le_rfl

/-- Concrete homogeneous isotropic zero-field `GLCoeffs 3` (`M = I, α = β = 1, A = 0`). -/
noncomputable def boxCoeffs (L W H : ℝ) : GLCoeffs 3 (box3D L W H) where
  M := fun _ => 1
  m_min := 1
  m_max := 1
  m_min_pos := zero_lt_one
  m_le := le_rfl
  M_meas := fun _ _ => aestronglyMeasurable_const
  M_elliptic := ae_of_all _ fun _ =>
    ⟨fun i j => by simp [Matrix.one_apply, eq_comm],
     fun ξ => by rw [matNormSqR_one]; exact ⟨by linarith, by linarith⟩⟩
  α := fun _ => 1
  α_bound := 1
  α_bound_nonneg := zero_le_one
  α_meas := aestronglyMeasurable_const
  α_ae_le := ae_of_all _ fun _ => by norm_num
  β := fun _ => 1
  β_min := 1
  β_max := 1
  β_min_pos := zero_lt_one
  β_meas := aestronglyMeasurable_const
  β_ae_bounds := ae_of_all _ fun _ => ⟨le_rfl, le_rfl⟩
  A := fun _ _ => 0
  A_bound := 0
  A_bound_nonneg := le_rfl
  A_meas := fun _ => aestronglyMeasurable_const
  A_ae_le := fun _ => ae_of_all _ fun _ => by simp

/-! ## 2. Genuine `WeakH1LinfC` Depairing Bloch Wave Witness on `box3D` -/

/-- Exact 3D depairing Bloch wave `ψ(x) = √(2/3) exp(i x₀ / √3)` as a genuine `WeakH1LinfC`
on `box3D L W H` with proved distributional weak gradient `HasWeakGradC`! -/
noncomputable def depairingBlochWave {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) :
    WeakH1LinfC (box3D L W H) := by
  let k : ℝ := 1 / Real.sqrt 3
  let amp : ℝ := Real.sqrt (2 / 3)
  let c_amp : WeakH1LinfC (box3D L W H) := (WeakH1LinfR.const (volume_box3D_ne_top hL hW hH) amp).toC
  let fcos : E3 → ℝ := fun x => Real.cos (k * x 0)
  let fsin : E3 → ℝ := fun x => Real.sin (k * x 0)
  have hproj : ContDiff ℝ (⊤ : ℕ∞) (fun x : E3 => k * x 0) :=
    contDiff_const.mul (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).contDiff
  have hcos_s : ContDiff ℝ (⊤ : ℕ∞) fcos := Real.contDiff_cos.comp hproj
  have hsin_s : ContDiff ℝ (⊤ : ℕ∞) fsin := Real.contDiff_sin.comp hproj
  have hproj_fd : ∀ (x : E3) (i : Fin 3), fderiv ℝ (fun y : E3 => k * y 0) x (EuclideanSpace.single i 1) =
      if i = 0 then k else 0 := by
    intro x i
    have h1 : HasFDerivAt (fun y : E3 => k * y 0) (k • PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0) x :=
      (PiLp.proj (𝕜 := ℝ) 2 (fun _ : Fin 3 => ℝ) 0).hasFDerivAt.const_mul k
    rw [h1.fderiv]
    change k * (EuclideanSpace.single i (1 : ℝ) 0) = _
    simp [EuclideanSpace.single, eq_comm]
  have hcos_fd : ∀ (x : E3) (i : Fin 3), fderiv ℝ fcos x (EuclideanSpace.single i 1) =
      -Real.sin (k * x 0) * (if i = 0 then k else 0) := by
    intro x i
    have h1 := ((Real.hasDerivAt_cos (k * x 0)).comp_hasFDerivAt x (hproj.differentiable (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Real.cos ∘ fun y : E3 => k * y 0) x) (EuclideanSpace.single i 1) = _
    rw [h1]; change (-Real.sin (k * x 0)) * (fderiv ℝ (fun y : E3 => k * y 0) x (EuclideanSpace.single i 1)) = _
    rw [hproj_fd x i]
  have hsin_fd : ∀ (x : E3) (i : Fin 3), fderiv ℝ fsin x (EuclideanSpace.single i 1) =
      Real.cos (k * x 0) * (if i = 0 then k else 0) := by
    intro x i
    have h1 := ((Real.hasDerivAt_sin (k * x 0)).comp_hasFDerivAt x (hproj.differentiable (by simp) x).hasFDerivAt).fderiv
    change (fderiv ℝ (Real.sin ∘ fun y : E3 => k * y 0) x) (EuclideanSpace.single i 1) = _
    rw [h1]; change (Real.cos (k * x 0)) * (fderiv ℝ (fun y : E3 => k * y 0) x (EuclideanSpace.single i 1)) = _
    rw [hproj_fd x i]
  have hvol : IsFiniteMeasure (volume.restrict (box3D L W H)) := ⟨by simp [(volume_box3D_ne_top hL hW hH).lt_top]⟩
  have hw1 := c_amp.hasGrad.mul_contDiff_complex c_amp.memLp_val c_amp.memLp_grad fcos hcos_s
  have hw2 := (c_amp.hasGrad.mul_contDiff_complex c_amp.memLp_val c_amp.memLp_grad fsin hsin_s).smul Complex.I
  have hm1 : MemLp (fun x => (fcos x : ℂ) * c_amp.val x) 2 (volume.restrict (box3D L W H)) :=
    MemLp.of_bound ((Complex.continuous_ofReal.comp hcos_s.continuous).aestronglyMeasurable.mul c_amp.memLp_val.aestronglyMeasurable)
      amp (ae_of_all _ fun x => by
        change ‖(Real.cos (k * x 0) : ℂ) * (amp : ℂ)‖ ≤ amp
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_cos_le_one _))
  have hm2 : MemLp (fun x => Complex.I * ((fsin x : ℂ) * c_amp.val x)) 2 (volume.restrict (box3D L W H)) :=
    (MemLp.of_bound ((Complex.continuous_ofReal.comp hsin_s.continuous).aestronglyMeasurable.mul c_amp.memLp_val.aestronglyMeasurable)
      amp (ae_of_all _ fun x => by
        change ‖(Real.sin (k * x 0) : ℂ) * (amp : ℂ)‖ ≤ amp
        rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.abs_sin_le_one _))).const_mul Complex.I
  have hmg1 : ∀ i, MemLp (fun x => (fderiv ℝ fcos x (EuclideanSpace.single i 1) : ℂ) * c_amp.val x + (fcos x : ℂ) * c_amp.grad x i)
      2 (volume.restrict (box3D L W H)) := by
    intro i; simp_rw [hcos_fd]
    refine MemLp.of_bound ?_ (|k| * amp) ?_
    · exact (((Complex.continuous_ofReal.comp ((Real.continuous_sin.neg.comp hproj.continuous).mul continuous_const)).aestronglyMeasurable.mul
        c_amp.memLp_val.aestronglyMeasurable).add
        ((Complex.continuous_ofReal.comp hcos_s.continuous).aestronglyMeasurable.mul (c_amp.memLp_grad i).aestronglyMeasurable))
    · refine ae_of_all _ fun x => ?_
      have hg0 : c_amp.grad x i = 0 := rfl
      rw [hg0, mul_zero, add_zero]
      change ‖((-Real.sin (k * x 0) * (if i = 0 then k else 0) : ℝ) : ℂ) * (amp : ℂ)‖ ≤ |k| * amp
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_neg,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      have hif : |if i = 0 then k else 0| ≤ |k| := by split_ifs <;> simp
      have h1 : |Real.sin (k * x 0)| * |if i = 0 then k else 0| ≤ |k| :=
        le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_sin_le_one _)) hif
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  have hmg2 : ∀ i, MemLp (fun x => Complex.I * ((fderiv ℝ fsin x (EuclideanSpace.single i 1) : ℂ) * c_amp.val x + (fsin x : ℂ) * c_amp.grad x i))
      2 (volume.restrict (box3D L W H)) := by
    intro i; simp_rw [hsin_fd]
    refine (MemLp.of_bound ?_ (|k| * amp) ?_).const_mul Complex.I
    · exact (((Complex.continuous_ofReal.comp ((Real.continuous_cos.comp hproj.continuous).mul continuous_const)).aestronglyMeasurable.mul
        c_amp.memLp_val.aestronglyMeasurable).add
        ((Complex.continuous_ofReal.comp hsin_s.continuous).aestronglyMeasurable.mul (c_amp.memLp_grad i).aestronglyMeasurable))
    · refine ae_of_all _ fun x => ?_
      have hg0 : c_amp.grad x i = 0 := rfl
      rw [hg0, mul_zero, add_zero]
      change ‖((Real.cos (k * x 0) * (if i = 0 then k else 0) : ℝ) : ℂ) * (amp : ℂ)‖ ≤ |k| * amp
      rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul,
          abs_of_nonneg (Real.sqrt_nonneg _)]
      have hif : |if i = 0 then k else 0| ≤ |k| := by split_ifs <;> simp
      have h1 : |Real.cos (k * x 0)| * |if i = 0 then k else 0| ≤ |k| :=
        le_trans (mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)) hif
      exact mul_le_mul_of_nonneg_right h1 (Real.sqrt_nonneg _)
  exact {
    val := fun x => (amp : ℂ) * Complex.exp (Complex.I * ((k * x 0 : ℝ) : ℂ))
    grad := fun x i => if i = 0 then Complex.I * (k : ℂ) * ((amp : ℂ) * Complex.exp (Complex.I * ((k * x 0 : ℝ) : ℂ))) else 0
    memLp_val := by
      convert hm1.add hm2 using 1; ext x; simp only [Pi.add_apply]
      rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      change (amp : ℂ) * ((fcos x : ℂ) + (fsin x : ℂ) * Complex.I) = (fcos x : ℂ) * (amp : ℂ) + Complex.I * ((fsin x : ℂ) * (amp : ℂ))
      ring
    memLp_grad := fun i => by
      convert (hmg1 i).add (hmg2 i) using 1; ext x; simp only [Pi.add_apply]
      rw [hcos_fd x i, hsin_fd x i]
      have hexp : Complex.exp (Complex.I * ((k * x 0 : ℝ) : ℂ)) = (fcos x : ℂ) + (fsin x : ℂ) * Complex.I := by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      rw [hexp]
      have hg0 : c_amp.grad x i = 0 := rfl
      rw [hg0, mul_zero, add_zero, mul_zero, add_zero]
      change _ = ((-Real.sin (k * x 0) * (if i = 0 then k else 0) : ℝ) : ℂ) * (amp : ℂ) +
        Complex.I * (((Real.cos (k * x 0) * (if i = 0 then k else 0) : ℝ) : ℂ) * (amp : ℂ))
      split_ifs
      · simp only [Complex.ofReal_mul, Complex.ofReal_neg]
        change Complex.I * ↑k * (↑amp * (↑(Real.cos (k * x 0)) + ↑(Real.sin (k * x 0)) * Complex.I)) = _
        linear_combination Complex.I_sq * (↑(Real.sin (k * x 0)) * ↑k * ↑amp)
      · simp
    hasGrad := by
      have h := hw1.add hm1 hm2 hmg1 hmg2 hw2
      intro i φ hφ hsupp hsub
      have h1 := h i φ hφ hsupp hsub
      have hexp : ∀ x : E3, Complex.exp (Complex.I * ((k * x 0 : ℝ) : ℂ)) = (fcos x : ℂ) + (fsin x : ℂ) * Complex.I := fun x => by
        rw [mul_comm Complex.I, Complex.exp_mul_I, ← Complex.ofReal_cos, ← Complex.ofReal_sin]
      have hL : ∫ x in box3D L W H, (amp : ℂ) * Complex.exp (Complex.I * ((k * x 0 : ℝ) : ℂ)) * (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) =
          ∫ x in box3D L W H, ((fcos x : ℂ) * c_amp.val x + Complex.I * ((fsin x : ℂ) * c_amp.val x)) *
            (fderiv ℝ φ x (EuclideanSpace.single i 1) : ℂ) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [hexp x]
        change (amp : ℂ) * ((fcos x : ℂ) + (fsin x : ℂ) * Complex.I) * _ = ((fcos x : ℂ) * (amp : ℂ) + Complex.I * ((fsin x : ℂ) * (amp : ℂ))) * _
        ring
      have hR : ∫ x in box3D L W H, (if i = 0 then Complex.I * (k : ℂ) * ((amp : ℂ) * Complex.exp (Complex.I * ((k * x 0 : ℝ) : ℂ))) else 0) * (φ x : ℂ) =
          ∫ x in box3D L W H, (((fderiv ℝ fcos x (EuclideanSpace.single i 1) : ℂ) * c_amp.val x + (fcos x : ℂ) * c_amp.grad x i) +
            Complex.I * ((fderiv ℝ fsin x (EuclideanSpace.single i 1) : ℂ) * c_amp.val x + (fsin x : ℂ) * c_amp.grad x i)) * (φ x : ℂ) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        dsimp only; rw [hcos_fd x i, hsin_fd x i, hexp x]
        have hg0 : c_amp.grad x i = 0 := rfl
        rw [hg0, mul_zero, add_zero, mul_zero, add_zero]
        change _ = (((-Real.sin (k * x 0) * (if i = 0 then k else 0) : ℝ) : ℂ) * (amp : ℂ) +
          Complex.I * (((Real.cos (k * x 0) * (if i = 0 then k else 0) : ℝ) : ℂ) * (amp : ℂ))) * (φ x : ℂ)
        split_ifs
        · simp only [Complex.ofReal_mul, Complex.ofReal_neg]
          change Complex.I * ↑k * (↑amp * (↑(Real.cos (k * x 0)) + ↑(Real.sin (k * x 0)) * Complex.I)) * ↑(φ x) = _
          linear_combination Complex.I_sq * (↑(Real.sin (k * x 0)) * ↑k * ↑amp * ↑(φ x))
        · simp
      rw [hL, hR]; exact h1
    bound := amp
    bound_nonneg := Real.sqrt_nonneg _
    ae_le := ae_of_all _ fun x => by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _),
          mul_comm Complex.I, Complex.norm_exp_ofReal_mul_I, mul_one]
  }

/-- **Exact `1.000000` Attainment Witness (Theorems 1(d) & 2(a))**: On the 3D box `box3D L W H`
of volume `L * A`, the genuine `WeakH1LinfC` depairing Bloch wave `depairingBlochWave` carries
exact periodic current `I = (2 / (3√3)) * A`! -/
theorem witness_depairing_exact_attainment {L W H A : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H)
    (hVol : (volume (box3D L W H)).toReal = A * L) :
    periodicCurrent (box3D L W H) L ![1, 0, 0] (fun _ => 1) (fun _ _ => 0)
      (depairingBlochWave hL hW hH).toWeakH1C = (2 / (3 * Real.sqrt 3)) * A := by
  unfold periodicCurrent
  have hpt : ∀ x : E3, vecDotR ![1, 0, 0] (supercurrent (fun _ => 1) (fun _ _ => 0)
      (depairingBlochWave hL hW hH).val (depairingBlochWave hL hW hH).grad x) = 2 / (3 * Real.sqrt 3) := by
    intro x
    unfold vecDotR supercurrent covGrad
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
      Matrix.one_apply, ite_true, one_mul, zero_mul, add_zero, Complex.ofReal_zero, mul_zero, sub_zero]
    have h01 : (0 : Fin 3) ≠ 1 := by decide
    have h02 : (0 : Fin 3) ≠ 2 := by decide
    simp only [h01, h02, ite_false, zero_mul, add_zero]
    have hbloch := (thm_master_d_bloch_current (x 0)).2
    have harg : (1 / Real.sqrt 3) * x 0 = x 0 / Real.sqrt 3 := by ring
    unfold depairingBlochWave
    simp only [ite_true, harg]
    exact hbloch
  simp_rw [hpt]
  rw [setIntegral_const, smul_eq_mul, Measure.real, hVol]
  field_simp [hL.ne']

/-- **Concrete Witness for Theorem 4(b) Strict Separation**: YBCO anisotropy `γ = 5` at `ϑ = π/4`
strictly separates the insulated-wire ceiling from the transversely periodic sheet ceiling. -/
theorem witness_anisotropy_ybco :
    1 / Real.sqrt (Real.cos (Real.pi / 4) ^ 2 + (5 : ℝ) ^ 2 * Real.sin (Real.pi / 4) ^ 2) <
    Real.sqrt (Real.cos (Real.pi / 4) ^ 2 + (5 : ℝ)⁻¹ ^ 2 * Real.sin (Real.pi / 4) ^ 2) :=
  thm_inhom_b_strict_separation (by norm_num)
    (by rw [Real.sin_pi_div_four]; positivity)
    (by rw [Real.cos_pi_div_four]; positivity)

/-! ## 3. Trace Consistency, Floquet, Thin-Ring Spectrum, and Weak-Time Witnesses -/

/-- Degenerate zero-surface (`surf = 0`) consistency witness for `TraceOp` on `boxDomain hL hW hH`,
showing the `TraceOp` type and `provedSobolevCalculus` are inhabited. -/
noncomputable def boxTraceOp {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) :
    TraceOp (boxDomain hL hW hH) where
  traceC := fun _ _ => 0
  traceR := fun _ _ => 0
  memLp_traceC := fun _ => MemLp.zero
  memLp_traceR := fun _ => MemLp.zero
  traceC_add := fun _ _ _ _ => by simp [boxDomain]
  traceC_smul := fun _ _ _ _ => by simp [boxDomain]
  traceR_add := fun _ _ _ _ => by simp [boxDomain]
  traceR_smul := fun _ _ _ _ => by simp [boxDomain]
  traceR_const := fun _ _ _ => by simp [boxDomain]
  trace_ofReal := fun _ _ _ => by simp [boxDomain]
  traceC_conj := fun _ _ _ => by simp [boxDomain]
  traceC_re := fun _ _ _ => by simp [boxDomain]
  traceC_mul := fun _ _ _ _ => by simp [boxDomain]
  traceC_mul_contDiff := fun _ _ _ _ _ => by simp [boxDomain]
  traceR_compC1 := fun _ _ _ _ _ _ _ => by simp [boxDomain]
  traceR_posPart := fun _ _ _ => by simp [boxDomain]

/-- **Concrete Magnetic-Floquet Periodicity Witness (Theorems 2(a) & 4(b))**:
The genuine `WeakH1LinfC` depairing Bloch wave `ψ(x) = √(2/3) exp(i x₀ / √3)` satisfies
exact Floquet periodicity `ψ(x + L e₀) = exp(i L / √3) ψ(x)` at EVERY point `x ∈ ℝ³`! -/
theorem witness_floquet_pointwise {L W H : ℝ} (hL : 0 < L) (hW : 0 < W) (hH : 0 < H) (x : E3) :
    (depairingBlochWave hL hW hH).val (x + WithLp.toLp 2 (fun i : Fin 3 => L * (![1, 0, 0] : Fin 3 → ℝ) i)) =
      Complex.exp (Complex.I * ((L / Real.sqrt 3 : ℝ) : ℂ)) * (depairingBlochWave hL hW hH).val x := by
  unfold depairingBlochWave
  dsimp only
  have hx0 : (x + WithLp.toLp 2 (fun i : Fin 3 => L * (![1, 0, 0] : Fin 3 → ℝ) i)) 0 = x 0 + L := by
    simp [Matrix.cons_val_zero]
  rw [hx0]
  have harg : Complex.I * (((1 / Real.sqrt 3) * (x 0 + L) : ℝ) : ℂ) =
      Complex.I * ((L / Real.sqrt 3 : ℝ) : ℂ) + Complex.I * (((1 / Real.sqrt 3) * x 0 : ℝ) : ℂ) := by
    push_cast; ring
  rw [harg, Complex.exp_add]; ring

/-- **Concrete Little–Parks Half-Flux Thin-Ring Spectrum Witness (Theorem 5(b))**:
For radius `R = 1 / 3 < 1 / 2` at half-flux quantum `α = 1 / 2`, the 1D thin-ring ground
eigenvalue `thinRingLambda (1/3) (1/2) = 9/4 > 1`, strictly exceeding `α_bulk = 1`! -/
theorem witness_thinRing_half_flux_spectrum :
    thinRingLambda (1 / 3) (1 / 2) = 9 / 4 ∧ 1 < thinRingLambda (1 / 3) (1 / 2) := by
  have hspec := thinRing_spectrum_eq (R := (1 / 3 : ℝ)) (by norm_num) (1 / 2)
  have hdist : distInt (1 / 2 : ℝ) = 1 / 2 := by
    unfold distInt
    have hround : round (1 / 2 : ℝ) = 1 := by
      rw [round_eq]; norm_num
    rw [hround]; norm_num
  rw [hdist] at hspec
  have hval : thinRingLambda (1 / 3) (1 / 2) = 9 / 4 := by
    rw [hspec]; norm_num
  exact ⟨hval, by rw [hval]; norm_num⟩

/-- **Concrete Non-Constant `HasWeakTimeDeriv` Witness (Theorem 6)**:
The harmonic trajectory `u(t) = cos(2πt / T)` with derivative
`u'(t) = -(2π / T) sin(2πt / T)` satisfies genuine distributional `HasWeakTimeDeriv T u u'`
with matching endpoints `u(T) = u(0)` and midpoint `u(T/2) = -1`. -/
theorem witness_weakTime_harmonic {T : ℝ} (hT : 0 < T) :
    let ω : ℝ := 2 * Real.pi / T
    let u : ℝ → ℝ := fun t => Real.cos (ω * t)
    let u' : ℝ → ℝ := fun t => -ω * Real.sin (ω * t)
    HasWeakTimeDeriv T u u' ∧ u T = u 0 ∧ u (T / 2) = -1 := by
  intro ω u u'
  have hu_cont : Continuous u := Real.continuous_cos.comp (continuous_const.mul continuous_id)
  have hu'_cont : Continuous u' := continuous_const.mul (Real.continuous_sin.comp (continuous_const.mul continuous_id))
  have hfin : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  have hmem_u : MemLp u 2 (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound hu_cont.aestronglyMeasurable 1 (ae_of_all _ fun t => by
      rw [Real.norm_eq_abs]; exact Real.abs_cos_le_one _)
  have hmem_u' : MemLp u' 2 (volume.restrict (Ioo 0 T)) :=
    MemLp.of_bound hu'_cont.aestronglyMeasurable |ω| (ae_of_all _ fun t => by
      dsimp only [u']; rw [Real.norm_eq_abs, abs_mul, abs_neg]
      exact mul_le_of_le_one_right (abs_nonneg _) (Real.abs_sin_le_one _))
  refine ⟨?_, ?_, ?_⟩
  · intro η hη hcη hsη
    have hη0 : η 0 = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsη h).1.false
    have hηT : η T = 0 := image_eq_zero_of_notMem_tsupport fun h => (hsη h).2.false
    have hη_d : ∀ t : ℝ, HasDerivAt η (deriv η t) t := fun t => (hη.differentiable (by simp) t).hasDerivAt
    have hu_d : ∀ t : ℝ, HasDerivAt u (u' t) t := fun t => by
      have h1 : HasDerivAt (fun s => ω * s) ω t := by simpa using (hasDerivAt_id t).const_mul ω
      have h2 := h1.cos
      simpa only [u, u', mul_comm ω, neg_mul] using h2
    have hibp := intervalIntegral.integral_mul_deriv_eq_deriv_mul
      (fun t _ => hη_d t) (fun t _ => hu_d t)
      ((hη.continuous_deriv (by simp)).intervalIntegrable 0 T)
      (hu'_cont.intervalIntegrable 0 T)
    rw [hηT, hη0, zero_mul, zero_mul, sub_self, zero_sub] at hibp
    have hL : ∫ t in Ioo 0 T, deriv η t • u t = ∫ t in (0 : ℝ)..T, deriv η t * u t := by
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Ioc_eq_integral_Ioo]; rfl
    have hR : ∫ t in Ioo 0 T, η t • u' t = ∫ t in (0 : ℝ)..T, η t * u' t := by
      rw [intervalIntegral.integral_of_le hT.le, ← integral_Ioc_eq_integral_Ioo]; rfl
    rw [hL, hR]; linarith
  · dsimp only [u, ω]
    have h1 : 2 * Real.pi / T * T = 2 * Real.pi := by field_simp [hT.ne']
    rw [h1, mul_zero, Real.cos_two_pi, Real.cos_zero]
  · dsimp only [u, ω]
    have h1 : 2 * Real.pi / T * (T / 2) = Real.pi := by field_simp [hT.ne']
    rw [h1, Real.cos_pi]

end SuperconductorCurrentLaw
