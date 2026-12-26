-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.Theorem6
public import SuperconductorCurrentLaw.SobolevBridge
public import Mathlib.MeasureTheory.Function.L2Space
public import Mathlib.MeasureTheory.Integral.Prod
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Bochner–Sobolev $L^2$ Energy Identities and Temporal-Gauge Weak Time Differentiation (Theorem 6)

Provides the four $W^{1,1}(0, T)$ energy-differentiation engines used by Theorem 6(a)–(b),
all proved directly from `WeakTime.lean` (`HasWeakTimeDeriv`) and Mathlib with zero axioms:
1. `complex_L2_weight_energy_identity`:
   `2 ∫_0^T ∫ W(x) Re(ψ(t,x)* ∂_t ψ(t,x)) = ∫ W |ψ(T)|² - ∫ W |ψ(0)|²`
   (covers mass `W = 1`, collar mass `W = χ²`, quadratic potential `W = α`, and Robin energy `W = b⁻¹`).
2. `complex_L2_mat_energy_identity`:
   `2 ∫_0^T ∫ Re(u(t,x)* · M(x) ∂_t u(t,x)) = ∫ |u(T)|_M² - ∫ |u(0)|_M²`
   (covers the anisotropic kinetic energy `(1/2) ∫ |Dψ|_M²` in temporal gauge `u = e^{i Λ} Dψ`).
3. `complex_L2_quartic_energy_identity`:
   `4 ∫_0^T ∫ β(x) |ψ(t,x)|² Re(ψ(t,x)* ∂_t ψ(t,x)) = ∫ β |ψ(T)|⁴ - ∫ β |ψ(0)|⁴`
   (proved directly via `AbsolutelyContinuousOnInterval` + `HasDerivAt` for `F_4(t) = ∫ β |ψ(t)|⁴`).
4. `real_vec_L2_pairing_ftc`:
   `∫_0^T ∫ g(x) · σ(x) ∂_t A(t,x) = ∫ g · σ A(T) - ∫ g · σ A(0)`
   (kills the inductive flux derivative `(d/dt) ∫ ∇w · σ A(t)` in Theorem 6(a)).
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

/-! ## 1. Isometric Real-Hilbert Embeddings of `ℂ` and `Fin d → ℂ` -/

theorem inner_toR2 (z w : ℂ) : inner ℝ (toR2 z) (toR2 w) = (star z * w).re := by
  unfold toR2
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp [dotProduct, Fin.sum_univ_two, Complex.mul_re]
  ring

theorem norm_toR2_sq (z : ℂ) : ‖toR2 z‖ ^ 2 = ‖z‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toR2, mul_comm, Complex.star_def, Complex.mul_conj,
      Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem norm_toR2 (z : ℂ) : ‖toR2 z‖ = ‖z‖ := by
  have h := norm_toR2_sq z
  nlinarith [norm_nonneg (toR2 z), norm_nonneg z]

theorem toR2_sub (z w : ℂ) : toR2 (z - w) = toR2 z - toR2 w := by
  ext i; fin_cases i <;> simp [toR2]

theorem toR2_smul (r : ℝ) (z : ℂ) : toR2 ((r : ℂ) * z) = r • toR2 z := by
  ext i; fin_cases i <;> simp [toR2]

theorem continuous_toR2 : Continuous toR2 := by
  have h : toR2 = fun z : ℂ =>
      z.re • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
      z.im • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    ext z i; fin_cases i <;> simp [toR2, EuclideanSpace.single]
  rw [h]
  exact (Complex.continuous_re.smul continuous_const).add (Complex.continuous_im.smul continuous_const)

theorem memLp_toR2 {α : Type*} [MeasurableSpace α] {μ : Measure α} {f : α → ℂ}
    (hf : MemLp f 2 μ) : MemLp (fun x => toR2 (f x)) 2 μ :=
  hf.mono (continuous_toR2.comp_aestronglyMeasurable hf.aestronglyMeasurable)
    (ae_of_all _ fun x => by rw [norm_toR2])

theorem inner_toRVec {d : ℕ} (u v : Fin d → ℂ) :
    inner ℝ (toRVec u) (toRVec v) = ∑ i : Fin d, (star (u i) * v i).re := by
  unfold toRVec
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, WithLp.ofLp_toLp, Fintype.sum_prod_type, Fin.sum_univ_two,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [Complex.mul_re]; ring

theorem norm_toRVec_sq {d : ℕ} (v : Fin d → ℂ) :
    ‖toRVec v‖ ^ 2 = ∑ i : Fin d, ‖v i‖ ^ 2 := by
  rw [← real_inner_self_eq_norm_sq, inner_toRVec]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]

theorem memLp_toRVec {α : Type*} [MeasurableSpace α] {μ : Measure α} {d : ℕ}
    {v : α → Fin d → ℂ} (hv : ∀ i : Fin d, MemLp (fun x => v x i) 2 μ) :
    MemLp (fun x => toRVec (v x)) 2 μ := by
  have heq : (fun x => toRVec (v x)) =
      fun x => ∑ p : Fin d × Fin 2,
        (if p.2 = 0 then (v x p.1).re else (v x p.1).im) • EuclideanSpace.single p (1 : ℝ) := by
    ext x ⟨i, c⟩
    change (toRVec (v x)).ofLp (i, c) = (∑ p : Fin d × Fin 2,
      (if p.2 = 0 then (v x p.1).re else (v x p.1).im) • EuclideanSpace.single p (1 : ℝ)).ofLp (i, c)
    rw [WithLp.ofLp_sum, Finset.sum_apply]
    simp only [WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul, EuclideanSpace.single,
      WithLp.ofLp_toLp, Pi.single_apply]
    rw [Finset.sum_eq_single (i, c)]
    · simp [toRVec]
    · intro p _ hp; simp [hp, Ne.symm hp]
    · intro h; exact absurd (Finset.mem_univ _) h
  rw [heq]
  have hsum : ∀ (s : Finset (Fin d × Fin 2)),
      MemLp (fun x => ∑ p ∈ s, (if p.2 = 0 then (v x p.1).re else (v x p.1).im) • EuclideanSpace.single p (1 : ℝ)) 2 μ := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      have ha_m : MemLp (fun x => if a.2 = 0 then (v x a.1).re else (v x a.1).im) 2 μ := by
        split_ifs
        · exact memLp_re (hv a.1)
        · exact Complex.imCLM.comp_memLp' (hv a.1)
      have ha_v : MemLp (fun x => (if a.2 = 0 then (v x a.1).re else (v x a.1).im) • EuclideanSpace.single a (1 : ℝ)) 2 μ :=
        ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single a (1 : ℝ))).comp_memLp' ha_m
      exact ha_v.add ih
  exact hsum Finset.univ

/-! ## 2. Bounded Multiplication and Symmetric Matrix Operators on `L²` -/

theorem weightMulOp_memLp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (W : α → ℝ) {W_bd : ℝ} (hW_nn : 0 ≤ W_bd) (hW_m : AEStronglyMeasurable W μ)
    (hW_le : ∀ᵐ x ∂μ, |W x| ≤ W_bd) (u : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :
    MemLp (fun x => W x • u x) 2 μ := by
  refine ((Lp.memLp u).const_smul W_bd).mono (hW_m.smul (Lp.memLp u).aestronglyMeasurable) ?_
  filter_upwards [hW_le] with x hx
  rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, norm_smul, Real.norm_eq_abs, abs_of_nonneg hW_nn]
  exact mul_le_mul_of_nonneg_right hx (norm_nonneg _)

/-- Bounded symmetric multiplication operator `(L_W u)(x) = W(x) • u(x)` on `Lp (EuclideanSpace ℝ (Fin 2)) 2 μ`. -/
noncomputable def weightMulOp {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (W : α → ℝ) {W_bd : ℝ} (hW_nn : 0 ≤ W_bd) (hW_m : AEStronglyMeasurable W μ)
    (hW_le : ∀ᵐ x ∂μ, |W x| ≤ W_bd) :
    Lp (EuclideanSpace ℝ (Fin 2)) 2 μ →L[ℝ] Lp (EuclideanSpace ℝ (Fin 2)) 2 μ :=
  let mem := weightMulOp_memLp W hW_nn hW_m hW_le
  LinearMap.mkContinuous
    { toFun := fun u => (mem u).toLp (fun x => W x • u x)
      map_add' := fun u v => by
        apply Lp.ext
        filter_upwards [(mem (u + v)).coeFn_toLp, (mem u).coeFn_toLp, (mem v).coeFn_toLp,
          Lp.coeFn_add u v, Lp.coeFn_add ((mem u).toLp _) ((mem v).toLp _)] with x h1 h2 h3 h4 h5
        rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3, smul_add]
      map_smul' := fun c u => by
        apply Lp.ext
        filter_upwards [(mem (c • u)).coeFn_toLp, (mem u).coeFn_toLp,
          Lp.coeFn_smul c u, Lp.coeFn_smul c ((mem u).toLp _)] with x h1 h2 h3 h4
        simp only [RingHom.id_apply]
        rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2, smul_comm] }
    W_bd
    (fun u => by
      dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
      have hsq : ‖(mem u).toLp (fun x => W x • u x)‖ ^ 2 ≤ (W_bd * ‖u‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
            L2.inner_def, ← integral_const_mul]
        have hI1 : Integrable (fun x => inner ℝ (((mem u).toLp (fun x => W x • u x)) x)
            (((mem u).toLp (fun x => W x • u x)) x)) μ :=
          L2.integrable_inner _ _
        have hI2 : Integrable (fun x => W_bd ^ 2 * inner ℝ (u x) (u x)) μ :=
          (L2.integrable_inner u u).const_mul (W_bd ^ 2)
        refine integral_mono_ae hI1 hI2 ?_
        filter_upwards [(mem u).coeFn_toLp, hW_le] with x hx hWx
        rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow]
        have hW2 : |W x| ^ 2 ≤ W_bd ^ 2 := by nlinarith [abs_nonneg (W x)]
        exact mul_le_mul_of_nonneg_right hW2 (sq_nonneg _)
      nlinarith [norm_nonneg ((mem u).toLp (fun x => W x • u x)), mul_nonneg hW_nn (norm_nonneg u)])

theorem weightMulOp_coeFn {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (W : α → ℝ) {W_bd : ℝ} (hW_nn : 0 ≤ W_bd) (hW_m : AEStronglyMeasurable W μ)
    (hW_le : ∀ᵐ x ∂μ, |W x| ≤ W_bd) (u : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :
    (weightMulOp W hW_nn hW_m hW_le u : α → EuclideanSpace ℝ (Fin 2)) =ᵐ[μ] fun x => W x • u x :=
  (weightMulOp_memLp W hW_nn hW_m hW_le u).coeFn_toLp

theorem weightMulOp_symm {α : Type*} [MeasurableSpace α] {μ : Measure α}
    (W : α → ℝ) {W_bd : ℝ} (hW_nn : 0 ≤ W_bd) (hW_m : AEStronglyMeasurable W μ)
    (hW_le : ∀ᵐ x ∂μ, |W x| ≤ W_bd) (u v : Lp (EuclideanSpace ℝ (Fin 2)) 2 μ) :
    inner ℝ (weightMulOp W hW_nn hW_m hW_le u) v = inner ℝ u (weightMulOp W hW_nn hW_m hW_le v) := by
  rw [L2.inner_def, L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [weightMulOp_coeFn W hW_nn hW_m hW_le u, weightMulOp_coeFn W hW_nn hW_m hW_le v] with x h1 h2
  rw [h1, h2, real_inner_smul_left, real_inner_smul_right]

/-- **Weighted Scalar Complex $L^2$ Energy Identity**:
From `HasWeakTimeDeriv` of `ψ` in `Lp (EuclideanSpace ℝ (Fin 2)) 2 μ`,
`2 ∫_0^T ∫ W(x) Re(ψ(t,x)* dtψ(t,x)) dμ dt = ∫ W |ψ(T)|² dμ - ∫ W |ψ(0)|² dμ`! -/
theorem complex_L2_weight_energy_identity {α : Type*} [MeasurableSpace α] {μ : Measure α}
    {T : ℝ} (hT : 0 < T)
    (W : α → ℝ) {W_bd : ℝ} (hW_nn : 0 ≤ W_bd) (hW_m : AEStronglyMeasurable W μ)
    (hW_le : ∀ᵐ x ∂μ, |W x| ≤ W_bd)
    (ψ dtψ : ℝ → α → ℂ)
    (hψ_lp : ∀ t, MemLp (fun x => toR2 (ψ t x)) 2 μ)
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 μ)
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x)))) :
    2 * (∫ t in (0 : ℝ)..T, ∫ x, W x * (star (ψ t x) * dtψ t x).re ∂μ) =
      (∫ x, W x * ‖ψ T x‖ ^ 2 ∂μ) - (∫ x, W x * ‖ψ 0 x‖ ^ 2 ∂μ) := by
  let L := weightMulOp W hW_nn hW_m hW_le
  have hE := hw.symmOp_energy_identity hT hψ_cont hdtψ_mem L (weightMulOp_symm W hW_nn hW_m hW_le)
  have hterm : ∀ t : ℝ,
      inner ℝ (L ((hψ_lp t).toLp (fun x => toR2 (ψ t x))))
        ((hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) =
      ∫ x, W x * (star (ψ t x) * dtψ t x).re ∂μ := by
    intro t
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weightMulOp_coeFn W hW_nn hW_m hW_le ((hψ_lp t).toLp _),
      (hψ_lp t).coeFn_toLp, (hdtψ_lp t).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, real_inner_smul_left, inner_toR2]
  have hdiag : ∀ t : ℝ,
      inner ℝ (L ((hψ_lp t).toLp (fun x => toR2 (ψ t x))))
        ((hψ_lp t).toLp (fun x => toR2 (ψ t x))) =
      ∫ x, W x * ‖ψ t x‖ ^ 2 ∂μ := by
    intro t
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [weightMulOp_coeFn W hW_nn hW_m hW_le ((hψ_lp t).toLp _),
      (hψ_lp t).coeFn_toLp] with x h1 h2
    rw [h1, h2, real_inner_smul_left, real_inner_self_eq_norm_sq, norm_toR2_sq]
  simp_rw [hterm, hdiag] at hE
  exact hE

/-- Action of a symmetric matrix `M` on `EuclideanSpace ℝ (Fin d × Fin 2)`. -/
def matApplyRVec {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ)
    (v : EuclideanSpace ℝ (Fin d × Fin 2)) : EuclideanSpace ℝ (Fin d × Fin 2) :=
  WithLp.toLp 2 fun p => ∑ j : Fin d, M p.1 j * v (j, p.2)

theorem inner_matApplyRVec_toRVec {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (u v : Fin d → ℂ) :
    inner ℝ (matApplyRVec M (toRVec u)) (toRVec v) = (matInnerC M u v).re := by
  unfold matApplyRVec toRVec matInnerC
  rw [EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_prod_type, Fin.sum_univ_two,
    ite_true, show (1 : Fin 2) ≠ 0 by decide, ite_false, Complex.re_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hM i j]; simp [Complex.mul_re]; ring

theorem matApplyRVec_symm {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ}
    (hM : ∀ i j, M i j = M j i) (u v : EuclideanSpace ℝ (Fin d × Fin 2)) :
    inner ℝ (matApplyRVec M u) v = inner ℝ u (matApplyRVec M v) := by
  unfold matApplyRVec
  rw [EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial, dotProduct, Fintype.sum_prod_type]
  conv_lhs => rw [Finset.sum_comm]
  conv_rhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  simp_rw [Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  rw [hM i j]; ring

theorem norm_matApplyRVec_le {d : ℕ} {M : Matrix (Fin d) (Fin d) ℝ} {m_min m_max : ℝ}
    (hm : 0 ≤ m_min) (hm_le : m_min ≤ m_max) (hM : IsSymmetricElliptic M m_min m_max)
    (v : EuclideanSpace ℝ (Fin d × Fin 2)) :
    ‖matApplyRVec M v‖ ≤ ((d : ℝ) * m_max) * ‖v‖ := by
  have hm_nn : 0 ≤ m_max := le_trans hm hm_le
  have hM_entry : ∀ i j : Fin d, |M i j| ≤ m_max := by
    intro i j
    let ei : Fin d → ℝ := Pi.single i 1
    let ej : Fin d → ℝ := Pi.single j 1
    have hei : matNormSqR M ei ≤ m_max := by
      have h := (hM.2 ei).2
      have hs : ∑ k : Fin d, ei k ^ 2 = 1 := by simp [ei, Pi.single_apply]
      rw [hs, mul_one] at h; exact h
    have hej : matNormSqR M ej ≤ m_max := by
      have h := (hM.2 ej).2
      have hs : ∑ k : Fin d, ej k ^ 2 = 1 := by simp [ej, Pi.single_apply]
      rw [hs, mul_one] at h; exact h
    have hcs := matInnerR_sq_le hm hM ei ej
    have hin : matInnerR M ei ej = M i j := by
      unfold matInnerR; simp [ei, ej, Pi.single_apply]
    rw [hin] at hcs
    have hsq : M i j ^ 2 ≤ m_max ^ 2 := by
      have hprod : matNormSqR M ei * matNormSqR M ej ≤ m_max * m_max :=
        mul_le_mul hei hej (matNormSqR_nonneg hm hM ej) hm_nn
      linarith [sq m_max]
    exact abs_le_of_sq_le_sq hsq hm_nn
  have hsq : ‖matApplyRVec M v‖ ^ 2 ≤ ((d : ℝ) * m_max * ‖v‖) ^ 2 := by
    rw [EuclideanSpace.norm_sq_eq]
    simp only [matApplyRVec, Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
    have hcoord : ∀ (i : Fin d) (c : Fin 2),
        (∑ j : Fin d, M i j * v (j, c)) ^ 2 ≤
          ((d : ℝ) * m_max ^ 2) * ∑ j : Fin d, v (j, c) ^ 2 := by
      intro i c
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ (fun j : Fin d => M i j) (fun j : Fin d => v (j, c))
      have hMsum : ∑ j : Fin d, M i j ^ 2 ≤ (d : ℝ) * m_max ^ 2 := by
        calc ∑ j : Fin d, M i j ^ 2 ≤ ∑ _j : Fin d, m_max ^ 2 :=
              Finset.sum_le_sum fun j _ => by
                rw [← sq_abs (M i j)]; nlinarith [hM_entry i j, abs_nonneg (M i j)]
          _ = (d : ℝ) * m_max ^ 2 := by simp
      exact le_trans hcs (mul_le_mul_of_nonneg_right hMsum (Finset.sum_nonneg fun _ _ => sq_nonneg _))
    calc ∑ i : Fin d, ∑ c : Fin 2, (∑ j : Fin d, M i j * v (j, c)) ^ 2
        ≤ ∑ _i : Fin d, ∑ c : Fin 2, (((d : ℝ) * m_max ^ 2) * ∑ j : Fin d, v (j, c) ^ 2) :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun c _ => hcoord i c
      _ = (d : ℝ) * (((d : ℝ) * m_max ^ 2) * ∑ c : Fin 2, ∑ j : Fin d, v (j, c) ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, ← Finset.mul_sum]
      _ = ((d : ℝ) * m_max) ^ 2 * ∑ j : Fin d, ∑ c : Fin 2, v (j, c) ^ 2 := by
          have hsw : (∑ c : Fin 2, ∑ j : Fin d, v (j, c) ^ 2) = ∑ j : Fin d, ∑ c : Fin 2, v (j, c) ^ 2 :=
            Finset.sum_comm
          rw [hsw]; ring
      _ = ((d : ℝ) * m_max * Real.sqrt (∑ j : Fin d, ∑ c : Fin 2, v (j, c) ^ 2)) ^ 2 := by
          rw [mul_pow, mul_pow, Real.sq_sqrt (Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)]; ring
      _ = ((d : ℝ) * m_max * ‖v‖) ^ 2 := by
          congr 2
          rw [← Real.sqrt_sq (norm_nonneg v), EuclideanSpace.norm_sq_eq]
          simp [Real.norm_eq_abs, sq_abs, Fintype.sum_prod_type]
  nlinarith [norm_nonneg (matApplyRVec M v), mul_nonneg (mul_nonneg (Nat.cast_nonneg d) hm_nn) (norm_nonneg v)]

/-- **Anisotropic Matrix Vector $L^2$ Energy Identity**:
`2 ∫_0^T ∫_Ω Re(u(t,x)* · M(x) du(t,x)) dx dt = ∫_Ω |u(T)|_M² dx - ∫_Ω |u(0)|_M² dx`! -/
theorem complex_L2_mat_energy_identity {d : ℕ} {Ω : Set (Ed d)}
    {C : GLCoeffs d Ω} {T : ℝ} (hT : 0 < T)
    (u du : ℝ → Ed d → Fin d → ℂ)
    (hu_lp : ∀ t, MemLp (fun x => toRVec (u t x)) 2 (volume.restrict Ω))
    (hdu_lp : ∀ t, MemLp (fun x => toRVec (du t x)) 2 (volume.restrict Ω))
    (hu_cont : ContinuousOn (fun t => (hu_lp t).toLp (fun x => toRVec (u t x))) (Icc 0 T))
    (hdu_mem : MemLp (fun t => (hdu_lp t).toLp (fun x => toRVec (du t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw : HasWeakTimeDeriv T
      (fun t => (hu_lp t).toLp (fun x => toRVec (u t x)))
      (fun t => (hdu_lp t).toLp (fun x => toRVec (du t x)))) :
    2 * (∫ t in (0 : ℝ)..T, ∫ x in Ω, (matInnerC (C.M x) (u t x) (du t x)).re) =
      (∫ x in Ω, matNormSqC (C.M x) (u T x)) - (∫ x in Ω, matNormSqC (C.M x) (u 0 x)) := by
  let K : ℝ := (d : ℝ) * C.m_max
  have hm_nn : 0 ≤ C.m_max := le_trans C.m_min_pos.le C.m_le
  have hK_nn : 0 ≤ K := mul_nonneg (Nat.cast_nonneg d) hm_nn
  have hmat_meas : ∀ (v : Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω)),
      AEStronglyMeasurable (fun x => matApplyRVec (C.M x) (v x)) (volume.restrict Ω) := by
    intro v
    have heq : (fun x => matApplyRVec (C.M x) (v x)) =
        fun x => ∑ p : Fin d × Fin 2,
          (∑ j : Fin d, C.M x p.1 j * v x (j, p.2)) • EuclideanSpace.single p (1 : ℝ) := by
      ext x ⟨i, c⟩
      simp [matApplyRVec, Finset.sum_apply, EuclideanSpace.single, Pi.single_apply, Prod.mk.injEq]
    rw [heq]
    refine Finset.aestronglyMeasurable_fun_sum Finset.univ (f := fun (p : Fin d × Fin 2) x =>
        (∑ j : Fin d, C.M x p.1 j * v x (j, p.2)) • EuclideanSpace.single p (1 : ℝ)) fun p _ => ?_
    refine (Finset.aestronglyMeasurable_fun_sum Finset.univ (f := fun (j : Fin d) x =>
        C.M x p.1 j * v x (j, p.2)) fun j _ => ?_).smul aestronglyMeasurable_const
    exact (C.M_meas p.1 j).mul ((PiLp.continuous_apply 2 _ (j, p.2)).comp_aestronglyMeasurable (Lp.memLp v).aestronglyMeasurable)
  have hmem : ∀ (v : Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω)),
      MemLp (fun x => matApplyRVec (C.M x) (v x)) 2 (volume.restrict Ω) := by
    intro v
    refine ((Lp.memLp v).const_smul K).mono (hmat_meas v) ?_
    filter_upwards [C.M_elliptic] with x hMx
    rw [Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn]
    exact norm_matApplyRVec_le C.m_min_pos.le C.m_le hMx (v x)
  let L : Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) →L[ℝ]
      Lp (EuclideanSpace ℝ (Fin d × Fin 2)) 2 (volume.restrict Ω) :=
    LinearMap.mkContinuous
      { toFun := fun v => (hmem v).toLp (fun x => matApplyRVec (C.M x) (v x))
        map_add' := fun v w => by
          apply Lp.ext
          filter_upwards [(hmem (v + w)).coeFn_toLp, (hmem v).coeFn_toLp, (hmem w).coeFn_toLp,
            Lp.coeFn_add v w, Lp.coeFn_add ((hmem v).toLp _) ((hmem w).toLp _)] with x h1 h2 h3 h4 h5
          rw [h1, h4, h5, Pi.add_apply, Pi.add_apply, h2, h3]
          ext p; simp [matApplyRVec, mul_add, Finset.sum_add_distrib]
        map_smul' := fun c v => by
          apply Lp.ext
          filter_upwards [(hmem (c • v)).coeFn_toLp, (hmem v).coeFn_toLp,
            Lp.coeFn_smul c v, Lp.coeFn_smul c ((hmem v).toLp _)] with x h1 h2 h3 h4
          simp only [RingHom.id_apply]
          rw [h1, h3, h4, Pi.smul_apply, Pi.smul_apply, h2]
          ext p; simp only [matApplyRVec, PiLp.smul_apply, smul_eq_mul, Finset.mul_sum]
          refine Finset.sum_congr rfl fun j _ => by ring }
      K
      (fun v => by
        dsimp only [LinearMap.coe_mk, AddHom.coe_mk]
        have hsq : ‖(hmem v).toLp (fun x => matApplyRVec (C.M x) (v x))‖ ^ 2 ≤ (K * ‖v‖) ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
              L2.inner_def, ← integral_const_mul]
          refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner v v).const_mul (K ^ 2)) ?_
          filter_upwards [(hmem v).coeFn_toLp, C.M_elliptic] with x hx hMx
          rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq]
          have hn := norm_matApplyRVec_le C.m_min_pos.le C.m_le hMx (v x)
          nlinarith [norm_nonneg (matApplyRVec (C.M x) (v x)), mul_nonneg hK_nn (norm_nonneg (v x))]
        nlinarith [norm_nonneg ((hmem v).toLp _), mul_nonneg hK_nn (norm_nonneg v)])
  have hL_symm : ∀ v w, inner ℝ (L v) w = inner ℝ v (L w) := by
    intro v w
    rw [L2.inner_def, L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem v).coeFn_toLp, (hmem w).coeFn_toLp, C.M_elliptic] with x h1 h2 hMx
    change inner ℝ ((hmem v).toLp _ x) (w x) = inner ℝ (v x) ((hmem w).toLp _ x)
    rw [h1, h2]
    exact matApplyRVec_symm hMx.1 (v x) (w x)
  have hE := hw.symmOp_energy_identity hT hu_cont hdu_mem L hL_symm
  have hterm : ∀ t : ℝ,
      inner ℝ (L ((hu_lp t).toLp (fun x => toRVec (u t x))))
        ((hdu_lp t).toLp (fun x => toRVec (du t x))) =
      ∫ x in Ω, (matInnerC (C.M x) (u t x) (du t x)).re := by
    intro t
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem ((hu_lp t).toLp _)).coeFn_toLp, (hu_lp t).coeFn_toLp, (hdu_lp t).coeFn_toLp,
      C.M_elliptic] with x h1 h2 h3 hMx
    change inner ℝ ((hmem _).toLp _ x) ((hdu_lp t).toLp _ x) = _
    rw [h1, h2, h3, inner_matApplyRVec_toRVec hMx.1]
  have hdiag : ∀ t : ℝ,
      inner ℝ (L ((hu_lp t).toLp (fun x => toRVec (u t x))))
        ((hu_lp t).toLp (fun x => toRVec (u t x))) =
      ∫ x in Ω, matNormSqC (C.M x) (u t x) := by
    intro t
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [(hmem ((hu_lp t).toLp _)).coeFn_toLp, (hu_lp t).coeFn_toLp, C.M_elliptic] with x h1 h2 hMx
    change inner ℝ ((hmem _).toLp _ x) ((hu_lp t).toLp _ x) = _
    rw [h1, h2, inner_matApplyRVec_toRVec hMx.1]; rfl
  simp_rw [hterm, hdiag] at hE
  exact hE

/-! ## 3. Quartic Potential $W^{1,1}(0, T)$ Energy Identity -/

/-- Elementary complex fourth-power Taylor bound: for `‖z‖ ≤ M` and `‖w‖ ≤ M`,
`|‖w‖⁴ - ‖z‖⁴ - 4 ‖z‖² Re(z* (w - z))| ≤ 14 M² ‖w - z‖²`. -/
private theorem complex_norm_pow_four_taylor {M : ℝ} (hM : 0 ≤ M) {z w : ℂ}
    (hz : ‖z‖ ≤ M) (hw : ‖w‖ ≤ M) :
    |‖w‖ ^ 4 - ‖z‖ ^ 4 - 4 * ‖z‖ ^ 2 * (star z * (w - z)).re| ≤ 14 * M ^ 2 * ‖w - z‖ ^ 2 := by
  set h := w - z
  have hw_eq : w = z + h := by dsimp only [h]; ring
  have hnorm_sq : ‖w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (star z * h).re + ‖h‖ ^ 2 := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]
    simp [Complex.mul_re]; ring
  have hdiff : ‖w‖ ^ 4 - ‖z‖ ^ 4 - 4 * ‖z‖ ^ 2 * (star z * h).re =
      2 * ‖z‖ ^ 2 * ‖h‖ ^ 2 + (2 * (star z * h).re + ‖h‖ ^ 2) ^ 2 := by
    have h4 : ‖w‖ ^ 4 = (‖w‖ ^ 2) ^ 2 := by ring
    have hz4 : ‖z‖ ^ 4 = (‖z‖ ^ 2) ^ 2 := by ring
    rw [h4, hz4, hnorm_sq]; ring
  rw [hdiff]
  have hdiff_alt : 2 * (star z * h).re + ‖h‖ ^ 2 = ‖w‖ ^ 2 - ‖z‖ ^ 2 := by linarith
  rw [hdiff_alt]
  have hwd : |‖w‖ ^ 2 - ‖z‖ ^ 2| ≤ 2 * M * ‖h‖ := by
    have hfac : ‖w‖ ^ 2 - ‖z‖ ^ 2 = (‖w‖ + ‖z‖) * (‖w‖ - ‖z‖) := by ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    have htri : |‖w‖ - ‖z‖| ≤ ‖h‖ := abs_norm_sub_norm_le w z
    exact mul_le_mul (by linarith) htri (abs_nonneg _) (by positivity)
  have hwd2 : (‖w‖ ^ 2 - ‖z‖ ^ 2) ^ 2 ≤ 4 * M ^ 2 * ‖h‖ ^ 2 := by
    rw [← sq_abs (‖w‖ ^ 2 - ‖z‖ ^ 2)]
    have : (2 * M * ‖h‖) ^ 2 = 4 * M ^ 2 * ‖h‖ ^ 2 := by ring
    nlinarith [abs_nonneg (‖w‖ ^ 2 - ‖z‖ ^ 2)]
  have hnn : 0 ≤ 2 * ‖z‖ ^ 2 * ‖h‖ ^ 2 + (‖w‖ ^ 2 - ‖z‖ ^ 2) ^ 2 := by positivity
  rw [abs_of_nonneg hnn]
  have hz2 : ‖z‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg z]
  nlinarith [sq_nonneg ‖h‖]

/-- **Quartic Potential $W^{1,1}(0, T)$ Energy Identity**:
`4 ∫_0^T ∫_Ω β(x) |ψ(t,x)|² Re(ψ(t,x)* dtψ(t,x)) dx dt = ∫_Ω β |ψ(T)|⁴ dx - ∫_Ω β |ψ(0)|⁴ dx`! -/
theorem complex_L2_quartic_energy_identity {d : ℕ} {Ω : Set (Ed d)} (hvol : volume Ω ≠ ⊤)
    (β : Ed d → ℝ) {β_bd M T : ℝ} (hβ_nn : 0 ≤ β_bd) (hM : 0 ≤ M) (hT : 0 < T)
    (hβ_m : AEStronglyMeasurable β (volume.restrict Ω))
    (hβ_le : ∀ᵐ x ∂volume.restrict Ω, |β x| ≤ β_bd)
    (ψ dtψ : ℝ → Ed d → ℂ)
    (hψ_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict Ω, ‖ψ t x‖ ≤ M)
    (hψ_lp : ∀ t, MemLp (fun x => toR2 (ψ t x)) 2 (volume.restrict Ω))
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 (volume.restrict Ω))
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x)))) :
    4 * (∫ t in (0 : ℝ)..T, ∫ x in Ω, β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * dtψ t x).re) =
      (∫ x in Ω, β x * (‖ψ T x‖ ^ 2) ^ 2) - (∫ x in Ω, β x * (‖ψ 0 x‖ ^ 2) ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
  let u : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) :=
    fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x))
  let du : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) :=
    fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))
  let F : ℝ → ℝ := fun t => ∫ x in Ω, β x * (‖ψ t x‖ ^ 2) ^ 2
  have hI_F : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => β x * (‖ψ t x‖ ^ 2) ^ 2) (volume.restrict Ω) := by
    intro t ht
    refine MemLp.integrable one_le_two (MemLp.of_bound
      (hβ_m.mul (((hψ_lp t).aestronglyMeasurable.norm.pow 2).pow 2 |>.congr
        (ae_of_all _ fun x => by simp [norm_toR2])))
      (β_bd * (M ^ 2) ^ 2) ?_)
    filter_upwards [hβ_le, hψ_bd t ht] with x hβx hψx
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg (sq_nonneg (‖ψ t x‖ ^ 2))]
    have hψ4 : (‖ψ t x‖ ^ 2) ^ 2 ≤ (M ^ 2) ^ 2 := by
      have h2 : ‖ψ t x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (ψ t x)]
      nlinarith [sq_nonneg ‖ψ t x‖]
    exact mul_le_mul hβx hψ4 (sq_nonneg _) hβ_nn
  -- Step 1: `F` is Lipschitz in `u(t)` on `[0, T]`, hence `AbsolutelyContinuousOnInterval F 0 T`!
  have hAC_u := hw.absolutelyContinuous hT hψ_cont hdtψ_mem
  let K : ℝ := 4 * β_bd * M ^ 3 * Real.sqrt (volume Ω).toReal
  have hK_nn : 0 ≤ K := by positivity
  have hF_AC : AbsolutelyContinuousOnInterval F 0 T := by
    have hLip : LipschitzWith ⟨K, hK_nn⟩ (fun v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) => K • v) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn]; rfl
    have hscale := hLip.comp_absolutelyContinuousOnInterval hAC_u
    -- Bound `|F a - F b| ≤ K * ‖u a - u b‖` for `a, b ∈ [0, T]` via Cauchy–Schwarz!
    apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) _ hscale
    rw [eventually_inf_principal]
    filter_upwards with p hp
    refine Finset.sum_le_sum fun i hi => ?_
    have ha : (p.2 i).1 ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using (hp.1 i hi).1
    have hb : (p.2 i).2 ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using (hp.1 i hi).2
    set a := (p.2 i).1; set b := (p.2 i).2
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn]
    have hsub_int : F a - F b = ∫ x in Ω, β x * ((‖ψ a x‖ ^ 2) ^ 2 - (‖ψ b x‖ ^ 2) ^ 2) := by
      dsimp only [F]
      rw [← integral_sub (hI_F a ha) (hI_F b hb)]
      refine integral_congr_ae (ae_of_all _ fun x => by ring)
    rw [hsub_int]
    have hpt : ∀ᵐ x ∂volume.restrict Ω,
        ‖β x * ((‖ψ a x‖ ^ 2) ^ 2 - (‖ψ b x‖ ^ 2) ^ 2)‖ ≤
        (4 * β_bd * M ^ 3) * ‖(u a - u b) x‖ := by
      filter_upwards [hβ_le, hψ_bd a ha, hψ_bd b hb, (hψ_lp a).coeFn_toLp, (hψ_lp b).coeFn_toLp,
        Lp.coeFn_sub (u a) (u b)] with x hβx hψa hψb hua hub hsub
      rw [Real.norm_eq_abs, abs_mul, hsub, Pi.sub_apply, hua, hub, ← toR2_sub, norm_toR2]
      have hfac : (‖ψ a x‖ ^ 2) ^ 2 - (‖ψ b x‖ ^ 2) ^ 2 =
          (‖ψ a x‖ ^ 2 + ‖ψ b x‖ ^ 2) * (‖ψ a x‖ + ‖ψ b x‖) * (‖ψ a x‖ - ‖ψ b x‖) := by ring
      rw [hfac, abs_mul, abs_mul,
          abs_of_nonneg (add_nonneg (sq_nonneg ‖ψ a x‖) (sq_nonneg ‖ψ b x‖)),
          abs_of_nonneg (add_nonneg (norm_nonneg (ψ a x)) (norm_nonneg (ψ b x)))]
      have htri : |‖ψ a x‖ - ‖ψ b x‖| ≤ ‖ψ a x - ψ b x‖ := abs_norm_sub_norm_le _ _
      have h1 : (‖ψ a x‖ ^ 2 + ‖ψ b x‖ ^ 2) * (‖ψ a x‖ + ‖ψ b x‖) ≤ 4 * M ^ 3 := by
        have ha2 : ‖ψ a x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (ψ a x)]
        have hb2 : ‖ψ b x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (ψ b x)]
        nlinarith [norm_nonneg (ψ a x), norm_nonneg (ψ b x)]
      have hprod : (‖ψ a x‖ ^ 2 + ‖ψ b x‖ ^ 2) * (‖ψ a x‖ + ‖ψ b x‖) * |‖ψ a x‖ - ‖ψ b x‖| ≤
          4 * M ^ 3 * ‖ψ a x - ψ b x‖ :=
        mul_le_mul h1 htri (abs_nonneg _) (by positivity)
      calc |β x| * ((‖ψ a x‖ ^ 2 + ‖ψ b x‖ ^ 2) * (‖ψ a x‖ + ‖ψ b x‖) * |‖ψ a x‖ - ‖ψ b x‖|)
          ≤ β_bd * (4 * M ^ 3 * ‖ψ a x - ψ b x‖) := mul_le_mul hβx hprod (by positivity) hβ_nn
        _ = (4 * β_bd * M ^ 3) * ‖ψ a x - ψ b x‖ := by ring
    have hL1 : ∫ x in Ω, ‖(u a - u b) x‖ ≤ Real.sqrt (volume Ω).toReal * ‖u a - u b‖ := by
      have hcs := abs_real_inner_le_norm (memLp_const (1 : ℝ) |>.toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω))
        ((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))
      have hin : inner ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω))
          ((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖)) =
          ∫ x in Ω, ‖(u a - u b) x‖ := by
        rw [L2.inner_def]
        refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (Lp.memLp (u a - u b)).norm.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp
      have hn1 : ‖((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω))‖ =
          Real.sqrt (volume Ω).toReal := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        have hae : (fun x : Ed d => inner ℝ (((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω)) x)
            (((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω)) x)) =ᵐ[volume.restrict Ω]
            fun _ => (1 : ℝ) := by
          filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x h1; rw [h1]; simp
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, mul_one]
      have hn2 : ‖((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))‖ = ‖u a - u b‖ := by
        have hsq : ‖((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))‖ ^ 2 = ‖u a - u b‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (u a - u b)).norm.coeFn_toLp] with x h1
          rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ((Lp.memLp (u a - u b)).norm.toLp _), norm_nonneg (u a - u b)]
      rw [hin, hn1, hn2, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hcs
      exact hcs
    calc |∫ x in Ω, β x * ((‖ψ a x‖ ^ 2) ^ 2 - (‖ψ b x‖ ^ 2) ^ 2)|
        ≤ ∫ x in Ω, ‖β x * ((‖ψ a x‖ ^ 2) ^ 2 - (‖ψ b x‖ ^ 2) ^ 2)‖ := by
          rw [← Real.norm_eq_abs]
          exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, (4 * β_bd * M ^ 3) * ‖(u a - u b) x‖ :=
          integral_mono_ae ((hI_F a ha).sub (hI_F b hb) |>.congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring) |>.norm)
            (((Lp.memLp (u a - u b)).norm.integrable one_le_two).const_mul _) hpt
      _ = (4 * β_bd * M ^ 3) * ∫ x in Ω, ‖(u a - u b) x‖ := integral_const_mul _ _
      _ ≤ (4 * β_bd * M ^ 3) * (Real.sqrt (volume Ω).toReal * ‖u a - u b‖) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = K * ‖u a - u b‖ := by dsimp only [K]; ring
  -- Step 2: For a.e. `t ∈ (0, T)`, `HasDerivAt F (4 ∫ β |ψ(t)|² Re(ψ(t)* dtψ(t))) t`!
  have hder : (fun t => deriv F t) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t => 4 * ∫ x in Ω, β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * dtψ t x).re) := by
    filter_upwards [hw.ae_hasDerivAt hT hψ_cont hdtψ_mem, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have htI : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2.le⟩
    -- Define linear functional `L_t(v) = 4 ∫ β |ψ(t)|² ⟪toR2(ψ t), v⟫` on `L²`!
    let Wt : Ed d → ℝ := fun x => 4 * β x * ‖ψ t x‖ ^ 2
    have hWt_bd : ∀ᵐ x ∂volume.restrict Ω, |Wt x| ≤ 4 * β_bd * M ^ 2 := by
      filter_upwards [hβ_le, hψ_bd t htI] with x hβx hψx
      dsimp only [Wt]
      rw [abs_mul, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (sq_nonneg ‖ψ t x‖)]
      have hψ2 : ‖ψ t x‖ ^ 2 ≤ M ^ 2 := by nlinarith [norm_nonneg (ψ t x)]
      exact mul_le_mul (mul_le_mul_of_nonneg_left hβx (by norm_num)) hψ2 (sq_nonneg _) (by positivity)
    have hWt_m : AEStronglyMeasurable Wt (volume.restrict Ω) :=
      (hβ_m.const_mul 4).mul (((hψ_lp t).aestronglyMeasurable.norm.pow 2).congr (ae_of_all _ fun x => by simp [norm_toR2]))
    let Lt := weightMulOp Wt (by positivity : 0 ≤ 4 * β_bd * M ^ 2) hWt_m hWt_bd
    have hF_deriv : HasDerivAt F (inner ℝ (Lt (u t)) (du t)) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hu_slope := hasDerivAt_iff_tendsto_slope.mp ht
      have hlin : Tendsto (fun s => inner ℝ (Lt (u t)) (slope u t s)) (𝓝[≠] t) (𝓝 (inner ℝ (Lt (u t)) (du t))) :=
        ((innerSL ℝ (Lt (u t))).continuous.tendsto (du t)).comp hu_slope
      -- Show `slope F t s - inner ℝ (Lt (u t)) (slope u t s) → 0` as `s → t` (`s ∈ Ioo 0 T`)!
      have herr : Tendsto (fun s => slope F t s - inner ℝ (Lt (u t)) (slope u t s)) (𝓝[≠] t) (𝓝 0) := by
        have hzero_lim : Tendsto (fun s => (14 * β_bd * M ^ 2) * (|s - t| * ‖slope u t s‖ ^ 2)) (𝓝[≠] t) (𝓝 0) := by
          have h1 : Tendsto (fun s => |s - t|) (𝓝[≠] t) (𝓝 0) := by
            have hc : Continuous (fun s : ℝ => |s - t|) := (continuous_id.sub continuous_const).abs
            simpa using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto (fun s => ‖slope u t s‖ ^ 2) (𝓝[≠] t) (𝓝 (‖du t‖ ^ 2)) :=
            (hu_slope.norm).pow 2
          simpa using (tendsto_const_nhds (x := 14 * β_bd * M ^ 2)).mul (h1.mul h2)
        refine squeeze_zero_norm' ?_ hzero_lim
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds hmem),
          self_mem_nhdsWithin] with s hs_oo (hs_ne : s ≠ t)
        have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs_oo.1.le, hs_oo.2.le⟩
        have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
        have hlin_s : inner ℝ (Lt (u t)) (slope u t s) =
            (s - t)⁻¹ * ∫ x in Ω, 4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re := by
          rw [slope_def_module, real_inner_smul_right, L2.inner_def]
          congr 1
          refine integral_congr_ae ?_
          filter_upwards [weightMulOp_coeFn Wt (by positivity) hWt_m hWt_bd (u t),
            (hψ_lp t).coeFn_toLp, (hψ_lp s).coeFn_toLp, Lp.coeFn_sub (u s) (u t)] with x h1 h2 h3 h4
          rw [h1, h2, h4, Pi.sub_apply, h3, h2, ← toR2_sub, real_inner_smul_left, inner_toR2]
        have hF_s : slope F t s = (s - t)⁻¹ * ∫ x in Ω, β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4) := by
          rw [slope_def_field, div_eq_inv_mul]
          congr 1; dsimp only [F]
          rw [← integral_sub (hI_F s hsI) (hI_F t htI)]
          refine integral_congr_ae (ae_of_all _ fun x => by ring)
        rw [hF_s, hlin_s, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_inv]
        have hI_lin : Integrable (fun x => 4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re)
            (volume.restrict Ω) := by
          refine (L2.integrable_inner (Lt (u t)) (u s - u t)).congr ?_
          filter_upwards [weightMulOp_coeFn Wt (by positivity) hWt_m hWt_bd (u t),
            (hψ_lp t).coeFn_toLp, (hψ_lp s).coeFn_toLp, Lp.coeFn_sub (u s) (u t)] with x h1 h2 h3 h4
          rw [h1, h2, h4, Pi.sub_apply, h3, h2, ← toR2_sub, real_inner_smul_left, inner_toR2]
        have hI_diff : Integrable (fun x => β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4)) (volume.restrict Ω) :=
          ((hI_F s hsI).sub (hI_F t htI)).congr (ae_of_all _ fun x => by dsimp only [Pi.sub_apply]; ring)
        rw [← integral_sub hI_diff hI_lin]
        have hpt_err : ∀ᵐ x ∂volume.restrict Ω,
            ‖β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4) - 4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re‖ ≤
            (14 * β_bd * M ^ 2) * inner ℝ ((u s - u t) x) ((u s - u t) x) := by
          filter_upwards [hβ_le, hψ_bd t htI, hψ_bd s hsI, (hψ_lp t).coeFn_toLp, (hψ_lp s).coeFn_toLp,
            Lp.coeFn_sub (u s) (u t)] with x hβx hψt hψs hut hus hsub
          have hfac : β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4) - 4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re =
              β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4 - 4 * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re) := by ring
          rw [hfac, Real.norm_eq_abs, abs_mul, hsub, Pi.sub_apply, hus, hut, ← toR2_sub,
              real_inner_self_eq_norm_sq, norm_toR2_sq]
          have htay := complex_norm_pow_four_taylor hM hψt hψs
          calc |β x| * |‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4 - 4 * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re|
              ≤ β_bd * (14 * M ^ 2 * ‖ψ s x - ψ t x‖ ^ 2) := mul_le_mul hβx htay (abs_nonneg _) hβ_nn
            _ = _ := by ring
        have hint_err : |∫ x in Ω, (β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4) -
              4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re)| ≤
            (14 * β_bd * M ^ 2) * ‖u s - u t‖ ^ 2 := by
          calc |∫ x in Ω, (β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4) -
                  4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re)|
              ≤ ∫ x in Ω, ‖β x * (‖ψ s x‖ ^ 4 - ‖ψ t x‖ ^ 4) -
                  4 * β x * ‖ψ t x‖ ^ 2 * (star (ψ t x) * (ψ s x - ψ t x)).re‖ := by
                rw [← Real.norm_eq_abs]
                exact norm_integral_le_integral_norm _
            _ ≤ ∫ x in Ω, (14 * β_bd * M ^ 2) * inner ℝ ((u s - u t) x) ((u s - u t) x) :=
                integral_mono_ae (hI_diff.sub hI_lin).norm ((L2.integrable_inner (u s - u t) (u s - u t)).const_mul _) hpt_err
            _ = (14 * β_bd * M ^ 2) * ‖u s - u t‖ ^ 2 := by
                rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
        have hslope_norm : ‖slope u t s‖ ^ 2 = |s - t|⁻¹ ^ 2 * ‖u s - u t‖ ^ 2 := by
          rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
        have hrew : |s - t|⁻¹ * ((14 * β_bd * M ^ 2) * ‖u s - u t‖ ^ 2) =
            (14 * β_bd * M ^ 2) * (|s - t| * ‖slope u t s‖ ^ 2) := by
          rw [hslope_norm]
          have ha_pos : 0 < |s - t| := abs_pos.mpr hst_ne
          field_simp [ha_pos.ne']
        calc |s - t|⁻¹ * |∫ x in Ω, _| ≤ |s - t|⁻¹ * ((14 * β_bd * M ^ 2) * ‖u s - u t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hint_err (inv_nonneg.mpr (abs_nonneg _))
          _ = _ := hrew
      have hsum := hlin.add herr
      simpa only [add_zero, add_sub_cancel] using hsum
    rw [hF_deriv.deriv, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [weightMulOp_coeFn Wt (by positivity) hWt_m hWt_bd (u t),
      (hψ_lp t).coeFn_toLp, (hdtψ_lp t).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, real_inner_smul_left, inner_toR2]; dsimp only [Wt]; ring
  have he := hF_AC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc, integral_congr_ae hder,
      integral_const_mul, restrict_Ioo_eq_restrict_Ioc, ← intervalIntegral.integral_of_le hT.le] at he
  exact he

/-! ## 4. Magnetic Flux FTC for Theorem 6(a) -/

/-- **Magnetic Flux FTC**: If `A, dA` satisfy `HasWeakTimeDeriv` in `Lp (Ed d) 2 (volume.restrict Ω)`
with `A(T) = A(0)` a.e., then `∫_0^T (∫_Ω ∇w · σ ∂_t A(t) dx) dt = 0`! -/
theorem magnetic_flux_integral_eq_zero {d : ℕ} {Ω : Set (Ed d)}
    {σ : Ed d → Matrix (Fin d) (Fin d) ℝ} {σ_min σ_max T : ℝ}
    (hσ_pos : 0 < σ_min) (hσ_le : σ_min ≤ σ_max) (hT : 0 < T)
    (hσ_m : ∀ i j : Fin d, AEStronglyMeasurable (fun x => σ x i j) (volume.restrict Ω))
    (hσ_ell : ∀ᵐ x ∂volume.restrict Ω, IsSymmetricElliptic (σ x) σ_min σ_max)
    (gw : Ed d → Fin d → ℝ) (hgw : ∀ i, MemLp (fun x => gw x i) 2 (volume.restrict Ω))
    (A dA : ℝ → Ed d → Fin d → ℝ)
    (hA_lp : ∀ t, MemLp (fun x => WithLp.toLp 2 (A t x) : Ed d → Ed d) 2 (volume.restrict Ω))
    (hdA_lp : ∀ t, MemLp (fun x => WithLp.toLp 2 (dA t x) : Ed d → Ed d) 2 (volume.restrict Ω))
    (hA_cont : ContinuousOn (fun t => (hA_lp t).toLp (fun x => WithLp.toLp 2 (A t x))) (Icc 0 T))
    (hdA_mem : MemLp (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw : HasWeakTimeDeriv T
      (fun t => (hA_lp t).toLp (fun x => WithLp.toLp 2 (A t x)))
      (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))))
    (hA_per : ∀ i : Fin d, ∀ᵐ x ∂volume.restrict Ω, A T x i = A 0 x i) :
    ∫ t in (0 : ℝ)..T, ∫ x in Ω, matInnerR (σ x) (gw x) (dA t x) = 0 := by
  have hσ_max_nn : 0 ≤ σ_max := le_trans hσ_pos.le hσ_le
  have hσ_entry : ∀ i j : Fin d, ∀ᵐ x ∂volume.restrict Ω, |σ x i j| ≤ σ_max := by
    intro i j
    filter_upwards [hσ_ell] with x hσx
    let ei : Fin d → ℝ := Pi.single i 1
    let ej : Fin d → ℝ := Pi.single j 1
    have h0 := (hσx.2 ei).2
    have h1 := (hσx.2 ej).2
    have hsi : ∑ k : Fin d, ei k ^ 2 = 1 := by simp [ei, Pi.single_apply]
    have hsj : ∑ k : Fin d, ej k ^ 2 = 1 := by simp [ej, Pi.single_apply]
    rw [hsi, mul_one] at h0; rw [hsj, mul_one] at h1
    have hcs := matInnerR_sq_le hσ_pos.le hσx ei ej
    have hin : matInnerR (σ x) ei ej = σ x i j := by
      unfold matInnerR; simp [ei, ej, Pi.single_apply]
    rw [hin] at hcs
    have hsq : σ x i j ^ 2 ≤ σ_max ^ 2 := by
      have hprod := mul_le_mul h0 h1 (matNormSqR_nonneg hσ_pos.le hσx _) hσ_max_nn
      linarith [sq σ_max]
    exact abs_le_of_sq_le_sq hsq hσ_max_nn
  have hv_mem : ∀ j : Fin d, MemLp (fun x => ∑ i : Fin d, gw x i * σ x i j) 2 (volume.restrict Ω) := by
    intro j
    have hterm : ∀ i : Fin d, MemLp (fun x => gw x i * σ x i j) 2 (volume.restrict Ω) := fun i => by
      have h1 := memLp_mul_of_ae_bound_R hσ_max_nn (hσ_m i j) (hσ_entry i j) (hgw i)
      convert h1 using 1; ext x; ring
    have hsum : ∀ s : Finset (Fin d), MemLp (fun x => ∑ i ∈ s, gw x i * σ x i j) 2 (volume.restrict Ω) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih => simp_rw [Finset.sum_insert ha]; exact (hterm a).add ih
    exact hsum Finset.univ
  have hv_vec : MemLp (fun x => WithLp.toLp 2 (fun j => ∑ i : Fin d, gw x i * σ x i j) : Ed d → Ed d)
      2 (volume.restrict Ω) := by
    have heq : (fun x => WithLp.toLp 2 (fun j => ∑ i : Fin d, gw x i * σ x i j) : Ed d → Ed d) =
        fun x => ∑ j : Fin d, (∑ i : Fin d, gw x i * σ x i j) • EuclideanSpace.single j (1 : ℝ) := by
      ext x j; simp [Finset.sum_apply, EuclideanSpace.single, Pi.single_apply]
    rw [heq]
    have hsum : ∀ s : Finset (Fin d),
        MemLp (fun x => ∑ j ∈ s, (∑ i : Fin d, gw x i * σ x i j) • EuclideanSpace.single j (1 : ℝ)) 2 (volume.restrict Ω) := by
      intro s; induction s using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        simp_rw [Finset.sum_insert ha]
        have ha_v : MemLp (fun x => (∑ i : Fin d, gw x i * σ x i a) • EuclideanSpace.single a (1 : ℝ)) 2 (volume.restrict Ω) :=
          ((ContinuousLinearMap.id ℝ ℝ).smulRight (EuclideanSpace.single a (1 : ℝ))).comp_memLp' (hv_mem a)
        exact ha_v.add ih
    exact hsum Finset.univ
  let vLp : Lp (Ed d) 2 (volume.restrict Ω) := hv_vec.toLp _
  let L : Lp (Ed d) 2 (volume.restrict Ω) →L[ℝ] ℝ := innerSL ℝ vLp
  have hftc := hw.integral_eq_sub hT hA_cont hdA_mem (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)
  have hAT0 : (hA_lp T).toLp (fun x => WithLp.toLp 2 (A T x)) =
      (hA_lp 0).toLp (fun x => WithLp.toLp 2 (A 0 x)) := by
    apply Lp.ext
    filter_upwards [(hA_lp T).coeFn_toLp, (hA_lp 0).coeFn_toLp, ae_all_iff.mpr hA_per] with x h1 h2 h3
    rw [h1, h2]; ext i; exact h3 i
  rw [hAT0, sub_self] at hftc
  have hdA_int : IntervalIntegrable (fun t => (hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))) volume 0 T :=
    (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr
      (by have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
          exact hdA_mem.integrable one_le_two)
  have hcomm := L.intervalIntegral_comp_comm hdA_int
  rw [hftc, map_zero] at hcomm
  have heq : ∀ t : ℝ, L ((hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))) =
      ∫ x in Ω, matInnerR (σ x) (gw x) (dA t x) := by
    intro t
    change inner ℝ vLp ((hdA_lp t).toLp (fun x => WithLp.toLp 2 (dA t x))) = _
    rw [L2.inner_def]
    refine integral_congr_ae ?_
    filter_upwards [hv_vec.coeFn_toLp, (hdA_lp t).coeFn_toLp] with x h1 h2
    rw [h1, h2, EuclideanSpace.inner_eq_star_dotProduct]
    simp only [star_trivial, dotProduct, WithLp.ofLp_toLp]
    unfold matInnerR
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ => by ring
  simpa only [heq] using hcomm

/-! ## 5. Excess-Modulus $W^{1,1}(0, T)$ Energy Identity (Parabolic Stampacchia Maximum Principle) -/

/-- Elementary Taylor bound for `z ↦ (max (‖z‖² - M_inf_sq) 0)²` on `{‖z‖ ≤ B}`:
`|(max (‖w‖² - M₀) 0)² - (max (‖z‖² - M₀) 0)² - 4 max (‖z‖² - M₀) 0 Re(z* (w - z))| ≤ 6 B² ‖w - z‖²`. -/
private theorem complex_excess_sq_taylor {M_inf_sq B : ℝ} (hM0 : 0 ≤ M_inf_sq) (hB : 0 ≤ B)
    {z w : ℂ} (hz : ‖z‖ ≤ B) (hw : ‖w‖ ≤ B) :
    |(max (‖w‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖z‖ ^ 2 - M_inf_sq) 0) ^ 2 -
      4 * max (‖z‖ ^ 2 - M_inf_sq) 0 * (star z * (w - z)).re| ≤ 6 * B ^ 2 * ‖w - z‖ ^ 2 := by
  set h := w - z
  set a := ‖z‖ ^ 2 - M_inf_sq
  set b := ‖w‖ ^ 2 - M_inf_sq
  have hw_eq : w = z + h := by dsimp only [h]; ring
  have hnorm_sq : ‖w‖ ^ 2 = ‖z‖ ^ 2 + 2 * (star z * h).re + ‖h‖ ^ 2 := by
    rw [hw_eq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq,
        Complex.normSq_add]
    simp [Complex.mul_re]; ring
  have hba : b - a = 2 * (star z * h).re + ‖h‖ ^ 2 := by dsimp only [a, b]; linarith
  have h1d : 0 ≤ (max b 0) ^ 2 - (max a 0) ^ 2 - 2 * max a 0 * (b - a) ∧
      (max b 0) ^ 2 - (max a 0) ^ 2 - 2 * max a 0 * (b - a) ≤ (b - a) ^ 2 := by
    rcases le_or_gt a 0 with ha | ha <;> rcases le_or_gt b 0 with hb | hb
    · rw [max_eq_right ha, max_eq_right hb]; constructor <;> nlinarith
    · rw [max_eq_right ha, max_eq_left hb.le]; constructor <;> nlinarith
    · rw [max_eq_left ha.le, max_eq_right hb]; constructor <;> nlinarith
    · rw [max_eq_left ha.le, max_eq_left hb.le]; constructor <;> nlinarith [sq_nonneg (b - a)]
  have hwd : |b - a| ≤ 2 * B * ‖h‖ := by
    have hfac : b - a = (‖w‖ + ‖z‖) * (‖w‖ - ‖z‖) := by dsimp only [a, b]; ring
    rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
    exact mul_le_mul (by linarith) (abs_norm_sub_norm_le w z) (abs_nonneg _) (by positivity)
  have hba2 : (b - a) ^ 2 ≤ 4 * B ^ 2 * ‖h‖ ^ 2 := by
    rw [← sq_abs (b - a)]
    have : (2 * B * ‖h‖) ^ 2 = 4 * B ^ 2 * ‖h‖ ^ 2 := by ring
    nlinarith [abs_nonneg (b - a)]
  have hmaxa_le : max a 0 ≤ B ^ 2 :=
    max_le (by dsimp only [a]; nlinarith [norm_nonneg z]) (sq_nonneg B)
  have hmaxa_nn : 0 ≤ max a 0 := le_max_right _ _
  have hsplit : (max b 0) ^ 2 - (max a 0) ^ 2 - 4 * max a 0 * (star z * h).re =
      ((max b 0) ^ 2 - (max a 0) ^ 2 - 2 * max a 0 * (b - a)) + 2 * max a 0 * ‖h‖ ^ 2 := by
    rw [hba]; ring
  rw [hsplit, abs_of_nonneg (by nlinarith [h1d.1, sq_nonneg ‖h‖])]
  nlinarith [h1d.2, hba2, sq_nonneg ‖h‖]

/-- **Excess-Modulus $W^{1,1}(0, T)$ Energy Identity**:
For `M_inf_sq ≥ 0` and uniformly bounded `‖ψ(t, x)‖ ≤ B`, proves that
`t ↦ ∫_Ω max(‖ψ(t,x)‖² - M_inf_sq, 0) * Re(ψ(t,x)* dtψ(t,x)) dx` is integrable on `(0, T)` and
`4 ∫_{Ioo 0 T} ∫_Ω max(‖ψ(t,x)‖² - M_inf_sq, 0) * Re(ψ(t,x)* dtψ(t,x)) dx dt
  = ∫_Ω (max(‖ψ(T)‖² - M_inf_sq, 0))² dx - ∫_Ω (max(‖ψ(0)‖² - M_inf_sq, 0))² dx`. -/
theorem complex_L2_excess_energy_identity {d : ℕ} {Ω : Set (Ed d)} (hvol : volume Ω ≠ ⊤)
    {M_inf_sq B T : ℝ} (hM0 : 0 ≤ M_inf_sq) (hB : 0 ≤ B) (hT : 0 < T)
    (ψ dtψ : ℝ → Ed d → ℂ)
    (hψ_bd : ∀ t ∈ Icc (0 : ℝ) T, ∀ᵐ x ∂volume.restrict Ω, ‖ψ t x‖ ≤ B)
    (hψ_lp : ∀ t, MemLp (fun x => toR2 (ψ t x)) 2 (volume.restrict Ω))
    (hdtψ_lp : ∀ t, MemLp (fun x => toR2 (dtψ t x)) 2 (volume.restrict Ω))
    (hψ_cont : ContinuousOn (fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x))) (Icc 0 T))
    (hdtψ_mem : MemLp (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))) 2 (volume.restrict (Ioo 0 T)))
    (hw : HasWeakTimeDeriv T
      (fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x)))
      (fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x)))) :
    Integrable (fun t => ∫ x in Ω, max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * dtψ t x).re)
      (volume.restrict (Ioo 0 T)) ∧
    4 * (∫ t in Ioo (0 : ℝ) T, ∫ x in Ω, max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * dtψ t x).re) =
      (∫ x in Ω, (max (‖ψ T x‖ ^ 2 - M_inf_sq) 0) ^ 2) -
      (∫ x in Ω, (max (‖ψ 0 x‖ ^ 2 - M_inf_sq) 0) ^ 2) := by
  have hfin : IsFiniteMeasure (volume.restrict Ω) := ⟨by simp [hvol.lt_top]⟩
  let u : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) :=
    fun t => (hψ_lp t).toLp (fun x => toR2 (ψ t x))
  let du : ℝ → Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) :=
    fun t => (hdtψ_lp t).toLp (fun x => toR2 (dtψ t x))
  let F : ℝ → ℝ := fun t => ∫ x in Ω, (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2
  have hmax_m : ∀ t, AEStronglyMeasurable (fun x => max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) (volume.restrict Ω) := fun t => by
    have h1 : AEStronglyMeasurable (fun x => ‖ψ t x‖ ^ 2 - M_inf_sq) (volume.restrict Ω) :=
      (((hψ_lp t).aestronglyMeasurable.norm.pow 2).congr (ae_of_all _ fun x => by simp [norm_toR2])).sub
        aestronglyMeasurable_const
    exact h1.sup aestronglyMeasurable_const
  have hI_F : ∀ t ∈ Icc (0 : ℝ) T, Integrable (fun x => (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2) (volume.restrict Ω) := by
    intro t ht
    refine MemLp.integrable one_le_two (MemLp.of_bound ((hmax_m t).pow 2) ((B ^ 2) ^ 2) ?_)
    filter_upwards [hψ_bd t ht] with x hx
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    have hm_le : max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 ≤ B ^ 2 :=
      max_le (by nlinarith [norm_nonneg (ψ t x)]) (sq_nonneg B)
    have hm_nn : 0 ≤ max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 := le_max_right _ _
    nlinarith
  have hAC_u := hw.absolutelyContinuous hT hψ_cont hdtψ_mem
  let K : ℝ := 4 * B ^ 3 * Real.sqrt (volume Ω).toReal
  have hK_nn : 0 ≤ K := by positivity
  have hF_AC : AbsolutelyContinuousOnInterval F 0 T := by
    have hLip : LipschitzWith ⟨K, hK_nn⟩ (fun v : Lp (EuclideanSpace ℝ (Fin 2)) 2 (volume.restrict Ω) => K • v) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn]; rfl
    have hscale := hLip.comp_absolutelyContinuousOnInterval hAC_u
    apply squeeze_zero' (Eventually.of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg) _ hscale
    rw [eventually_inf_principal]
    filter_upwards with p hp
    refine Finset.sum_le_sum fun i hi => ?_
    have ha : (p.2 i).1 ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using (hp.1 i hi).1
    have hb : (p.2 i).2 ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using (hp.1 i hi).2
    set a := (p.2 i).1; set b := (p.2 i).2
    dsimp only [Function.comp_apply]
    rw [Real.dist_eq, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK_nn]
    have hsub_int : F a - F b = ∫ x in Ω,
        ((max (‖ψ a x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ b x‖ ^ 2 - M_inf_sq) 0) ^ 2) := by
      dsimp only [F]; rw [← integral_sub (hI_F a ha) (hI_F b hb)]
    rw [hsub_int]
    have hpt : ∀ᵐ x ∂volume.restrict Ω,
        ‖(max (‖ψ a x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ b x‖ ^ 2 - M_inf_sq) 0) ^ 2‖ ≤
        (4 * B ^ 3) * ‖(u a - u b) x‖ := by
      filter_upwards [hψ_bd a ha, hψ_bd b hb, (hψ_lp a).coeFn_toLp, (hψ_lp b).coeFn_toLp,
        Lp.coeFn_sub (u a) (u b)] with x hψa hψb hua hub hsub
      rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hua, hub, ← toR2_sub, norm_toR2]
      set ma := max (‖ψ a x‖ ^ 2 - M_inf_sq) 0
      set mb := max (‖ψ b x‖ ^ 2 - M_inf_sq) 0
      have hfac : ma ^ 2 - mb ^ 2 = (ma + mb) * (ma - mb) := by ring
      rw [hfac, abs_mul, abs_of_nonneg (add_nonneg (le_max_right _ _) (le_max_right _ _))]
      have hsum_le : ma + mb ≤ 2 * B ^ 2 := by
        have ha2 : ma ≤ B ^ 2 := max_le (by nlinarith [norm_nonneg (ψ a x)]) (sq_nonneg B)
        have hb2 : mb ≤ B ^ 2 := max_le (by nlinarith [norm_nonneg (ψ b x)]) (sq_nonneg B)
        linarith
      have hdiff_le : |ma - mb| ≤ 2 * B * ‖ψ a x - ψ b x‖ := by
        have h1 : |ma - mb| ≤ |(‖ψ a x‖ ^ 2 - M_inf_sq) - (‖ψ b x‖ ^ 2 - M_inf_sq)| :=
          abs_max_sub_max_le_abs _ _ 0
        have h2 : (‖ψ a x‖ ^ 2 - M_inf_sq) - (‖ψ b x‖ ^ 2 - M_inf_sq) =
            (‖ψ a x‖ + ‖ψ b x‖) * (‖ψ a x‖ - ‖ψ b x‖) := by ring
        rw [h2, abs_mul, abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))] at h1
        exact le_trans h1 (mul_le_mul (by linarith) (abs_norm_sub_norm_le _ _) (abs_nonneg _) (by positivity))
      calc (ma + mb) * |ma - mb| ≤ (2 * B ^ 2) * (2 * B * ‖ψ a x - ψ b x‖) :=
            mul_le_mul hsum_le hdiff_le (abs_nonneg _) (by positivity)
        _ = (4 * B ^ 3) * ‖ψ a x - ψ b x‖ := by ring
    have hL1 : ∫ x in Ω, ‖(u a - u b) x‖ ≤ Real.sqrt (volume Ω).toReal * ‖u a - u b‖ := by
      have hcs := abs_real_inner_le_norm (memLp_const (1 : ℝ) |>.toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω))
        ((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))
      have hin : inner ℝ ((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω))
          ((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖)) =
          ∫ x in Ω, ‖(u a - u b) x‖ := by
        rw [L2.inner_def]; refine integral_congr_ae ?_
        filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp, (Lp.memLp (u a - u b)).norm.coeFn_toLp] with x h1 h2
        rw [h1, h2]; simp
      have hn1 : ‖((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω))‖ =
          Real.sqrt (volume Ω).toReal := by
        rw [← Real.sqrt_sq (norm_nonneg _), ← real_inner_self_eq_norm_sq, L2.inner_def]
        congr 1
        have hae : (fun x : Ed d => inner ℝ (((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω)) x)
            (((memLp_const (1 : ℝ)).toLp (fun _ : Ed d => (1 : ℝ)) : Lp ℝ 2 (volume.restrict Ω)) x)) =ᵐ[volume.restrict Ω]
            fun _ => (1 : ℝ) := by
          filter_upwards [(memLp_const (1 : ℝ)).coeFn_toLp] with x h1; rw [h1]; simp
        rw [integral_congr_ae hae, setIntegral_const, smul_eq_mul, Measure.real, mul_one]
      have hn2 : ‖((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))‖ = ‖u a - u b‖ := by
        have hsq : ‖((Lp.memLp (u a - u b)).norm.toLp (fun x => ‖(u a - u b) x‖))‖ ^ 2 = ‖u a - u b‖ ^ 2 := by
          rw [← real_inner_self_eq_norm_sq, L2.inner_def, ← real_inner_self_eq_norm_sq, L2.inner_def]
          refine integral_congr_ae ?_
          filter_upwards [(Lp.memLp (u a - u b)).norm.coeFn_toLp] with x h1
          rw [h1, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, Real.norm_eq_abs, sq_abs]
        nlinarith [norm_nonneg ((Lp.memLp (u a - u b)).norm.toLp _), norm_nonneg (u a - u b)]
      rw [hin, hn1, hn2, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _)] at hcs
      exact hcs
    calc |∫ x in Ω, ((max (‖ψ a x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ b x‖ ^ 2 - M_inf_sq) 0) ^ 2)|
        ≤ ∫ x in Ω, ‖(max (‖ψ a x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ b x‖ ^ 2 - M_inf_sq) 0) ^ 2‖ := by
          rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
      _ ≤ ∫ x in Ω, (4 * B ^ 3) * ‖(u a - u b) x‖ :=
          integral_mono_ae ((hI_F a ha).sub (hI_F b hb)).norm (((Lp.memLp (u a - u b)).norm.integrable one_le_two).const_mul _) hpt
      _ = (4 * B ^ 3) * ∫ x in Ω, ‖(u a - u b) x‖ := integral_const_mul _ _
      _ ≤ (4 * B ^ 3) * (Real.sqrt (volume Ω).toReal * ‖u a - u b‖) :=
          mul_le_mul_of_nonneg_left hL1 (by positivity)
      _ = K * ‖u a - u b‖ := by dsimp only [K]; ring
  have hder : (fun t => deriv F t) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t => 4 * ∫ x in Ω, max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * dtψ t x).re) := by
    filter_upwards [hw.ae_hasDerivAt hT hψ_cont hdtψ_mem, ae_restrict_mem measurableSet_Ioo] with t ht hmem
    have htI : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2.le⟩
    let Wt : Ed d → ℝ := fun x => 4 * max (‖ψ t x‖ ^ 2 - M_inf_sq) 0
    have hWt_bd : ∀ᵐ x ∂volume.restrict Ω, |Wt x| ≤ 4 * B ^ 2 := by
      filter_upwards [hψ_bd t htI] with x hx
      dsimp only [Wt]
      rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 4), abs_of_nonneg (le_max_right _ _)]
      have hm : max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 ≤ B ^ 2 :=
        max_le (by nlinarith [norm_nonneg (ψ t x)]) (sq_nonneg B)
      linarith
    have hWt_m : AEStronglyMeasurable Wt (volume.restrict Ω) := (hmax_m t).const_mul 4
    let Lt := weightMulOp Wt (by positivity : 0 ≤ 4 * B ^ 2) hWt_m hWt_bd
    have hF_deriv : HasDerivAt F (inner ℝ (Lt (u t)) (du t)) t := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hu_slope := hasDerivAt_iff_tendsto_slope.mp ht
      have hlin : Tendsto (fun s => inner ℝ (Lt (u t)) (slope u t s)) (𝓝[≠] t) (𝓝 (inner ℝ (Lt (u t)) (du t))) :=
        ((innerSL ℝ (Lt (u t))).continuous.tendsto (du t)).comp hu_slope
      have herr : Tendsto (fun s => slope F t s - inner ℝ (Lt (u t)) (slope u t s)) (𝓝[≠] t) (𝓝 0) := by
        have hzero_lim : Tendsto (fun s => (6 * B ^ 2) * (|s - t| * ‖slope u t s‖ ^ 2)) (𝓝[≠] t) (𝓝 0) := by
          have h1 : Tendsto (fun s => |s - t|) (𝓝[≠] t) (𝓝 0) := by
            have hc : Continuous (fun s : ℝ => |s - t|) := (continuous_id.sub continuous_const).abs
            simpa using (hc.continuousAt (x := t)).tendsto.mono_left nhdsWithin_le_nhds
          have h2 : Tendsto (fun s => ‖slope u t s‖ ^ 2) (𝓝[≠] t) (𝓝 (‖du t‖ ^ 2)) :=
            (hu_slope.norm).pow 2
          simpa using (tendsto_const_nhds (x := 6 * B ^ 2)).mul (h1.mul h2)
        refine squeeze_zero_norm' ?_ hzero_lim
        filter_upwards [eventually_nhdsWithin_of_eventually_nhds (isOpen_Ioo.mem_nhds hmem),
          self_mem_nhdsWithin] with s hs_oo (hs_ne : s ≠ t)
        have hsI : s ∈ Icc (0 : ℝ) T := ⟨hs_oo.1.le, hs_oo.2.le⟩
        have hst_ne : s - t ≠ 0 := sub_ne_zero.mpr hs_ne
        have hlin_s : inner ℝ (Lt (u t)) (slope u t s) =
            (s - t)⁻¹ * ∫ x in Ω, 4 * max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * (ψ s x - ψ t x)).re := by
          rw [slope_def_module, real_inner_smul_right, L2.inner_def]
          congr 1; refine integral_congr_ae ?_
          filter_upwards [weightMulOp_coeFn Wt (by positivity) hWt_m hWt_bd (u t),
            (hψ_lp t).coeFn_toLp, (hψ_lp s).coeFn_toLp, Lp.coeFn_sub (u s) (u t)] with x h1 h2 h3 h4
          rw [h1, h2, h4, Pi.sub_apply, h3, h2, ← toR2_sub, real_inner_smul_left, inner_toR2]
        have hF_s : slope F t s = (s - t)⁻¹ * ∫ x in Ω,
            ((max (‖ψ s x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2) := by
          rw [slope_def_field, div_eq_inv_mul]; congr 1; dsimp only [F]
          rw [← integral_sub (hI_F s hsI) (hI_F t htI)]
        rw [hF_s, hlin_s, ← mul_sub, Real.norm_eq_abs, abs_mul, abs_inv]
        have hI_lin : Integrable (fun x => 4 * max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * (ψ s x - ψ t x)).re)
            (volume.restrict Ω) := by
          refine (L2.integrable_inner (Lt (u t)) (u s - u t)).congr ?_
          filter_upwards [weightMulOp_coeFn Wt (by positivity) hWt_m hWt_bd (u t),
            (hψ_lp t).coeFn_toLp, (hψ_lp s).coeFn_toLp, Lp.coeFn_sub (u s) (u t)] with x h1 h2 h3 h4
          rw [h1, h2, h4, Pi.sub_apply, h3, h2, ← toR2_sub, real_inner_smul_left, inner_toR2]
        have hI_diff : Integrable (fun x => (max (‖ψ s x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2)
            (volume.restrict Ω) := (hI_F s hsI).sub (hI_F t htI)
        rw [← integral_sub hI_diff hI_lin]
        have hpt_err : ∀ᵐ x ∂volume.restrict Ω,
            ‖(max (‖ψ s x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2 -
              4 * max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * (ψ s x - ψ t x)).re‖ ≤
            (6 * B ^ 2) * inner ℝ ((u s - u t) x) ((u s - u t) x) := by
          filter_upwards [hψ_bd t htI, hψ_bd s hsI, (hψ_lp t).coeFn_toLp, (hψ_lp s).coeFn_toLp,
            Lp.coeFn_sub (u s) (u t)] with x hψt hψs hut hus hsub
          rw [Real.norm_eq_abs, hsub, Pi.sub_apply, hus, hut, ← toR2_sub,
              real_inner_self_eq_norm_sq, norm_toR2_sq]
          exact complex_excess_sq_taylor hM0 hB hψt hψs
        have hint_err : |∫ x in Ω, ((max (‖ψ s x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2 -
              4 * max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * (ψ s x - ψ t x)).re)| ≤
            (6 * B ^ 2) * ‖u s - u t‖ ^ 2 := by
          calc |∫ x in Ω, _| ≤ ∫ x in Ω, ‖(max (‖ψ s x‖ ^ 2 - M_inf_sq) 0) ^ 2 - (max (‖ψ t x‖ ^ 2 - M_inf_sq) 0) ^ 2 -
                  4 * max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * (ψ s x - ψ t x)).re‖ := by
                rw [← Real.norm_eq_abs]; exact norm_integral_le_integral_norm _
            _ ≤ ∫ x in Ω, (6 * B ^ 2) * inner ℝ ((u s - u t) x) ((u s - u t) x) :=
                integral_mono_ae (hI_diff.sub hI_lin).norm ((L2.integrable_inner (u s - u t) (u s - u t)).const_mul _) hpt_err
            _ = (6 * B ^ 2) * ‖u s - u t‖ ^ 2 := by
                rw [integral_const_mul, ← L2.inner_def, real_inner_self_eq_norm_sq]
        have hslope_norm : ‖slope u t s‖ ^ 2 = |s - t|⁻¹ ^ 2 * ‖u s - u t‖ ^ 2 := by
          rw [slope_def_module, norm_smul, Real.norm_eq_abs, abs_inv, mul_pow]
        have hrew : |s - t|⁻¹ * ((6 * B ^ 2) * ‖u s - u t‖ ^ 2) =
            (6 * B ^ 2) * (|s - t| * ‖slope u t s‖ ^ 2) := by
          rw [hslope_norm]
          have ha_pos : 0 < |s - t| := abs_pos.mpr hst_ne
          field_simp [ha_pos.ne']
        calc |s - t|⁻¹ * |∫ x in Ω, _| ≤ |s - t|⁻¹ * ((6 * B ^ 2) * ‖u s - u t‖ ^ 2) :=
              mul_le_mul_of_nonneg_left hint_err (inv_nonneg.mpr (abs_nonneg _))
          _ = _ := hrew
      have hsum := hlin.add herr
      simpa only [add_zero, add_sub_cancel] using hsum
    rw [hF_deriv.deriv, L2.inner_def, ← integral_const_mul]
    refine integral_congr_ae ?_
    filter_upwards [weightMulOp_coeFn Wt (by positivity) hWt_m hWt_bd (u t),
      (hψ_lp t).coeFn_toLp, (hdtψ_lp t).coeFn_toLp] with x h1 h2 h3
    rw [h1, h2, h3, real_inner_smul_left, inner_toR2]; dsimp only [Wt]; ring
  have hI_1 : Integrable (fun t => ∫ x in Ω, max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * dtψ t x).re)
      (volume.restrict (Ioo 0 T)) := by
    have hmeas_der : AEStronglyMeasurable (deriv F) (volume.restrict (Ioo 0 T)) :=
      (measurable_deriv F).aestronglyMeasurable
    have hmeas_1 : AEStronglyMeasurable
        (fun t => ∫ x in Ω, max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * dtψ t x).re)
        (volume.restrict (Ioo 0 T)) := by
      have h4 := hmeas_der.congr hder
      have hinv := h4.const_mul ((4 : ℝ)⁻¹)
      exact hinv.congr (ae_of_all _ fun t => by ring)
    obtain ⟨Cu, hCu_nn, hCu⟩ : ∃ Cu : ℝ, 0 ≤ Cu ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ≤ Cu := by
      have hcomp := isCompact_Icc.image_of_continuousOn hψ_cont.norm
      obtain ⟨C0, hC0⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
      refine ⟨max C0 0, le_max_right _ _, fun t ht => ?_⟩
      have hm := hC0 ⟨t, ht, rfl⟩
      rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
      exact le_trans hm (le_max_left _ _)
    have hdom : Integrable (fun t => (B ^ 2 * Cu) * ‖du t‖) (volume.restrict (Ioo 0 T)) := by
      have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
      exact (hdtψ_mem.norm.integrable one_le_two).const_mul (B ^ 2 * Cu)
    refine hdom.mono' hmeas_1 ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t hmem
    have htI : t ∈ Icc (0 : ℝ) T := ⟨hmem.1.le, hmem.2.le⟩
    let Wt : Ed d → ℝ := fun x => max (‖ψ t x‖ ^ 2 - M_inf_sq) 0
    have hWt_bd : ∀ᵐ x ∂volume.restrict Ω, |Wt x| ≤ B ^ 2 := by
      filter_upwards [hψ_bd t htI] with x hx
      dsimp only [Wt]; rw [abs_of_nonneg (le_max_right _ _)]
      exact max_le (by nlinarith [norm_nonneg (ψ t x)]) (sq_nonneg B)
    let Lt := weightMulOp Wt (sq_nonneg B) (hmax_m t) hWt_bd
    have heq_in : (∫ x in Ω, max (‖ψ t x‖ ^ 2 - M_inf_sq) 0 * (star (ψ t x) * dtψ t x).re) =
        inner ℝ (Lt (u t)) (du t) := by
      rw [L2.inner_def]; refine integral_congr_ae ?_
      filter_upwards [weightMulOp_coeFn Wt (sq_nonneg B) (hmax_m t) hWt_bd (u t),
        (hψ_lp t).coeFn_toLp, (hdtψ_lp t).coeFn_toLp] with x h1 h2 h3
      rw [h1, h2, h3, real_inner_smul_left, inner_toR2]
    rw [heq_in, Real.norm_eq_abs]
    have hLt_op : ‖Lt (u t)‖ ≤ B ^ 2 * ‖u t‖ := by
      have hsq : ‖Lt (u t)‖ ^ 2 ≤ (B ^ 2 * ‖u t‖) ^ 2 := by
        rw [← real_inner_self_eq_norm_sq, L2.inner_def, mul_pow, ← real_inner_self_eq_norm_sq,
            L2.inner_def, ← integral_const_mul]
        refine integral_mono_ae (L2.integrable_inner _ _) ((L2.integrable_inner (u t) (u t)).const_mul _) ?_
        filter_upwards [weightMulOp_coeFn Wt (sq_nonneg B) (hmax_m t) hWt_bd (u t), hWt_bd] with x hx hWx
        rw [hx, real_inner_self_eq_norm_sq, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs, mul_pow]
        exact mul_le_mul_of_nonneg_right (by nlinarith [abs_nonneg (Wt x)]) (sq_nonneg _)
      nlinarith [norm_nonneg (Lt (u t)), mul_nonneg (sq_nonneg B) (norm_nonneg (u t))]
    calc |inner ℝ (Lt (u t)) (du t)| ≤ ‖Lt (u t)‖ * ‖du t‖ := abs_real_inner_le_norm _ _
      _ ≤ (B ^ 2 * ‖u t‖) * ‖du t‖ := mul_le_mul_of_nonneg_right hLt_op (norm_nonneg _)
      _ ≤ (B ^ 2 * Cu) * ‖du t‖ :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hCu t htI) (sq_nonneg B)) (norm_nonneg _)
  have he := hF_AC.integral_deriv_eq_sub
  rw [intervalIntegral.integral_of_le hT.le, ← restrict_Ioo_eq_restrict_Ioc, integral_congr_ae hder,
      integral_const_mul] at he
  exact ⟨hI_1, he⟩

end SuperconductorCurrentLaw
