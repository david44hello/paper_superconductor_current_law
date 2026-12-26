-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
-- Adapted weak-time FTC and energy-identity pattern from Yu Wang (arXiv:2610.02983v2, Apache-2.0).
module

public import Mathlib.Analysis.Calculus.BumpFunction.Normed
public import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
public import Mathlib.Analysis.Calculus.ContDiff.Deriv
public import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff
public import Mathlib.Analysis.InnerProductSpace.Calculus
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.AbsolutelyContinuousFun
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Ring

/-!
# Bochner–Sobolev Weak Time Derivatives and $W^{1,1}(0, T)$ Energy Identities

Develops the genuine Hilbert-space $H^1(0, T; H)$ calculus from distributional weak time
derivatives against $C_c^\infty((0, T); \mathbb{R})$ test functions:
- `HasWeakTimeDeriv T u du`: distributional weak time derivative on $(0, T)$.
- `HasWeakTimeDeriv.integral_eq`: Bochner fundamental theorem $u(t) - u(0) = \int_0^t du(s)\,ds$.
- `HasWeakTimeDeriv.absolutelyContinuous` and `HasWeakTimeDeriv.ae_hasDerivAt`.
- `HasWeakTimeDeriv.energy_identity`:
  $2 \int_0^T \langle u(t), du(t) \rangle_{\mathbb{R}}\,dt = \|u(T)\|^2 - \|u(0)\|^2$.
- `HasWeakTimeDeriv.symmOp_energy_identity`:
  $2 \int_0^T \langle L(u(t)), du(t) \rangle_{\mathbb{R}}\,dt = \langle L(u(T)), u(T) \rangle - \langle L(u(0)), u(0) \rangle$
  for any bounded symmetric linear operator $L : H \to_L H$.
- `HasWeakTimeDeriv.scalar_ftc`: $\int_0^T df(t)\,dt = f(T) - f(0)$ for scalar $f \in H^1(0, T; \mathbb{R})$.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology
open scoped ENNReal NNReal ContDiff

/-- Distributional weak time derivative `∂_t u = du` on `(0, T)` for an `H`-valued trajectory. -/
def HasWeakTimeDeriv {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H]
    (T : ℝ) (u du : ℝ → H) : Prop :=
  ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
    ∫ t in Ioo 0 T, deriv φ t • u t = - ∫ t in Ioo 0 T, φ t • du t

section Helpers

private theorem time_compact_subset_bounds {T : ℝ} (hT : 0 < T) {K : Set ℝ}
    (hK : IsCompact K) (hsub : K ⊆ Ioo 0 T) :
    ∃ a b : ℝ, 0 < a ∧ a < b ∧ b < T ∧ K ⊆ Ioo a b := by
  let L := K ∪ {T / 2}
  have hc : IsCompact L := hK.union isCompact_singleton
  have hn : L.Nonempty := ⟨T / 2, Or.inr rfl⟩
  have hs : L ⊆ Ioo 0 T := by
    intro x hx
    rcases hx with hx | hx
    · exact hsub hx
    · subst hx; exact ⟨by linarith, by linarith⟩
  obtain ⟨c, hcmin⟩ := hc.exists_isLeast hn
  obtain ⟨d, hdmax⟩ := hc.exists_isGreatest hn
  refine ⟨c / 2, (d + T) / 2, ?_, ?_, ?_, ?_⟩
  · linarith [(hs hcmin.1).1]
  · have := hcmin.2 hdmax.1
    linarith [(hs hcmin.1).1, (hs hdmax.1).2]
  · linarith [(hs hdmax.1).2]
  · intro x hx
    have hcx := hcmin.2 (Or.inl hx)
    have hxd := hdmax.2 (Or.inl hx)
    exact ⟨by linarith [(hs hcmin.1).1], by linarith [(hs hdmax.1).2]⟩

private theorem exists_time_test_primitive {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : ContDiff ℝ (⊤ : ℕ∞) f) (hc : HasCompactSupport f)
    (hs : tsupport f ⊆ Ioo 0 T) (hi : ∫ t, f t = 0) :
    ∃ F : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) F ∧ HasCompactSupport F ∧
      tsupport F ⊆ Ioo 0 T ∧ deriv F = f := by
  obtain ⟨a, b, ha, hab, hb, hsup⟩ := time_compact_subset_bounds hT hc hs
  let F : ℝ → ℝ := fun x => ∫ t in a..x, f t
  have hd : ∀ x : ℝ, HasDerivAt F (f x) x := fun x =>
    intervalIntegral.integral_hasDerivAt_right (hf.continuous.intervalIntegrable _ _)
      hf.continuous.stronglyMeasurable.stronglyMeasurableAtFilter hf.continuous.continuousAt
  have hder : deriv F = f := funext fun x => (hd x).deriv
  have hsm : ContDiff ℝ (⊤ : ℕ∞) F := contDiff_infty_iff_deriv.mpr
    ⟨fun x => (hd x).differentiableAt, hder ▸ hf⟩
  have hzero : ∀ x : ℝ, x ∉ Icc a b → F x = 0 := by
    intro x hx
    rcases lt_or_ge x a with hxa | hax
    · change (∫ t in a..x, f t) = 0
      rw [intervalIntegral.integral_symm]
      suffices (∫ t in x..a, f t) = 0 by rw [this, neg_zero]
      calc (∫ t in x..a, f t) = ∫ t in x..a, (0 : ℝ) := by
            apply intervalIntegral.integral_congr
            intro t ht
            rw [uIcc_of_le hxa.le] at ht
            apply image_eq_zero_of_notMem_tsupport
            intro ht'
            exact (not_lt_of_ge ht.2) (hsup ht').1
        _ = 0 := by simp
    · have hbx : b < x := lt_of_not_ge (fun hxb => hx ⟨hax, hxb⟩)
      change (∫ t in a..x, f t) = 0
      rw [intervalIntegral.integral_eq_integral_of_support_subset, hi]
      intro t ht
      have h := hsup (subset_tsupport f ht)
      exact ⟨h.1, h.2.le.trans hbx.le⟩
  have hsF : tsupport F ⊆ Icc a b :=
    closure_minimal (fun x hx => by by_contra hn; exact hx (hzero x hn)) isClosed_Icc
  refine ⟨F, hsm, isCompact_Icc.of_isClosed_subset isClosed_closure hsF, ?_, hder⟩
  intro x hx
  have h := hsF hx
  exact ⟨ha.trans_le h.1, h.2.trans_lt hb⟩

private theorem exists_time_test_integral_one {T : ℝ} (hT : 0 < T) :
    ∃ ψ : ℝ → ℝ, ContDiff ℝ (⊤ : ℕ∞) ψ ∧ HasCompactSupport ψ ∧
      tsupport ψ ⊆ Ioo 0 T ∧ (∫ t, ψ t) = 1 := by
  let f : ContDiffBump (T / 2) :=
    ⟨T / 8, T / 4, by linarith, by linarith⟩
  refine ⟨f.normed volume, f.contDiff_normed, f.hasCompactSupport_normed, ?_, f.integral_normed⟩
  rw [f.tsupport_normed_eq, Real.closedBall_eq_Icc]
  intro x hx
  change T / 2 - T / 4 ≤ x ∧ x ≤ T / 2 + T / 4 at hx
  exact ⟨by linarith, by linarith⟩

private theorem setIntegral_Ioo_eq_intervalIntegral {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {T : ℝ} (hT : 0 < T) (f : ℝ → H) :
    (∫ t in Ioo 0 T, f t) = ∫ t in (0 : ℝ)..T, f t := by
  rw [intervalIntegral.integral_of_le hT.le, restrict_Ioo_eq_restrict_Ioc]

private theorem memLp_Ioo_of_continuousOn {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} (_hT : 0 < T) {f : ℝ → H} (hf : ContinuousOn f (Icc 0 T)) :
    MemLp f 2 (volume.restrict (Ioo 0 T)) := by
  have hbdd : ∃ C : ℝ, ∀ t ∈ Icc (0 : ℝ) T, ‖f t‖ ≤ C := by
    have hcomp := isCompact_Icc.image_of_continuousOn hf.norm
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 0, fun t ht => ?_⟩
    have hm := hC ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
    exact le_trans hm (le_max_left C 0)
  obtain ⟨C, hC⟩ := hbdd
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  refine MemLp.of_bound ((hf.mono Ioo_subset_Icc_self).aestronglyMeasurable measurableSet_Ioo) C ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
  exact hC t ⟨ht.1.le, ht.2.le⟩

private theorem intervalIntegrable_of_memLp_Ioo {H : Type*} [NormedAddCommGroup H]
    {T : ℝ} (hT : 0 < T) {f : ℝ → H} (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    IntervalIntegrable f volume 0 T := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  exact (intervalIntegrable_iff_integrableOn_Ioo_of_le hT.le).mpr (hf.integrable one_le_two)

private theorem setIntegral_Ioo_eq_integral_of_support {H : Type*} [NormedAddCommGroup H]
    [NormedSpace ℝ H] {T : ℝ} {f : ℝ → H} (hs : Function.support f ⊆ Ioo 0 T) :
    (∫ t in Ioo 0 T, f t) = ∫ t, f t :=
  setIntegral_eq_integral_of_forall_compl_eq_zero fun t ht => by
    by_contra hn; exact ht (hs hn)

end Helpers

section HilbertTime

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H]

omit [CompleteSpace H] in
theorem HasWeakTimeDeriv.congr_deriv {T : ℝ} {u du dv : ℝ → H}
    (hu : HasWeakTimeDeriv T u du) (hd : du =ᵐ[volume.restrict (Ioo 0 T)] dv) :
    HasWeakTimeDeriv T u dv := by
  intro φ hφ hc hs
  rw [hu φ hφ hc hs]
  congr 1
  refine integral_congr_ae ?_
  filter_upwards [hd] with t ht; rw [ht]

theorem HasWeakTimeDeriv.ae_const_of_zero {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : MemLp u 2 (volume.restrict (Ioo 0 T))) (hw : HasWeakTimeDeriv T u (fun _ => 0)) :
    ∃ c : H, u =ᵐ[volume.restrict (Ioo 0 T)] (fun _ => c) := by
  have : IsFiniteMeasure (volume.restrict (Ioo (0 : ℝ) T)) := ⟨by simp [Real.volume_Ioo]⟩
  obtain ⟨ψ, hψ, hcψ, hsψ, hiψ⟩ := exists_time_test_integral_one hT
  let c : H := ∫ t in Ioo 0 T, ψ t • u t
  have hint : ∀ (φ : ℝ → ℝ), Continuous φ → Integrable (fun t => φ t • u t) (volume.restrict (Ioo 0 T)) :=
    fun φ hφ => (memLp_Ioo_of_continuousOn hT hφ.continuousOn).smul hu |>.integrable le_rfl
  have htest : ∀ (φ : ℝ → ℝ), ContDiff ℝ (⊤ : ℕ∞) φ → HasCompactSupport φ → tsupport φ ⊆ Ioo 0 T →
      (∫ t in Ioo 0 T, φ t • u t) = (∫ t, φ t) • c := by
    intro φ hφ hcφ hsφ
    let k : ℝ := ∫ t, φ t
    let f : ℝ → ℝ := fun t => φ t - k * ψ t
    have hf : ContDiff ℝ (⊤ : ℕ∞) f := hφ.sub (contDiff_const.mul hψ)
    have hcf : HasCompactSupport f := hcφ.sub (hcψ.mul_left (f := fun _ => k))
    have hsf : tsupport f ⊆ Ioo 0 T :=
      (tsupport_sub _ _).trans (union_subset hsφ ((tsupport_mul_subset_right (f := fun _ => k) (g := ψ)).trans hsψ))
    have hif : ∫ t, f t = 0 := by
      change (∫ t, φ t - k * ψ t) = 0
      rw [integral_sub (hφ.continuous.integrable_of_hasCompactSupport hcφ)
        ((hψ.continuous.integrable_of_hasCompactSupport hcψ).const_mul k), integral_const_mul, hiψ]
      dsimp [k]; ring
    obtain ⟨F, hF, hcF, hsF, hdF⟩ := exists_time_test_primitive hT hf hcf hsf hif
    have hz := hw F hF hcF hsF
    rw [hdF] at hz
    simp only [smul_zero, integral_zero, neg_zero] at hz
    change (∫ t in Ioo 0 T, (φ t - k * ψ t) • u t) = 0 at hz
    simp_rw [sub_smul, mul_smul] at hz
    have hik : Integrable (fun t => k • (ψ t • u t)) (volume.restrict (Ioo 0 T)) :=
      (hint ψ hψ.continuous).smul k
    rw [integral_sub (hint φ hφ.continuous) hik, integral_smul] at hz
    exact sub_eq_zero.mp hz
  have huc : MemLp (fun t => u t - c) 2 (volume.restrict (Ioo 0 T)) := hu.sub (memLp_const c)
  have hz := isOpen_Ioo.ae_eq_zero_of_integral_contDiff_smul_eq_zero
    ((huc.locallyIntegrable one_le_two).locallyIntegrableOn (Ioo 0 T))
    (fun φ hφ hcφ hsφ => by
      have hcint : Integrable (fun t => φ t • c) (volume.restrict (Ioo 0 T)) :=
        ((memLp_Ioo_of_continuousOn hT hφ.continuous.continuousOn).integrable one_le_two).smul_const c
      simp_rw [smul_sub]
      rw [integral_sub (hint φ hφ.continuous) hcint, integral_smul_const, htest φ hφ hcφ hsφ,
          setIntegral_Ioo_eq_integral_of_support ((subset_tsupport φ).trans hsφ), sub_self])
  refine ⟨c, ?_⟩
  filter_upwards [hz, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  exact sub_eq_zero.mp (ht hmem)

theorem HasWeakTimeDeriv.const_of_zero {T : ℝ} (hT : 0 < T) {u : ℝ → H}
    (hu : ContinuousOn u (Icc 0 T)) (hw : HasWeakTimeDeriv T u (fun _ => 0)) :
    ∀ t ∈ Icc 0 T, u t = u 0 := by
  obtain ⟨c, hc⟩ := hw.ae_const_of_zero hT (memLp_Ioo_of_continuousOn hT hu)
  have ha : u =ᵐ[volume.restrict (Icc 0 T)] (fun _ => c) := by
    simpa only [restrict_Ioo_eq_restrict_Icc] using hc
  have he := Measure.eqOn_Icc_of_ae_eq volume hT.ne ha hu continuousOn_const
  intro t ht
  rw [he ht, he (left_mem_Icc.mpr hT.le)]

private theorem hasWeakTimeDeriv_scalar_primitive {T : ℝ} (hT : 0 < T) {f : ℝ → ℝ}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    HasWeakTimeDeriv T (fun t => ∫ x in (0 : ℝ)..t, f x) f := by
  let F : ℝ → ℝ := fun t => ∫ x in (0 : ℝ)..t, f x
  have hi := intervalIntegrable_of_memLp_Ioo hT hf
  have hAC := hi.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc
  intro φ hφ _ hsφ
  have hφAC : AbsolutelyContinuousOnInterval φ 0 T :=
    (hφ.of_le (by simp)).contDiffOn.absolutelyContinuousOnInterval
  have he := hφAC.integral_mul_deriv_eq_deriv_mul hAC
  have hzero : φ 0 = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl 0) (hsφ h).1)
  have hper : φ T = 0 := image_eq_zero_of_notMem_tsupport (fun h => (lt_irrefl T) (hsφ h).2)
  have hder : (∫ t in (0 : ℝ)..T, φ t * deriv F t) = ∫ t in (0 : ℝ)..T, φ t * f t := by
    apply intervalIntegral.integral_congr_ae
    filter_upwards [hi.ae_hasDerivAt_integral] with t ht hmem
    rw [(ht (uIoc_subset_uIcc hmem) 0 left_mem_uIcc).deriv]
  change (∫ t in (0 : ℝ)..T, φ t * deriv F t) =
    φ T * F T - φ 0 * F 0 - ∫ t in (0 : ℝ)..T, deriv φ t * F t at he
  rw [hder, hzero, hper, zero_mul, zero_mul, sub_self, zero_sub] at he
  rw [setIntegral_Ioo_eq_intervalIntegral hT, setIntegral_Ioo_eq_intervalIntegral hT]
  simp only [smul_eq_mul]
  exact (neg_eq_iff_eq_neg.mpr he).symm

theorem hasWeakTimeDeriv_primitive {T : ℝ} (hT : 0 < T) {f : ℝ → H}
    (hf : MemLp f 2 (volume.restrict (Ioo 0 T))) :
    HasWeakTimeDeriv T (fun t => ∫ x in (0 : ℝ)..t, f x) f := by
  let F : ℝ → H := fun t => ∫ x in (0 : ℝ)..t, f x
  have hi := intervalIntegrable_of_memLp_Ioo hT hf
  have hFc : ContinuousOn F (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hF := memLp_Ioo_of_continuousOn hT hFc
  intro φ hφ hcφ hsφ
  have hip : Integrable (fun t => φ t • f t) (volume.restrict (Ioo 0 T)) :=
    ((memLp_Ioo_of_continuousOn hT hφ.continuous.continuousOn).smul hf).integrable le_rfl
  have hid : Integrable (fun t => deriv φ t • F t) (volume.restrict (Ioo 0 T)) :=
    ((memLp_Ioo_of_continuousOn hT (hφ.continuous_deriv (by simp)).continuousOn).smul hF).integrable le_rfl
  apply ext_inner_left ℝ
  intro h
  let L : H →L[ℝ] ℝ := innerSL ℝ h
  have hLf : MemLp (fun t => L (f t)) 2 (volume.restrict (Ioo 0 T)) := hf.continuousLinearMap_comp L
  have hw := hasWeakTimeDeriv_scalar_primitive hT hLf φ hφ hcφ hsφ
  have hcomm : (fun t => ∫ x in (0 : ℝ)..t, L (f x)) =ᵐ[volume.restrict (Ioo 0 T)] (fun t => L (F t)) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioo] with t ht
    apply L.intervalIntegral_comp_comm
    exact hi.mono_set (by rw [uIcc_of_le hT.le, uIcc_of_le ht.1.le]; exact Icc_subset_Icc le_rfl ht.2.le)
  have htest : (∫ t in Ioo 0 T, deriv φ t * (∫ x in (0 : ℝ)..t, L (f x))) =
      ∫ t in Ioo 0 T, deriv φ t * L (F t) := by
    refine integral_congr_ae ?_; filter_upwards [hcomm] with t ht; rw [ht]
  simp only [smul_eq_mul] at hw
  rw [htest] at hw
  change L (∫ t in Ioo 0 T, deriv φ t • F t) = L (-(∫ t in Ioo 0 T, φ t • f t))
  rw [map_neg, ← L.integral_comp_comm hid, ← L.integral_comp_comm hip]
  simpa only [map_smul, smul_eq_mul] using hw

/-- **Bochner Fundamental Theorem of Calculus** for `H¹(0, T; H)`:
`u(t) - u(0) = ∫_0^t du(s) ds` for every `t ∈ [0, T]`. -/
theorem HasWeakTimeDeriv.integral_eq {T : ℝ} (hT : 0 < T) {u du : ℝ → H}
    (hw : HasWeakTimeDeriv T u du) (hu : ContinuousOn u (Icc 0 T))
    (hd : MemLp du 2 (volume.restrict (Ioo 0 T))) (t : ℝ) (ht : t ∈ Icc 0 T) :
    u t - u 0 = ∫ x in (0 : ℝ)..t, du x := by
  let F : ℝ → H := fun s => ∫ x in (0 : ℝ)..s, du x
  have hi := intervalIntegrable_of_memLp_Ioo hT hd
  have hFc : ContinuousOn F (Icc 0 T) := by
    simpa only [uIcc_of_le hT.le] using intervalIntegral.continuousOn_primitive_interval' hi left_mem_uIcc
  have hFw := hasWeakTimeDeriv_primitive hT hd
  have hz : HasWeakTimeDeriv T (fun s => u s - F s) (fun _ => 0) := by
    intro φ hφ hcφ hsφ
    have hφLp := memLp_Ioo_of_continuousOn hT (hφ.continuous_deriv (by simp)).continuousOn
    have hui : Integrable (fun s => deriv φ s • u s) (volume.restrict (Ioo 0 T)) :=
      (hφLp.smul (memLp_Ioo_of_continuousOn hT hu)).integrable le_rfl
    have hFi : Integrable (fun s => deriv φ s • F s) (volume.restrict (Ioo 0 T)) :=
      (hφLp.smul (memLp_Ioo_of_continuousOn hT hFc)).integrable le_rfl
    simp_rw [smul_sub]
    rw [integral_sub hui hFi, hw φ hφ hcφ hsφ, hFw φ hφ hcφ hsφ]
    simp
  have he := hz.const_of_zero hT (hu.sub hFc) t ht
  change u t - F t = u 0 - F 0 at he
  have hF0 : F 0 = 0 := intervalIntegral.integral_same
  rw [hF0, sub_zero] at he
  exact (sub_eq_iff_eq_add.mp he ▸ add_sub_cancel_left (u 0) (F t))

theorem HasWeakTimeDeriv.integral_eq_sub {T : ℝ} (hT : 0 < T) {u du : ℝ → H}
    (hw : HasWeakTimeDeriv T u du) (hu : ContinuousOn u (Icc 0 T))
    (hd : MemLp du 2 (volume.restrict (Ioo 0 T))) {a b : ℝ}
    (ha : a ∈ Icc 0 T) (hb : b ∈ Icc 0 T) :
    (∫ x in a..b, du x) = u b - u a := by
  have hi := intervalIntegrable_of_memLp_Ioo hT hd
  have hia : IntervalIntegrable du volume 0 a := hi.mono_set (by
    rw [uIcc_of_le hT.le, uIcc_of_le ha.1]; exact Icc_subset_Icc le_rfl ha.2)
  have hib : IntervalIntegrable du volume 0 b := hi.mono_set (by
    rw [uIcc_of_le hT.le, uIcc_of_le hb.1]; exact Icc_subset_Icc le_rfl hb.2)
  have he := intervalIntegral.integral_add_adjacent_intervals hia (hia.symm.trans hib)
  rw [← hw.integral_eq hT hu hd a ha, ← hw.integral_eq hT hu hd b hb] at he
  calc _ = (u b - u 0) - (u a - u 0) := eq_sub_of_add_eq' he
    _ = u b - u a := by abel

private theorem absolutelyContinuous_of_dist_le {E F : Type*} [PseudoMetricSpace E] [PseudoMetricSpace F]
    {u : ℝ → E} {v : ℝ → F} {a b : ℝ} (hv : AbsolutelyContinuousOnInterval v a b)
    (h : ∀ x ∈ uIcc a b, ∀ y ∈ uIcc a b, dist (u x) (u y) ≤ dist (v x) (v y)) :
    AbsolutelyContinuousOnInterval u a b := by
  apply squeeze_zero' ?_ ?_ hv
  · exact .of_forall fun _ => Finset.sum_nonneg fun _ _ => dist_nonneg
  rw [eventually_inf_principal]
  filter_upwards with p hp
  exact Finset.sum_le_sum fun i hi => h _ (hp.1 i hi).1 _ (hp.1 i hi).2

theorem HasWeakTimeDeriv.absolutelyContinuous {T : ℝ} (hT : 0 < T) {u du : ℝ → H}
    (hw : HasWeakTimeDeriv T u du) (hu : ContinuousOn u (Icc 0 T))
    (hd : MemLp du 2 (volume.restrict (Ioo 0 T))) :
    AbsolutelyContinuousOnInterval u 0 T := by
  have hi := intervalIntegrable_of_memLp_Ioo hT hd
  apply absolutelyContinuous_of_dist_le
    (hi.norm.absolutelyContinuousOnInterval_intervalIntegral (c := 0) left_mem_uIcc)
  intro a ha b hb
  have ha' : a ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using ha
  have hb' : b ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using hb
  have hia := hi.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc ha)
  have hib := hi.norm.mono_set (uIcc_subset_uIcc left_mem_uIcc hb)
  rw [dist_eq_norm, Real.dist_eq, ← hw.integral_eq_sub hT hu hd hb' ha',
    intervalIntegral.integral_interval_sub_left hia hib]
  exact intervalIntegral.norm_integral_le_abs_integral_norm

theorem HasWeakTimeDeriv.ae_hasDerivAt {T : ℝ} (hT : 0 < T) {u du : ℝ → H}
    (hw : HasWeakTimeDeriv T u du) (hu : ContinuousOn u (Icc 0 T))
    (hd : MemLp du 2 (volume.restrict (Ioo 0 T))) :
    ∀ᵐ t ∂volume.restrict (Ioo 0 T), HasDerivAt u (du t) t := by
  have he := (intervalIntegrable_of_memLp_Ioo hT hd).ae_hasDerivAt_integral
  filter_upwards [ae_restrict_of_ae he, ae_restrict_mem measurableSet_Ioo] with t ht hmem
  have hder := (ht (by simpa only [uIcc_of_le hT.le] using
    (show t ∈ Icc 0 T from ⟨hmem.1.le, hmem.2.le⟩)) 0 left_mem_uIcc).const_add (u 0)
  apply hder.congr_of_eventuallyEq
  filter_upwards [isOpen_Ioo.mem_nhds hmem] with x hx
  have h := hw.integral_eq hT hu hd x ⟨hx.1.le, hx.2.le⟩
  exact (sub_eq_iff_eq_add.mp h).trans (add_comm _ _)

/-- **Hilbert-Space $W^{1,1}(0, T)$ Energy Identity**:
`2 * ∫_0^T ⟪u(t), du(t)⟫_ℝ dt = ‖u(T)‖² - ‖u(0)‖²`. -/
theorem HasWeakTimeDeriv.energy_identity {T : ℝ} (hT : 0 < T) {u du : ℝ → H}
    (hw : HasWeakTimeDeriv T u du) (hu : ContinuousOn u (Icc 0 T))
    (hd : MemLp du 2 (volume.restrict (Ioo 0 T))) :
    2 * (∫ t in (0 : ℝ)..T, inner ℝ (u t) (du t)) = ‖u T‖ ^ 2 - ‖u 0‖ ^ 2 := by
  have hAC := hw.absolutelyContinuous hT hu hd
  have hnAC : AbsolutelyContinuousOnInterval (fun t => ‖u t‖) 0 T :=
    lipschitzWith_one_norm.comp_absolutelyContinuousOnInterval hAC
  have hsqAC : AbsolutelyContinuousOnInterval (fun t => ‖u t‖ ^ 2) 0 T := by
    simpa only [pow_two] using hnAC.fun_mul hnAC
  have he := hsqAC.integral_deriv_eq_sub
  rw [← setIntegral_Ioo_eq_intervalIntegral hT] at he
  have hder : (fun t => deriv (fun x => ‖u x‖ ^ 2) t) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t => 2 * inner ℝ (u t) (du t)) := by
    filter_upwards [hw.ae_hasDerivAt hT hu hd] with t ht
    exact ht.norm_sq.deriv
  rw [integral_congr_ae hder, integral_const_mul, setIntegral_Ioo_eq_intervalIntegral hT] at he
  exact he

/-- **Weighted Symmetric-Operator $W^{1,1}(0, T)$ Energy Identity**:
For any bounded symmetric linear operator `L : H →L[ℝ] H`,
`2 * ∫_0^T ⟪L (u t), du t⟫_ℝ dt = ⟪L (u T), u T⟫_ℝ - ⟪L (u 0), u 0⟫_ℝ`. -/
theorem HasWeakTimeDeriv.symmOp_energy_identity {T : ℝ} (hT : 0 < T) {u du : ℝ → H}
    (hw : HasWeakTimeDeriv T u du) (hu : ContinuousOn u (Icc 0 T))
    (hd : MemLp du 2 (volume.restrict (Ioo 0 T)))
    (L : H →L[ℝ] H) (hL : ∀ x y : H, inner ℝ (L x) y = inner ℝ x (L y)) :
    2 * (∫ t in (0 : ℝ)..T, inner ℝ (L (u t)) (du t)) =
      inner ℝ (L (u T)) (u T) - inner ℝ (L (u 0)) (u 0) := by
  have hAC := hw.absolutelyContinuous hT hu hd
  -- `t ↦ ⟪L (u t), u t⟫` is Lipschitz in `u(t)` on compact `[0, T]`, hence AC on `[0, T]`.
  obtain ⟨C, hC⟩ : ∃ C : ℝ, 0 ≤ C ∧ ∀ t ∈ Icc (0 : ℝ) T, ‖u t‖ ≤ C := by
    have hcomp := isCompact_Icc.image_of_continuousOn hu.norm
    obtain ⟨C, hC⟩ := hcomp.isBounded.subset_closedBall (0 : ℝ)
    refine ⟨max C 0, le_max_right _ _, fun t ht => ?_⟩
    have hm := hC ⟨t, ht, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right, Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] at hm
    exact le_trans hm (le_max_left _ _)
  let K : ℝ := ‖L‖ * (2 * C)
  have hK : 0 ≤ K := mul_nonneg (norm_nonneg L) (by linarith [hC.1])
  have hQ_AC : AbsolutelyContinuousOnInterval (fun t => inner ℝ (L (u t)) (u t)) 0 T := by
    have hLip : LipschitzWith ⟨K, hK⟩ (fun x : H => K • x) :=
      LipschitzWith.of_dist_le_mul fun x y => by
        rw [dist_eq_norm, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]; rfl
    have hscale : AbsolutelyContinuousOnInterval (fun t => K • u t) 0 T :=
      hLip.comp_absolutelyContinuousOnInterval hAC
    refine absolutelyContinuous_of_dist_le hscale fun a ha b hb => ?_
    have ha' : a ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using ha
    have hb' : b ∈ Icc 0 T := by simpa only [uIcc_of_le hT.le] using hb
    have hdiff : inner ℝ (L (u a)) (u a) - inner ℝ (L (u b)) (u b) =
        inner ℝ (L (u a - u b)) (u a + u b) := by
      rw [map_sub, inner_sub_left, inner_add_right, inner_add_right, hL (u b) (u a),
          real_inner_comm (u b) (L (u a))]
      ring
    rw [Real.dist_eq, hdiff, dist_eq_norm, ← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hK]
    calc |inner ℝ (L (u a - u b)) (u a + u b)|
        ≤ ‖L (u a - u b)‖ * ‖u a + u b‖ := abs_real_inner_le_norm _ _
      _ ≤ (‖L‖ * ‖u a - u b‖) * (‖u a‖ + ‖u b‖) :=
          mul_le_mul (L.le_opNorm _) (norm_add_le _ _) (norm_nonneg _) (by positivity)
      _ ≤ (‖L‖ * ‖u a - u b‖) * (2 * C) :=
          mul_le_mul_of_nonneg_left (by linarith [hC.2 a ha', hC.2 b hb']) (by positivity)
      _ = K * ‖u a - u b‖ := by dsimp only [K]; ring
  have he := hQ_AC.integral_deriv_eq_sub
  rw [← setIntegral_Ioo_eq_intervalIntegral hT] at he
  have hder : (fun t => deriv (fun x => inner ℝ (L (u x)) (u x)) t) =ᵐ[volume.restrict (Ioo 0 T)]
      (fun t => 2 * inner ℝ (L (u t)) (du t)) := by
    filter_upwards [hw.ae_hasDerivAt hT hu hd] with t ht
    have hLu : HasDerivAt (fun x => L (u x)) (L (du t)) t := L.hasFDerivAt.comp_hasDerivAt t ht
    have hQ := hLu.inner ℝ ht
    rw [hQ.deriv, hL (du t) (u t), real_inner_comm (du t) (L (u t))]; ring
  rw [integral_congr_ae hder, integral_const_mul, setIntegral_Ioo_eq_intervalIntegral hT] at he
  exact he

/-- Scalar FTC for `H¹(0, T; ℝ)`: `∫_0^T df(t) dt = f(T) - f(0)`. -/
theorem HasWeakTimeDeriv.scalar_ftc {T : ℝ} (hT : 0 < T) {f df : ℝ → ℝ}
    (hw : HasWeakTimeDeriv T f df) (hf : ContinuousOn f (Icc 0 T))
    (hd : MemLp df 2 (volume.restrict (Ioo 0 T))) :
    ∫ t in (0 : ℝ)..T, df t = f T - f 0 :=
  hw.integral_eq_sub hT hf hd (left_mem_Icc.mpr hT.le) (right_mem_Icc.mpr hT.le)

end HilbertTime

end SuperconductorCurrentLaw
