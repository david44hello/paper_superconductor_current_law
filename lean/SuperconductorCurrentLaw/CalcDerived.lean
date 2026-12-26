-- Copyright (C) Dave Goel 2026--now. Licensed under the Apache License 2.0; see LICENSE.
-- Author: Dave Goel
module

public import SuperconductorCurrentLaw.SobolevHelpers
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Ring

/-!
# Derived `H¹ ∩ L^∞` Operations from `ClassicalSobolevCalculus`

Constructs `mulRC`, `mulRR`, `sqR`, `normSq`, `posPartLinf`, `expI`, and `minDivTrunc`
purely from the four textbook fields of `ClassicalSobolevCalculus` (O.2) and `TraceOp`.
-/

@[expose] public section

namespace SuperconductorCurrentLaw

open MeasureTheory Set Filter Topology Real
open scoped ENNReal NNReal BigOperators

variable {d : ℕ} {D : GLDomain d} {tr : TraceOp D}

/-- Real-complex product `f * ψ` in `H¹ ∩ L^∞`. -/
theorem mulRC_exists (hSob : ClassicalSobolevCalculus D tr)
    (f : WeakH1LinfR D.Ω) (ψ : WeakH1LinfC D.Ω) :
    ∃ w : WeakH1LinfC D.Ω,
      (∀ x, w.val x = (f.val x : ℂ) * ψ.val x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω,
        w.grad x i = (f.grad x i : ℂ) * ψ.val x + (f.val x : ℂ) * ψ.grad x i) ∧
      (∀ᵐ x ∂D.surf, tr.traceC w.toWeakH1C x = (tr.traceR f.toWeakH1R x : ℂ) * tr.traceC ψ.toWeakH1C x) := by
  obtain ⟨w, hval, hgrad, htr⟩ := hSob.mulCC f.toC ψ
  refine ⟨w, hval, hgrad, ?_⟩
  have htrf := tr.trace_ofReal f.toWeakH1R f.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
  filter_upwards [htr, htrf] with x hx1 hx2
  rw [hx1, hx2]

/-- Real-real product `f * g` in `H¹ ∩ L^∞`. -/
theorem mulRR_exists (hSob : ClassicalSobolevCalculus D tr)
    (f g : WeakH1LinfR D.Ω) :
    ∃ w : WeakH1LinfR D.Ω,
      (∀ x, w.val x = f.val x * g.val x) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω,
        w.grad x i = f.grad x i * g.val x + f.val x * g.grad x i) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w.toWeakH1R x = tr.traceR f.toWeakH1R x * tr.traceR g.toWeakH1R x) := by
  obtain ⟨wc, hval, hgrad, htr⟩ := hSob.mulCC f.toC g.toC
  refine ⟨wc.rePart, ?_, ?_, ?_⟩
  · intro x
    simp [WeakH1LinfC.rePart, hval x, WeakH1LinfR.toC, WeakH1R.toC]
  · intro i
    filter_upwards [hgrad i] with x hx
    simp [WeakH1LinfC.rePart, hx, WeakH1LinfR.toC, WeakH1R.toC]
  · have htr_re := tr.traceC_re wc.toWeakH1C wc.rePart.toWeakH1R (ae_of_all _ fun _ => rfl)
    have htrf := tr.trace_ofReal f.toWeakH1R f.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htrg := tr.trace_ofReal g.toWeakH1R g.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
    filter_upwards [htr_re, htr, htrf, htrg] with x hx1 hx2 hx3 hx4
    rw [hx1, hx2, hx3, hx4]
    simp

/-- Squared modulus `‖ψ‖²` in `H¹(Ω; ℝ) ∩ L^∞(Ω)` with weak gradient `2 Re(ψ* ∇ψ) = 2 Re(ψ* Dψ)`. -/
theorem normSq_exists (hSob : ClassicalSobolevCalculus D tr) (ψ : WeakH1LinfC D.Ω) :
    ∃ w : WeakH1LinfR D.Ω,
      (∀ x, w.val x = ‖ψ.val x‖ ^ 2) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω,
        w.grad x i = 2 * (star (ψ.val x) * ψ.grad x i).re) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w.toWeakH1R x = ‖tr.traceC ψ.toWeakH1C x‖ ^ 2) := by
  obtain ⟨wc, hval, hgrad, htr⟩ := hSob.mulCC ψ.conj ψ
  refine ⟨wc.rePart, ?_, ?_, ?_⟩
  · intro x
    change (wc.val x).re = ‖ψ.val x‖ ^ 2
    rw [hval x]
    change (star (ψ.val x) * ψ.val x).re = ‖ψ.val x‖ ^ 2
    rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq, Complex.ofReal_re]
  · intro i
    filter_upwards [hgrad i] with x hx
    change (wc.grad x i).re = _
    rw [hx]
    change (star (ψ.grad x i) * ψ.val x + star (ψ.val x) * ψ.grad x i).re = _
    simp only [Complex.add_re, Complex.star_def, Complex.mul_re, Complex.conj_re, Complex.conj_im]
    ring
  · have htr_re := tr.traceC_re wc.toWeakH1C wc.rePart.toWeakH1R (ae_of_all _ fun _ => rfl)
    have htr_conj := tr.traceC_conj ψ.toWeakH1C ψ.conj.toWeakH1C (ae_of_all _ fun _ => rfl)
    filter_upwards [htr_re, htr, htr_conj] with x hx1 hx2 hx3
    rw [hx1, hx2, hx3, mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq,
      Complex.ofReal_re]

/-- Equality `Re(ψ* ∇ψ) = Re(ψ* Dψ)` since `-i A |ψ|²` is purely imaginary. -/
theorem re_star_grad_eq_re_star_covGrad {A : Ed d → Fin d → ℝ}
    (ψ : ℂ) (g : Fin d → ℂ) (x : Ed d) (i : Fin d) :
    (star ψ * g i).re = (star ψ * covGrad A (fun _ => ψ) (fun _ => g) x i).re := by
  unfold covGrad
  have h1 : star ψ * (g i - Complex.I * (A x i : ℂ) * ψ) =
      star ψ * g i - Complex.I * ((A x i * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by
    have hψ : star ψ * ψ = ((‖ψ‖ ^ 2 : ℝ) : ℂ) := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    calc star ψ * (g i - Complex.I * (A x i : ℂ) * ψ)
        = star ψ * g i - Complex.I * (A x i : ℂ) * (star ψ * ψ) := by ring
      _ = star ψ * g i - Complex.I * ((A x i * ‖ψ‖ ^ 2 : ℝ) : ℂ) := by rw [hψ]; push_cast; ring
  rw [h1, Complex.sub_re, mul_comm Complex.I, Complex.re_ofReal_mul]
  simp

/-- Bounded positive-part truncation `(u)_+ = max(u, 0)` in `H¹ ∩ L^∞`. -/
theorem posPartLinf_exists (hSob : ClassicalSobolevCalculus D tr) (u : WeakH1LinfR D.Ω) :
    ∃ w : WeakH1LinfR D.Ω,
      (∀ x, w.val x = max (u.val x) 0) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω,
        w.grad x i = if 0 < u.val x then u.grad x i else 0) ∧
      (∀ᵐ x ∂D.surf, tr.traceR w.toWeakH1R x = max (tr.traceR u.toWeakH1R x) 0) := by
  obtain ⟨w, hval, hgrad, htr⟩ := hSob.posPart u.toWeakH1R
  refine ⟨⟨w, u.bound, u.bound_nonneg, ?_⟩, hval, hgrad, htr⟩
  filter_upwards [u.ae_le] with x hx
  rw [hval x, abs_of_nonneg (le_max_right _ _)]
  exact max_le (le_trans (le_abs_self _) hx) u.bound_nonneg

/-- Unitary phase exponential `e^{i θ}` in `H¹(Ω; ℂ) ∩ L^∞(Ω; ℂ)` for `θ ∈ H¹(Ω; ℝ) ∩ L^∞(Ω)`. -/
theorem expI_exists (hSob : ClassicalSobolevCalculus D tr) (θ : WeakH1LinfR D.Ω) :
    ∃ w : WeakH1LinfC D.Ω,
      (∀ x, w.val x = Complex.exp (Complex.I * (θ.val x : ℂ))) ∧
      (∀ i : Fin d, ∀ᵐ x ∂volume.restrict D.Ω,
        w.grad x i = Complex.I * (θ.grad x i : ℂ) * Complex.exp (Complex.I * (θ.val x : ℂ))) ∧
      (∀ᵐ x ∂D.surf, tr.traceC w.toWeakH1C x = Complex.exp (Complex.I * (tr.traceR θ.toWeakH1R x : ℂ))) := by
  obtain ⟨cθ, hcval, hcgrad, hctr⟩ := hSob.compC1 θ Real.cos (fun t => -Real.sin t)
    (fun t _ => Real.hasDerivAt_cos t) (Real.continuous_sin.neg.continuousOn)
  obtain ⟨sθ, hsval, hsgrad, hstr⟩ := hSob.compC1 θ Real.sin Real.cos
    (fun t _ => Real.hasDerivAt_sin t) Real.continuous_cos.continuousOn
  let isθ : WeakH1LinfC D.Ω := sθ.toC.smulC Complex.I
  let w : WeakH1LinfC D.Ω := {
    val := fun x => cθ.toC.val x + isθ.val x
    grad := fun x i => cθ.toC.grad x i + isθ.grad x i
    memLp_val := cθ.toC.memLp_val.add isθ.memLp_val
    memLp_grad := fun i => (cθ.toC.memLp_grad i).add (isθ.memLp_grad i)
    hasGrad := cθ.toC.hasGrad.add cθ.toC.memLp_val isθ.memLp_val cθ.toC.memLp_grad isθ.memLp_grad isθ.hasGrad
    bound := cθ.toC.bound + isθ.bound
    bound_nonneg := add_nonneg cθ.toC.bound_nonneg isθ.bound_nonneg
    ae_le := by
      filter_upwards [cθ.toC.ae_le, isθ.ae_le] with x h1 h2
      exact le_trans (norm_add_le _ _) (add_le_add h1 h2)
  }
  refine ⟨w, ?_, ?_, ?_⟩
  · intro x
    change (cθ.val x : ℂ) + Complex.I * (sθ.val x : ℂ) = _
    rw [hcval x, hsval x, mul_comm Complex.I (θ.val x : ℂ), Complex.exp_mul_I,
      Complex.ofReal_cos, Complex.ofReal_sin]
    ring
  · intro i
    filter_upwards [hcgrad i, hsgrad i] with x hcx hsx
    change (cθ.grad x i : ℂ) + Complex.I * (sθ.grad x i : ℂ) = _
    rw [hcx, hsx, mul_comm Complex.I (θ.val x : ℂ), Complex.exp_mul_I]
    push_cast
    linear_combination -Complex.I_sq * (Complex.sin ↑(θ.val x) * ↑(θ.grad x i))
  · have htr_add := tr.traceC_add cθ.toC.toWeakH1C isθ.toWeakH1C w.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_c := tr.trace_ofReal cθ.toWeakH1R cθ.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_s := tr.trace_ofReal sθ.toWeakH1R sθ.toC.toWeakH1C (ae_of_all _ fun _ => rfl)
    have htr_is := tr.traceC_smul Complex.I sθ.toC.toWeakH1C isθ.toWeakH1C (ae_of_all _ fun _ => rfl)
    filter_upwards [htr_add, htr_c, htr_is, htr_s, hctr, hstr] with x h1 h2 h3 h4 h5 h6
    rw [h1, h2, h3, h4, h5, h6, mul_comm Complex.I (tr.traceR θ.toWeakH1R x : ℂ),
      Complex.exp_mul_I, Complex.ofReal_cos, Complex.ofReal_sin]
    ring

end SuperconductorCurrentLaw
