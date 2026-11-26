/-
Copyright 2026 Functor Foundation.

Licensed under the Apache License, Version 2.0 (the "License");
you may not use this file except in compliance with the License.
You may obtain a copy of the License at

    https://www.apache.org/licenses/LICENSE-2.0

Unless required by applicable law or agreed to in writing, software
distributed under the License is distributed on an "AS IS" BASIS,
WITHOUT WARRANTIES OR CONDITIONS OF ANY KIND, either express or implied.
See the License for the specific language governing permissions and
limitations under the License.
-/
import Funktor.P14.Convergence
import FormalConjecturesForMathlib.Analysis.SpecialFunctions.LandauKernel

/-!
# Scottish Book Problem 14: averages against a general kernel

`avgK κ s f x = ∫_Q f(y) κ(x - c - s (y - c)) dy`. For a smooth `κ` every partial derivative of
`avgK κ s f` is `avgK (∂ₘ κ) s f` (differentiation under the integral sign), and for a polynomial
`κ` the function `avgK κ s f` is a polynomial.
-/

open Set Filter Topology MeasureTheory Metric
open scoped ContDiff

namespace Funktor.ScottishBook14

variable {n : ℕ}

theorem contDiff_eval (P : MvPolynomial (Fin n) ℝ) :
    ContDiff ℝ ∞ fun x : Fin n → ℝ ↦ MvPolynomial.eval x P := by
  induction P using MvPolynomial.induction_on with
  | C a => simpa using contDiff_const
  | add p q hp hq => simpa using hp.add hq
  | mul_X p i hp => simpa using hp.mul (contDiff_apply ℝ ℝ i)

/-- The average against a general kernel. -/
noncomputable def avgK (κ : (Fin n → ℝ) → ℝ) (s : ℝ) (f : (Fin n → ℝ) → ℝ) (x : Fin n → ℝ) : ℝ :=
  ∫ y in Icc 0 1, f y * κ (x - ctr n - s • (y - ctr n))

theorem avg_eq_avgK (δ : ℝ) (f : (Fin n → ℝ) → ℝ) :
    avg δ f = avgK (fun z ↦ scl δ ^ n * mol n δ z) (scl δ) f := rfl

/-- **Averaging against a polynomial kernel gives a polynomial.** -/
theorem exists_eval_eq_avgK (K : MvPolynomial (Fin n) ℝ) (s : ℝ) {f : (Fin n → ℝ) → ℝ}
    (hf : IntegrableOn f (Icc 0 1)) :
    ∃ P : MvPolynomial (Fin n) ℝ, ∀ x, MvPolynomial.eval x P =
      avgK (fun z ↦ MvPolynomial.eval z K) s f x := by
  obtain ⟨P, hP⟩ := MvPolynomial.exists_eval_eq_integral K isCompact_Icc
    (by fun_prop : Continuous fun y : Fin n → ℝ ↦ ctr n + s • (y - ctr n)) hf
  refine ⟨P, fun x ↦ ?_⟩
  rw [hP, avgK]
  simp only [sub_add_eq_sub_sub]

/-- Differentiation of `avgK` under the integral sign, along a line. -/
theorem hasDerivAt_avgK_line {κ : (Fin n → ℝ) → ℝ} (hκ : ContDiff ℝ 1 κ) (s : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (Icc 0 1)) (x v : Fin n → ℝ) :
    HasDerivAt (fun r : ℝ ↦ avgK κ s f (x + r • v))
      (avgK (fun z ↦ fderiv ℝ κ z v) s f x) 0 := by
  set g : ℝ × (Fin n → ℝ) → Fin n → ℝ := fun q ↦ x + q.1 • v - ctr n - s • (q.2 - ctr n)
  have hg : Continuous g := by fun_prop
  have hKc : IsCompact (g '' (closedBall (0 : ℝ) 1 ×ˢ Icc 0 1)) :=
    ((isCompact_closedBall _ _).prod isCompact_Icc).image hg
  obtain ⟨C, hC⟩ := hKc.exists_bound_of_continuousOn
    (hκ.continuous_fderiv one_ne_zero).continuousOn
  have hdk : Differentiable ℝ κ := hκ.differentiable one_ne_zero
  have hcont : ∀ r : ℝ, Continuous fun y : Fin n → ℝ ↦ κ (x + r • v - ctr n - s • (y - ctr n)) :=
    fun r ↦ hκ.continuous.comp (by fun_prop)
  have hcont' : Continuous fun y : Fin n → ℝ ↦ fderiv ℝ κ (x - ctr n - s • (y - ctr n)) v :=
    ((hκ.continuous_fderiv one_ne_zero).comp (by fun_prop)).clm_apply continuous_const
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := volume.restrict (Icc 0 1))
    (F := fun r y ↦ f y * κ (x + r • v - ctr n - s • (y - ctr n)))
    (F' := fun r y ↦ f y * fderiv ℝ κ (x + r • v - ctr n - s • (y - ctr n)) v)
    (x₀ := (0 : ℝ)) (s := ball 0 1) (bound := fun y ↦ ‖f y‖ * (C * ‖v‖))
    (ball_mem_nhds 0 one_pos)
    (Eventually.of_forall fun r ↦ hf.aestronglyMeasurable.mul (hcont r).aestronglyMeasurable)
    ((hf.mul_continuousOn (hcont 0).continuousOn isCompact_Icc).integrable)
    (hf.aestronglyMeasurable.mul (by simpa using hcont'.aestronglyMeasurable))
    ((ae_restrict_iff' measurableSet_Icc).2 (Eventually.of_forall fun y hy r hr ↦ by
      rw [norm_mul]
      gcongr
      refine ((fderiv ℝ κ _).le_opNorm v).trans (mul_le_mul_of_nonneg_right (hC _ ?_)
        (norm_nonneg v))
      exact ⟨(r, y), ⟨mem_closedBall.2 (le_of_lt (mem_ball.1 hr)), hy⟩, rfl⟩))
    (hf.norm.mul_const _)
    (Eventually.of_forall fun y r _ ↦ by
      have e : (fun r : ℝ ↦ x + r • v - ctr n - s • (y - ctr n)) =
          fun r ↦ (x - ctr n - s • (y - ctr n)) + r • v := by
        funext r; abel
      have h1 : HasDerivAt (fun r : ℝ ↦ x + r • v - ctr n - s • (y - ctr n)) v r := by
        rw [e]
        simpa using ((hasDerivAt_id r).smul_const v).const_add (x - ctr n - s • (y - ctr n))
      exact ((hdk _).hasFDerivAt.comp_hasDerivAt r h1).const_mul (f y))
  simpa [avgK] using key.2

/-- **Partial derivatives of `avgK`** for a smooth kernel. -/
theorem partialDeriv_avgK {κ : (Fin n → ℝ) → ℝ} (hκ : ContDiff ℝ ∞ κ) (s : ℝ)
    {f : (Fin n → ℝ) → ℝ} (hf : IntegrableOn f (Icc 0 1)) :
    ∀ k (m : Fin k → Fin n), ScottishBook14.partialDeriv m (avgK κ s f) =
      avgK (ScottishBook14.partialDeriv m κ) s f := by
  intro k
  induction k with
  | zero => intro m; rfl
  | succ k ih =>
    intro m
    funext x
    have hκ' := ScottishBook14.contDiff_partialDeriv hκ (Fin.tail m)
    have e : ScottishBook14.partialDeriv m (avgK κ s f) x = lineDeriv ℝ
        (ScottishBook14.partialDeriv (Fin.tail m) (avgK κ s f)) x (Pi.single (m 0) 1) := rfl
    rw [e, ih, lineDeriv]
    rw [(hasDerivAt_avgK_line (hκ'.of_le (by simp)) s hf x _).deriv]
    unfold avgK
    congr 1 with y
    congr 1
    exact ((hκ'.differentiable (by simp)) _).lineDeriv_eq_fderiv.symm

end Funktor.ScottishBook14
