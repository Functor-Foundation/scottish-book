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
import FormalConjectures.ScottishBook.«178»

/-!
# Scottish Book Problem 178: a counterexample to the Cramér-type statement

Proof of `ScottishBook178.scottish_book_178`, following the counterexample of Koirala [Ko26,
Proposition 2.1] cited in the statement file (checked here by machine). For `a, b > 0` let `μ a b`
have density `k e^{-a x}` for `x > 0` and `k e^{b x}` for `x ≤ 0`, with `k = a b / (a + b)` (the
law of `X - Y` for independent exponentials of rates `a` and `b`). Splitting the integral at `0`
gives the characteristic function `a b / ((a - i ξ) (b + i ξ))`. For `σ₁ = μ 1 2` and `σ₂ = μ 2 1`,
`1 / φ₁ + 1 / φ₂ = 2 + ξ²`, so the hypothesis holds. The centred Laplace law is `μ l l`, whose
characteristic function `l² / (l² + ξ²)` is real, while `φ₁(1) = (3 + i) / 5` is not.
-/

open ScottishBook178

namespace Funktor.ScottishBook178

open MeasureTheory Complex Set

/-- The two-sided exponential density with rates `a` (right) and `b` (left). -/
noncomputable def g (a b x : ℝ) : ℝ :=
  if 0 < x then a * b / (a + b) * Real.exp (-a * x) else a * b / (a + b) * Real.exp (b * x)

/-- The law with density `g a b`. -/
noncomputable def μ (a b : ℝ) : Measure ℝ := volume.withDensity fun x ↦ ENNReal.ofReal (g a b x)

section

variable {a b : ℝ} (ha : 0 < a) (hb : 0 < b)
include ha hb

lemma g_nonneg (x : ℝ) : 0 ≤ g a b x := by
  unfold g
  split_ifs <;> positivity

omit ha hb in
lemma measurable_g : Measurable (g a b) :=
  Measurable.ite (measurableSet_lt measurable_const measurable_id) (by fun_prop) (by fun_prop)

omit ha hb in
lemma g_of_pos {x : ℝ} (hx : x ∈ Ioi 0) : g a b x = a * b / (a + b) * Real.exp (-a * x) := by
  simp [g, mem_Ioi.mp hx]

omit ha hb in
lemma g_of_nonpos {x : ℝ} (hx : x ∈ Iic 0) : g a b x = a * b / (a + b) * Real.exp (b * x) := by
  simp [g, not_lt.mpr (mem_Iic.mp hx)]

omit ha hb in
lemma g_mul_exp_pos (ξ : ℝ) {x : ℝ} (hx : x ∈ Ioi 0) :
    (g a b x : ℂ) * cexp (ξ * x * I) = a * b / (a + b) * cexp ((-a + ξ * I) * x) := by
  rw [g_of_pos hx]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  ring_nf

omit ha hb in
lemma g_mul_exp_nonpos (ξ : ℝ) {x : ℝ} (hx : x ∈ Iic 0) :
    (g a b x : ℂ) * cexp (ξ * x * I) = a * b / (a + b) * cexp ((b + ξ * I) * x) := by
  rw [g_of_nonpos hx]
  push_cast
  rw [mul_assoc, ← Complex.exp_add]
  ring_nf

omit hb in
lemma integrableOn_pos (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (g a b x : ℂ) * cexp (ξ * x * I)) (Ioi 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_exp_mul_complex_Ioi (a := -a + ξ * I) (by simpa using ha) 0).const_mul
      ((a : ℂ) * b / (a + b)))
    (fun _ hx ↦ (g_mul_exp_pos ξ hx).symm) measurableSet_Ioi

omit ha in
lemma integrableOn_nonpos (ξ : ℝ) :
    IntegrableOn (fun x : ℝ ↦ (g a b x : ℂ) * cexp (ξ * x * I)) (Iic 0) :=
  IntegrableOn.congr_fun
    ((integrableOn_exp_mul_complex_Iic (a := b + ξ * I) (by simpa using hb) 0).const_mul
      ((a : ℂ) * b / (a + b)))
    (fun _ hx ↦ (g_mul_exp_nonpos ξ hx).symm) measurableSet_Iic

lemma integrable_g_mul_exp (ξ : ℝ) : Integrable fun x : ℝ ↦ (g a b x : ℂ) * cexp (ξ * x * I) := by
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ))]
  exact (integrableOn_nonpos hb ξ).union (integrableOn_pos ha ξ)

lemma integral_g_mul_exp (ξ : ℝ) :
    ∫ x, (g a b x : ℂ) * cexp (ξ * x * I) = a * b / ((a - ξ * I) * (b + ξ * I)) := by
  rw [← setIntegral_univ, ← Iic_union_Ioi (a := (0 : ℝ)),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi (integrableOn_nonpos hb ξ)
      (integrableOn_pos ha ξ),
    setIntegral_congr_fun measurableSet_Iic fun _ hx ↦ g_mul_exp_nonpos ξ hx,
    setIntegral_congr_fun measurableSet_Ioi fun _ hx ↦ g_mul_exp_pos ξ hx,
    integral_const_mul, integral_const_mul,
    integral_exp_mul_complex_Iic (by simpa using hb),
    integral_exp_mul_complex_Ioi (by simpa using ha)]
  have h1 : (a : ℂ) - ξ * I ≠ 0 := fun h ↦ by simpa [ha.ne'] using congrArg Complex.re h
  have h2 : (b : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa [hb.ne'] using congrArg Complex.re h
  have h3 : (a : ℂ) + b ≠ 0 := by exact_mod_cast (add_pos ha hb).ne'
  have h4 : (-a : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa [ha.ne'] using congrArg Complex.re h
  simp only [ofReal_zero, mul_zero, Complex.exp_zero]
  field_simp
  ring

lemma charFun_μ (ξ : ℝ) : charFun (μ a b) ξ = a * b / ((a - ξ * I) * (b + ξ * I)) := by
  rw [charFun_apply_real, μ, integral_withDensity_eq_integral_toReal_smul
    (measurable_g.ennreal_ofReal) (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (g_nonneg ha hb _), Complex.real_smul]
  exact integral_g_mul_exp ha hb ξ

lemma isProbabilityMeasure_μ : IsProbabilityMeasure (μ a b) := by
  have hint : Integrable (g a b) := by
    refine ((integrable_g_mul_exp ha hb 0).re).congr (ae_of_all _ fun x ↦ ?_)
    simp
  have hone : ∫ x, g a b x = 1 := by
    have := integral_g_mul_exp ha hb 0
    simp only [ofReal_zero, zero_mul, Complex.exp_zero, mul_one, sub_zero, add_zero] at this
    rw [integral_complex_ofReal, div_self (by exact_mod_cast (mul_pos ha hb).ne')] at this
    exact_mod_cast this
  constructor
  rw [μ, withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hint (ae_of_all _ (g_nonneg ha hb)), hone,
    ENNReal.ofReal_one]

end

lemma laplace_eq {l : ℝ} (hl : 0 < l) : laplace l = μ l l := by
  unfold laplace μ
  congr 1
  funext x
  congr 1
  unfold g
  split_ifs with hx
  · rw [abs_of_pos hx]
    field_simp
    ring_nf
  · rw [abs_of_nonpos (not_lt.mp hx)]
    field_simp
    ring_nf

/-- The Cramér-type statement of Problem 178 fails: `μ 1 2` and `μ 2 1` satisfy the hypothesis
and are not centred Laplace laws. -/
theorem scottish_book_178 : type_of% ScottishBook178.scottish_book_178 := by
  intro h
  have : IsProbabilityMeasure (μ 1 2) := isProbabilityMeasure_μ one_pos two_pos
  have : IsProbabilityMeasure (μ 2 1) := isProbabilityMeasure_μ two_pos one_pos
  have heq : ∀ ξ : ℝ, Φ (charFun (μ 1 2) ξ) (charFun (μ 2 1) ξ) = 1 / (1 + (ξ : ℂ) ^ 2) := by
    intro ξ
    rw [charFun_μ one_pos two_pos, charFun_μ two_pos one_pos]
    have h1 : (1 : ℂ) - ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have h2 : (2 : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have h3 : (2 : ℂ) - ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have h4 : (1 : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have h5 : (1 : ℂ) + ξ ^ 2 ≠ 0 := by
      have : (0 : ℝ) < 1 + ξ ^ 2 := by positivity
      exact_mod_cast this.ne'
    unfold Φ
    push_cast
    have hsum : 1 / (1 * 2 / ((1 - ξ * I) * (2 + ξ * I))) +
        1 / (2 * 1 / ((2 - ξ * I) * (1 + ξ * I))) - 1 = 1 + (ξ : ℂ) ^ 2 := by
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsum]
  obtain ⟨l₁, l₂, hl₁, -, h1, -⟩ := h (μ 1 2) (μ 2 1) heq
  rw [laplace_eq hl₁] at h1
  have hc := congrArg (fun m ↦ charFun m 1) h1
  rw [charFun_μ one_pos two_pos, charFun_μ hl₁ hl₁] at hc
  have hden : ((l₁ : ℂ) - (1 : ℝ) * I) * (l₁ + (1 : ℝ) * I) = ((l₁ ^ 2 + 1 : ℝ) : ℂ) := by
    push_cast
    ring_nf
    rw [Complex.I_sq]
    ring
  have hpos : (0 : ℝ) < l₁ ^ 2 + 1 := by positivity
  have hd1 : ((1 : ℝ) : ℂ) - (1 : ℝ) * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  have hd2 : ((2 : ℝ) : ℂ) + (1 : ℝ) * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
  rw [hden, div_eq_div_iff (mul_ne_zero hd1 hd2) (by exact_mod_cast hpos.ne')] at hc
  have him := congrArg Complex.im hc
  have hre := congrArg Complex.re hc
  simp at him hre
  have h0 : ((l₁ : ℂ) ^ 2).im = 0 := by rw [← Complex.ofReal_pow]; exact Complex.ofReal_im _
  rw [h0] at him
  nlinarith [hl₁]

end Funktor.ScottishBook178
