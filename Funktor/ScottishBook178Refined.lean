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
import Funktor.ScottishBook178
import Funktor.ScottishBook178GID

/-!
# Scottish Book Problem 178: the degenerate case of Koirala's refined version

The statement `ScottishBook178.scottish_book_178.variants.refined` allows `aⱼ = 0`, while [Ko26,
Theorem 3.4 via (2.2)] states `aⱼ > 0`. Here we check that the point mass `δ₀` and the Laplace law
with parameter `1` satisfy all hypotheses of the refined version, and that `δ₀` is not of the form
`1 / (1 + a ξ²)` with `a > 0`. Geometric infinite divisibility: `δ₀` with `ν = δ₀`, and the Laplace
law with parameter `1` with `ν` the Laplace law with parameter `1 / √p`, whose characteristic
function is `1 / (1 + p ξ²)`.

We also record that every centred Laplace law is geometrically infinitely divisible, that the
conclusion of the refined version forces each law to be `δ₀` or a centred Laplace law
(`refined_eq_dirac_or_laplace`), and that the hypothesis `hreal` cannot be dropped: the laws of
the counterexample to the main statement are geometrically infinitely divisible
(`refined_false_without_hreal`, cf. [Ko26, Remark 3.5]). These three facts were proved by an
independent reviewer session.
-/

open ScottishBook178 MeasureTheory Complex

namespace Funktor.ScottishBook178Refined

open Funktor.ScottishBook178

lemma ofReal_one_add_mul_sq_ne_zero {a : ℝ} (ha : 0 ≤ a) (ξ : ℝ) :
    (1 + (a : ℂ) * (ξ : ℂ) ^ 2) ≠ 0 := by
  have h : (1 + (a : ℂ) * (ξ : ℂ) ^ 2) = ((1 + a * ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
  rw [h]
  exact_mod_cast (by positivity : (0 : ℝ) < 1 + a * ξ ^ 2).ne'

lemma charFun_laplace {l : ℝ} (hl : 0 < l) (ξ : ℝ) :
    charFun (laplace l) ξ = 1 / (1 + ((1 / l ^ 2 : ℝ) : ℂ) * (ξ : ℂ) ^ 2) := by
  rw [laplace_eq hl, charFun_μ hl hl]
  have hl0 : (l : ℂ) ≠ 0 := by exact_mod_cast hl.ne'
  have h2 : ((l : ℂ) - ξ * I) * (l + ξ * I) = (l : ℂ) ^ 2 + (ξ : ℂ) ^ 2 := by
    ring_nf
    rw [I_sq]
    ring
  have h3 : (l : ℂ) ^ 2 + (ξ : ℂ) ^ 2 ≠ 0 := by
    have : (l : ℂ) ^ 2 + (ξ : ℂ) ^ 2 = ((l ^ 2 + ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [this]
    exact_mod_cast (by positivity : (0 : ℝ) < l ^ 2 + ξ ^ 2).ne'
  rw [h2]
  push_cast
  field_simp

lemma isProbabilityMeasure_laplace {l : ℝ} (hl : 0 < l) : IsProbabilityMeasure (laplace l) := by
  rw [laplace_eq hl]
  exact isProbabilityMeasure_μ hl hl

lemma geomInfDivisible_dirac : GeomInfDivisible (Measure.dirac (0 : ℝ)) := by
  intro p hp _
  refine ⟨Measure.dirac 0, inferInstance, fun ξ ↦ ?_⟩
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  simp only [charFun_dirac, inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero, mul_one]
  rw [sub_sub_cancel, div_self hp0]

lemma geomInfDivisible_laplace_one : GeomInfDivisible (laplace 1) := by
  intro p hp hp1
  set l : ℝ := (Real.sqrt p)⁻¹ with hl_def
  have hl : 0 < l := inv_pos.2 (Real.sqrt_pos.2 hp)
  have hlp : 1 / l ^ 2 = p := by
    rw [hl_def, inv_pow, one_div, inv_inv, Real.sq_sqrt hp.le]
  refine ⟨laplace l, isProbabilityMeasure_laplace hl, fun ξ ↦ ?_⟩
  rw [charFun_laplace one_pos, charFun_laplace hl, hlp]
  have h1 := ofReal_one_add_mul_sq_ne_zero (by norm_num : (0 : ℝ) ≤ 1 / 1 ^ 2) ξ
  have h2 := ofReal_one_add_mul_sq_ne_zero hp.le ξ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  have h3 : (1 : ℂ) + (ξ : ℂ) ^ 2 ≠ 0 := by simpa using h1
  have h4 : (1 + (p : ℂ) * (ξ : ℂ) ^ 2) - (1 - p) = p * (1 + (ξ : ℂ) ^ 2) := by ring
  have h5 : (1 + (p : ℂ) * (ξ : ℂ) ^ 2) - (1 - p) ≠ 0 := by
    rw [h4]
    exact mul_ne_zero hp0 h3
  rw [show ((1 / 1 ^ 2 : ℝ) : ℂ) = 1 by norm_num, one_mul]
  have hden : 1 - (1 - (p : ℂ)) * (1 / (1 + p * (ξ : ℂ) ^ 2)) =
      p * (1 + (ξ : ℂ) ^ 2) / (1 + p * (ξ : ℂ) ^ 2) := by
    field_simp
    ring
  rw [hden]
  field_simp
  rw [div_self (by rw [mul_comm]; exact h2)]

/-- `δ₀` and the Laplace law with parameter `1` satisfy the hypotheses of
`ScottishBook178.scottish_book_178.variants.refined`, and `δ₀` is not of the form `1 / (1 + a ξ²)`
with `a > 0`: the strict inequality in [Ko26, Theorem 3.4] has to be relaxed. -/
theorem refined_degenerate_pair :
    IsProbabilityMeasure (laplace 1) ∧ GeomInfDivisible (Measure.dirac (0 : ℝ)) ∧
      GeomInfDivisible (laplace 1) ∧ (∀ ξ : ℝ, (charFun (Measure.dirac (0 : ℝ)) ξ).im = 0) ∧
      (∀ ξ : ℝ, Φ (charFun (Measure.dirac (0 : ℝ)) ξ) (charFun (laplace 1) ξ) =
        1 / (1 + (ξ : ℂ) ^ 2)) ∧
      ¬ ∃ a : ℝ, 0 < a ∧ ∀ ξ : ℝ,
        charFun (Measure.dirac (0 : ℝ)) ξ = 1 / (1 + (a : ℂ) * (ξ : ℂ) ^ 2) := by
  refine ⟨isProbabilityMeasure_laplace one_pos, geomInfDivisible_dirac,
    geomInfDivisible_laplace_one, fun ξ ↦ by simp, fun ξ ↦ ?_, ?_⟩
  · rw [charFun_laplace one_pos]
    have h1 := ofReal_one_add_mul_sq_ne_zero (by norm_num : (0 : ℝ) ≤ 1 / 1 ^ 2) ξ
    simp only [charFun_dirac, inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero, Φ]
    norm_num
  · rintro ⟨a, ha, h⟩
    have h1 := h 1
    simp only [charFun_dirac, inner_zero_left, ofReal_zero, zero_mul, Complex.exp_zero,
      ofReal_one, one_pow, mul_one] at h1
    have hne : (1 : ℂ) + a ≠ 0 := by
      have : (1 : ℂ) + a = ((1 + a : ℝ) : ℂ) := by push_cast; ring
      rw [this]
      exact_mod_cast (by linarith : (0 : ℝ) < 1 + a).ne'
    rw [eq_div_iff hne, one_mul] at h1
    have : (a : ℂ) = 0 := by linear_combination h1
    exact ha.ne' (by exact_mod_cast this)

/-- Every centred Laplace law is geometrically infinitely divisible (the statement file's
`GeomInfDivisible` holds for every parameter, not only `1`). -/
lemma geomInfDivisible_laplace {l : ℝ} (hl : 0 < l) : GeomInfDivisible (laplace l) := by
  intro p hp hp1
  set m : ℝ := l / Real.sqrt p with hm
  have hm0 : 0 < m := div_pos hl (Real.sqrt_pos.2 hp)
  have hmp : 1 / m ^ 2 = p * (1 / l ^ 2) := by
    rw [hm, div_pow, Real.sq_sqrt hp.le]; field_simp
  refine ⟨laplace m, isProbabilityMeasure_laplace hm0, fun ξ ↦ ?_⟩
  rw [charFun_laplace hl, charFun_laplace hm0, hmp]
  set c : ℝ := 1 / l ^ 2 with hc
  have hc0 : 0 ≤ c := by positivity
  have h1 := ofReal_one_add_mul_sq_ne_zero hc0 ξ
  have h2 := ofReal_one_add_mul_sq_ne_zero (mul_nonneg hp.le hc0) ξ
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  push_cast at h2 ⊢
  have hden : 1 - (1 - (p : ℂ)) * (1 / (1 + p * c * (ξ : ℂ) ^ 2)) =
      p * (1 + c * (ξ : ℂ) ^ 2) / (1 + p * c * (ξ : ℂ) ^ 2) := by
    field_simp; ring
  rw [hden]
  field_simp
  refine (div_self ?_).symm
  convert h2 using 1
  ring

/-- The conclusion of the refined version pins down the laws: each `σⱼ` is `δ₀` or a centred
Laplace law. -/
lemma eq_dirac_or_laplace {σ : Measure ℝ} [IsProbabilityMeasure σ] {a : ℝ} (ha : 0 ≤ a)
    (h : ∀ ξ : ℝ, charFun σ ξ = 1 / (1 + a * (ξ : ℂ) ^ 2)) :
    σ = Measure.dirac 0 ∨ ∃ l : ℝ, 0 < l ∧ σ = laplace l := by
  rcases ha.eq_or_lt with rfl | ha
  · left
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [h ξ, charFun_dirac]; simp
  · right
    refine ⟨1 / Real.sqrt a, by positivity, ?_⟩
    have hl : 0 < 1 / Real.sqrt a := by positivity
    have := isProbabilityMeasure_laplace hl
    refine Measure.ext_of_charFun (funext fun ξ ↦ ?_)
    rw [h ξ, charFun_laplace hl]
    congr 3
    rw [div_pow, Real.sq_sqrt ha.le]; push_cast; field_simp

/-- Corollary of the refined version: each law is `δ₀` or a centred Laplace law. -/
theorem refined_eq_dirac_or_laplace (σ₁ σ₂ : Measure ℝ) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂]
    (h₁ : GeomInfDivisible σ₁) (h₂ : GeomInfDivisible σ₂)
    (hreal : ∀ ξ : ℝ, (charFun σ₁ ξ).im = 0)
    (hΦ : ∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) :
    (σ₁ = Measure.dirac 0 ∨ ∃ l : ℝ, 0 < l ∧ σ₁ = laplace l) ∧
    (σ₂ = Measure.dirac 0 ∨ ∃ l : ℝ, 0 < l ∧ σ₂ = laplace l) := by
  obtain ⟨a₁, a₂, ha₁, ha₂, -, h⟩ :=
    Funktor.ScottishBook178GID.scottish_book_178_refined σ₁ σ₂ h₁ h₂ hreal hΦ
  exact ⟨eq_dirac_or_laplace ha₁ fun ξ ↦ (h ξ).1, eq_dirac_or_laplace ha₂ fun ξ ↦ (h ξ).2⟩

/-- For `p > 0` there is `a > 0` with `a (a + 1) p = 2`. -/
lemma exists_mul_add_one_mul_eq_two {p : ℝ} (hp : 0 < p) :
    ∃ a : ℝ, 0 < a ∧ a * (a + 1) * p = 2 := by
  set s := Real.sqrt (1 + 8 / p)
  have hs : s ^ 2 = 1 + 8 / p := Real.sq_sqrt (by positivity)
  have hs1 : 1 < s := by
    rw [show (1 : ℝ) = Real.sqrt 1 by simp]
    exact Real.sqrt_lt_sqrt (by norm_num) (by linarith [div_pos (by norm_num : (0 : ℝ) < 8) hp])
  refine ⟨(s - 1) / 2, by linarith, ?_⟩
  have : (s - 1) / 2 * ((s - 1) / 2 + 1) = (s ^ 2 - 1) / 4 := by ring
  rw [this, hs]; field_simp; ring

/-- The law `μ 1 2` of the counterexample to the main statement ([Ko26, Proposition 2.1]) is
geometrically infinitely divisible, with `ν = μ a (a + 1)`, `a (a + 1) = 2 / p`. -/
lemma geomInfDivisible_μ12 : GeomInfDivisible (μ 1 2) := by
  intro p hp _
  obtain ⟨a, ha, hab⟩ := exists_mul_add_one_mul_eq_two hp
  have hb : 0 < a + 1 := by linarith
  refine ⟨μ a (a + 1), isProbabilityMeasure_μ ha hb, fun ξ ↦ ?_⟩
  rw [charFun_μ one_pos two_pos, charFun_μ ha hb]
  push_cast
  have hab' : (a : ℂ) * (a + 1) * p = 2 := by exact_mod_cast hab
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set D := ((a : ℂ) - ξ * I) * ((a : ℂ) + 1 + ξ * I) with hDdef
  set E := ((1 : ℂ) - ξ * I) * (2 + ξ * I) with hEdef
  have hD0 : D ≠ 0 := by
    have e1 : (a : ℂ) - ξ * I ≠ 0 := fun h ↦ by simpa [ha.ne'] using congrArg Complex.re h
    have e2 : (a : ℂ) + 1 + ξ * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    exact mul_ne_zero e1 e2
  have hE0 : E ≠ 0 := by
    have e3 : (1 : ℂ) - ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have e4 : (2 : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    exact mul_ne_zero e3 e4
  have hDE : D - (1 - p) * (a * (a + 1)) = E := by
    simp only [hDdef, hEdef]; linear_combination hab'
  have hg : 1 - (1 - (p : ℂ)) * (a * (a + 1) / D) = E / D := by
    rw [← hDE]; field_simp
  rw [hg, show (p : ℂ) * (a * (a + 1) / D) / (E / D) = p * (a * (a + 1)) / E by field_simp,
    show (p : ℂ) * (a * (a + 1)) = 2 by linear_combination hab']
  ring

/-- The law `μ 2 1` is geometrically infinitely divisible, with `ν = μ (b + 1) b`. -/
lemma geomInfDivisible_μ21 : GeomInfDivisible (μ 2 1) := by
  intro p hp _
  obtain ⟨b, hb, hab⟩ := exists_mul_add_one_mul_eq_two hp
  have ha : 0 < b + 1 := by linarith
  refine ⟨μ (b + 1) b, isProbabilityMeasure_μ ha hb, fun ξ ↦ ?_⟩
  rw [charFun_μ two_pos one_pos, charFun_μ ha hb]
  push_cast
  have hab' : (b : ℂ) * (b + 1) * p = 2 := by exact_mod_cast hab
  have hp0 : (p : ℂ) ≠ 0 := by exact_mod_cast hp.ne'
  set D := ((b : ℂ) + 1 - ξ * I) * ((b : ℂ) + ξ * I) with hDdef
  set E := ((2 : ℂ) - ξ * I) * (1 + ξ * I) with hEdef
  have hD0 : D ≠ 0 := by
    have e1 : (b : ℂ) + 1 - ξ * I ≠ 0 := fun h ↦ by
      have := congrArg Complex.re h; simp at this; linarith
    have e2 : (b : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa [hb.ne'] using congrArg Complex.re h
    exact mul_ne_zero e1 e2
  have hE0 : E ≠ 0 := by
    have e3 : (2 : ℂ) - ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have e4 : (1 : ℂ) + ξ * I ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    exact mul_ne_zero e3 e4
  have hDE : D - (1 - p) * ((b + 1) * b) = E := by
    simp only [hDdef, hEdef]; linear_combination hab'
  have hg : 1 - (1 - (p : ℂ)) * ((b + 1) * b / D) = E / D := by
    rw [← hDE]; field_simp
  rw [hg, show (p : ℂ) * ((b + 1) * b / D) / (E / D) = p * ((b + 1) * b) / E by field_simp,
    show (p : ℂ) * ((b + 1) * b) = 2 by linear_combination hab']
  ring

/-- The refined version is false without `hreal`: the laws `μ 1 2` and `μ 2 1` of the
counterexample are geometrically infinitely divisible (cf. [Ko26, Remark 3.5]). -/
theorem refined_false_without_hreal : ¬ ∀ (σ₁ σ₂ : Measure ℝ) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂], GeomInfDivisible σ₁ → GeomInfDivisible σ₂ →
    (∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) →
    ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₁ + a₂ = 1 ∧ ∀ ξ : ℝ,
      charFun σ₁ ξ = 1 / (1 + a₁ * (ξ : ℂ) ^ 2) ∧ charFun σ₂ ξ = 1 / (1 + a₂ * (ξ : ℂ) ^ 2) := by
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
    unfold Φ
    push_cast
    have hsum : 1 / (1 * 2 / ((1 - ξ * I) * (2 + ξ * I))) +
        1 / (2 * 1 / ((2 - ξ * I) * (1 + ξ * I))) - 1 = 1 + (ξ : ℂ) ^ 2 := by
      field_simp
      ring_nf
      rw [Complex.I_sq]
      ring
    rw [hsum]
  obtain ⟨a₁, a₂, ha₁, ha₂, hs, hc⟩ :=
    h (μ 1 2) (μ 2 1) geomInfDivisible_μ12 geomInfDivisible_μ21 heq
  have h1 := (hc 1).1
  rw [charFun_μ one_pos two_pos] at h1
  have hd : (1 : ℂ) + a₁ * ((1 : ℝ) : ℂ) ^ 2 = ((1 + a₁ : ℝ) : ℂ) := by push_cast; ring
  rw [hd] at h1
  have hi := congrArg Complex.im h1
  rw [← ofReal_one, ← ofReal_div, ofReal_im] at hi
  push_cast at hi
  have hden : ((1 : ℂ) - 1 * I) * (2 + 1 * I) = 3 - I := by ring_nf; rw [I_sq]; ring
  rw [hden] at hi
  simp [Complex.div_im, Complex.normSq_apply] at hi
  norm_num at hi

end Funktor.ScottishBook178Refined
