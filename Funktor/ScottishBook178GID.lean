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
import FormalConjecturesForMathlib.MeasureTheory.Measure.CharacteristicFunction.PosDef
import FormalConjecturesForMathlib.Analysis.Real.QuadraticFunctionalEquation

/-!
# Scottish Book Problem 178: Koirala's refined version

Proof of `ScottishBook178.scottish_book_178.variants.refined` (with `aⱼ ≥ 0`), by an elementary
argument that avoids the Lévy–Khintchine representation used in [Ko26]. Write
`ψⱼ = 1 / φⱼ - 1`, where `φⱼ` is the characteristic function of `σⱼ`.

1. The hypothesis on `Φ` says `ψ₁ + ψ₂ = ξ²`.
2. Geometric infinite divisibility says that `1 / (1 + p ψⱼ)` is a characteristic function for
   every `p ∈ (0, 1)` (where `φⱼ ≠ 0`); since characteristic functions have norm at most `1`,
   `Re ψⱼ ≥ 0`.
3. `φ₁` is real, so `ψ₁` and `ψ₂ = ξ² - ψ₁` are real, hence `0 ≤ ψⱼ ≤ ξ²` and
   `‖φⱼ‖ ≥ 1 / (1 + ξ²)` where both are nonzero. The set where both are nonzero is therefore open
   and closed, so `φ₁` and `φ₂` vanish nowhere.
4. Positive definiteness of `1 / (1 + p ψⱼ)` at the points `0, ξ, ξ + η, η` with weights
   `1, -1, 1, -1`, divided by `p` and letting `p → 0`, gives the quadrilateral inequality
   `ψⱼ(ξ + η) + ψⱼ(ξ - η) ≤ 2 ψⱼ(ξ) + 2 ψⱼ(η)`.
5. The sum `ξ²` satisfies it with equality, so both `ψⱼ` satisfy the parallelogram law; being
   continuous, `ψⱼ(ξ) = aⱼ ξ²` with `aⱼ = ψⱼ(1) ≥ 0` and `a₁ + a₂ = 1`.

[Ko26] R. Koirala, *On a Problem of M. Kac on Laplace Distributions*, arXiv:2604.04882 (2026),
cited in the statement file.
-/

open ScottishBook178 MeasureTheory Complex ComplexConjugate

namespace Funktor.ScottishBook178GID
/-- `ψ = 1 / φ - 1`, so that `φ = 1 / (1 + ψ)` where `φ ≠ 0`. -/
noncomputable def ψ (σ : Measure ℝ) (ξ : ℝ) : ℂ := 1 / charFun σ ξ - 1

lemma mul_one_add_ψ {σ : Measure ℝ} {ξ : ℝ} (h : charFun σ ξ ≠ 0) :
    charFun σ ξ * (1 + ψ σ ξ) = 1 := by
  rw [ψ]; field_simp; ring

lemma ψ_neg (σ : Measure ℝ) (ξ : ℝ) : ψ σ (-ξ) = conj (ψ σ ξ) := by
  simp [ψ, charFun_neg, map_sub]

lemma re_ψ_neg (σ : Measure ℝ) (ξ : ℝ) : (ψ σ (-ξ)).re = (ψ σ ξ).re := by
  rw [ψ_neg, conj_re]

/-- Geometric infinite divisibility makes `1 / (1 + p ψ)` a characteristic function. -/
lemma exists_charFun_mul {σ : Measure ℝ} (hσ : GeomInfDivisible σ) {p : ℝ} (hp0 : 0 < p)
    (hp1 : p < 1) : ∃ ν : Measure ℝ, IsProbabilityMeasure ν ∧
      ∀ ξ, charFun σ ξ ≠ 0 → charFun ν ξ * (1 + p * ψ σ ξ) = 1 := by
  obtain ⟨ν, hν, h⟩ := hσ p hp0 hp1
  refine ⟨ν, hν, fun ξ hξ ↦ ?_⟩
  have hD : 1 - (1 - (p : ℂ)) * charFun ν ξ ≠ 0 := by
    intro hD; apply hξ; rw [h ξ, hD, div_zero]
  have hn : charFun ν ξ ≠ 0 := by
    intro hn; apply hξ; rw [h ξ, hn]; simp
  have hp : (p : ℂ) ≠ 0 := by exact_mod_cast hp0.ne'
  rw [ψ, h ξ]
  field_simp
  ring

lemma re_ψ_nonneg {σ : Measure ℝ} (hσ : GeomInfDivisible σ) {ξ : ℝ} (hξ : charFun σ ξ ≠ 0) :
    0 ≤ (ψ σ ξ).re := by
  set r := (ψ σ ξ).re
  set i := (ψ σ ξ).im
  have key : ∀ p : ℝ, 0 < p → p < 1 → 0 ≤ 2 * r + p * (r ^ 2 + i ^ 2) := by
    intro p hp0 hp1
    obtain ⟨ν, hν, h⟩ := exists_charFun_mul hσ hp0 hp1
    have h1 : 1 ≤ ‖1 + (p : ℂ) * ψ σ ξ‖ := by
      have := congrArg norm (h ξ hξ)
      rw [norm_mul, norm_one] at this
      nlinarith [norm_charFun_le_one (μ := ν) ξ, norm_nonneg (1 + (p : ℂ) * ψ σ ξ)]
    have h2 : 1 ≤ ‖1 + (p : ℂ) * ψ σ ξ‖ ^ 2 := by nlinarith
    rw [Complex.sq_norm, normSq_apply] at h2
    simp only [add_re, one_re, mul_re, ofReal_re, ofReal_im, zero_mul, sub_zero, add_im, one_im,
      mul_im, zero_add] at h2
    have : 0 ≤ p * (2 * r + p * (r ^ 2 + i ^ 2)) := by nlinarith
    exact (mul_nonneg_iff_of_pos_left hp0).1 this
  by_contra hr
  rw [not_le] at hr
  set N := r ^ 2 + i ^ 2
  have hN : 0 ≤ N := by positivity
  set p := min (1 / 2) (-r / (N + 1))
  have hp0 : 0 < p := lt_min (by norm_num) (div_pos (by linarith) (by linarith))
  have hp1 : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hpN : p * N < -r := by
    have : p ≤ -r / (N + 1) := min_le_right _ _
    calc p * N ≤ -r / (N + 1) * N := by gcongr
      _ < -r := by
        rw [div_mul_eq_mul_div, div_lt_iff₀ (by linarith)]
        nlinarith
  linarith [key p hp0 hp1]

lemma ψ_add_ψ {σ₁ σ₂ : Measure ℝ}
    (hΦ : ∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) (ξ : ℝ) :
    ψ σ₁ ξ + ψ σ₂ ξ = (ξ : ℂ) ^ 2 := by
  have h := hΦ ξ
  rw [Φ, one_div, one_div (1 + _), inv_inj] at h
  rw [ψ, ψ]
  linear_combination h

lemma im_ψ_eq_zero {σ : Measure ℝ} {ξ : ℝ} (h : (charFun σ ξ).im = 0) : (ψ σ ξ).im = 0 := by
  simp [ψ, inv_im, h]

/-- Under the hypotheses of the refined version, both characteristic functions vanish nowhere
and `ψ₁`, `ψ₂` are real, nonnegative, with `ψ₁ + ψ₂ = ξ²`. -/
lemma charFun_ne_zero {σ₁ σ₂ : Measure ℝ} [IsProbabilityMeasure σ₁] [IsProbabilityMeasure σ₂]
    (h₁ : GeomInfDivisible σ₁) (h₂ : GeomInfDivisible σ₂)
    (hreal : ∀ ξ : ℝ, (charFun σ₁ ξ).im = 0)
    (hΦ : ∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) (ξ : ℝ) :
    charFun σ₁ ξ ≠ 0 ∧ charFun σ₂ ξ ≠ 0 := by
  set s := {ξ : ℝ | charFun σ₁ ξ ≠ 0 ∧ charFun σ₂ ξ ≠ 0}
  set t := {ξ : ℝ | 1 / (1 + ξ ^ 2) ≤ ‖charFun σ₁ ξ‖ ∧ 1 / (1 + ξ ^ 2) ≤ ‖charFun σ₂ ξ‖}
  have hbound : ∀ {σ : Measure ℝ} {ξ : ℝ}, charFun σ ξ ≠ 0 → (ψ σ ξ).im = 0 →
      0 ≤ (ψ σ ξ).re → (ψ σ ξ).re ≤ ξ ^ 2 → 1 / (1 + ξ ^ 2) ≤ ‖charFun σ ξ‖ := by
    intro σ ξ hne him hre hle
    have hm := congrArg norm (mul_one_add_ψ hne)
    have hn : ‖1 + ψ σ ξ‖ = 1 + (ψ σ ξ).re := by
      have : 1 + ψ σ ξ = ((1 + (ψ σ ξ).re : ℝ) : ℂ) := by
        apply Complex.ext <;> simp [him]
      rw [this, norm_real, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    rw [norm_mul, norm_one, hn] at hm
    rw [div_le_iff₀ (by positivity)]
    nlinarith [norm_nonneg (charFun σ ξ)]
  have hst : s = t := by
    ext ξ
    constructor
    · rintro ⟨hn₁, hn₂⟩
      have hsum := ψ_add_ψ hΦ ξ
      have hre := congrArg re hsum
      have him := congrArg im hsum
      simp only [add_re, add_im] at hre him
      have hsq : ((ξ : ℂ) ^ 2).re = ξ ^ 2 := by norm_cast
      have hsqi : ((ξ : ℂ) ^ 2).im = 0 := by norm_cast
      rw [hsq] at hre
      rw [hsqi] at him
      have hi₁ := im_ψ_eq_zero (hreal ξ)
      have hr₁ := re_ψ_nonneg h₁ hn₁
      have hr₂ := re_ψ_nonneg h₂ hn₂
      exact ⟨hbound hn₁ hi₁ hr₁ (by linarith), hbound hn₂ (by linarith) hr₂ (by linarith)⟩
    · rintro ⟨ht₁, ht₂⟩
      have hp : 0 < 1 / (1 + ξ ^ 2) := by positivity
      exact ⟨norm_pos_iff.1 (hp.trans_le ht₁), norm_pos_iff.1 (hp.trans_le ht₂)⟩
  have hclosed : IsClosed s := by
    rw [hst]
    have hc : Continuous fun ξ : ℝ ↦ 1 / (1 + ξ ^ 2) :=
      continuous_const.div (by fun_prop) fun x ↦ by positivity
    exact (isClosed_le hc (continuous_charFun.norm)).inter (isClosed_le hc continuous_charFun.norm)
  have hopen : IsOpen s :=
    (isOpen_ne_fun (by fun_prop) continuous_const).inter
      (isOpen_ne_fun (by fun_prop) continuous_const)
  have h0 : (0 : ℝ) ∈ s := by simp [s]
  have := IsClopen.eq_univ ⟨hclosed, hopen⟩ ⟨0, h0⟩
  have hξ : ξ ∈ s := this ▸ Set.mem_univ ξ
  exact hξ

lemma ψ_zero (σ : Measure ℝ) [IsProbabilityMeasure σ] : ψ σ 0 = 0 := by simp [ψ]

/-- The quadrilateral inequality `ψ(ξ + η) + ψ(ξ - η) ≤ 2ψ(ξ) + 2ψ(η)` for a real `ψ`: the limit
as `p → 0` of the positive definiteness of `1 / (1 + p ψ)` at the points `0, ξ, ξ + η, η` with
weights `1, -1, 1, -1`. -/
lemma re_ψ_add_add_sub_le {σ : Measure ℝ} [IsProbabilityMeasure σ] (hσ : GeomInfDivisible σ)
    (hne : ∀ ξ, charFun σ ξ ≠ 0) (him : ∀ ξ, (ψ σ ξ).im = 0) (ξ η : ℝ) :
    (ψ σ (ξ + η)).re + (ψ σ (ξ - η)).re ≤ 2 * (ψ σ ξ).re + 2 * (ψ σ η).re := by
  obtain ⟨r, hr⟩ : ∃ r : ℝ → ℝ, ∀ x, r x = (ψ σ x).re := ⟨_, fun _ ↦ rfl⟩
  simp only [← hr]
  have hr0 : ∀ x, 0 ≤ r x := fun x ↦ hr x ▸ re_ψ_nonneg hσ (hne x)
  have hψ : ∀ x, ψ σ x = (r x : ℂ) := fun x ↦ Complex.ext (by simp [hr]) (by simp [him])
  have hreven : ∀ x, r (-x) = r x := fun x ↦ by rw [hr, hr, re_ψ_neg]
  have hrz : r 0 = 0 := by rw [hr, ψ_zero, zero_re]
  by_contra hlt
  rw [not_le] at hlt
  set δ := r (ξ + η) + r (ξ - η) - 2 * r ξ - 2 * r η
  have hδ : 0 < δ := by simp only [δ]; linarith
  set N := r (ξ + η) ^ 2 + r (ξ - η) ^ 2
  have hN : 0 ≤ N := by positivity
  set p := min (1 / 2) (δ / (2 * (N + 1)))
  have hp0 : 0 < p := lt_min (by norm_num) (by positivity)
  have hp1 : p < 1 := (min_le_left _ _).trans_lt (by norm_num)
  have hpN : p * N ≤ δ / 2 := by
    have : p ≤ δ / (2 * (N + 1)) := min_le_right _ _
    calc p * N ≤ δ / (2 * (N + 1)) * N := by gcongr
      _ ≤ δ / 2 := by
        rw [div_mul_eq_mul_div, div_le_div_iff₀ (by positivity) (by norm_num)]
        nlinarith
  obtain ⟨ν, hν, hmul⟩ := exists_charFun_mul hσ hp0 hp1
  obtain ⟨g, hg⟩ : ∃ g : ℝ → ℝ, ∀ x, g x = 1 / (1 + p * r x) := ⟨_, fun _ ↦ rfl⟩
  have hgm : ∀ x, g x * (1 + p * r x) = 1 := fun x ↦ by
    rw [hg]; field_simp [(by nlinarith [hr0 x] : (0 : ℝ) < 1 + p * r x).ne']
  have hφ : ∀ x, charFun ν x = (g x : ℂ) := by
    intro x
    have h1 := hmul x (hne x)
    have h2 : (1 : ℂ) + p * ψ σ x = ((1 + p * r x : ℝ) : ℂ) := by rw [hψ]; push_cast; ring
    have h3 : ((1 + p * r x : ℝ) : ℂ) ≠ 0 := by
      exact_mod_cast (by nlinarith [hr0 x] : (0 : ℝ) < 1 + p * r x).ne'
    rw [h2] at h1
    rw [eq_div_of_mul_eq h3 h1, hg]
    push_cast; ring
  have hpd := re_sum_sum_mul_conj_charFun_nonneg (μ := ν) Finset.univ ![(1 : ℂ), -1, 1, -1]
    ![0, ξ, ξ + η, η]
  simp [Fin.sum_univ_four, hφ] at hpd
  have hgeven : ∀ x, g (-x) = g x := fun x ↦ by rw [hg, hg, hreven]
  have hg0 : g 0 = 1 := by rw [hg, hrz]; norm_num
  have e1 : g (-η + -ξ) = g (ξ + η) := by rw [← hgeven, neg_add, neg_neg, neg_neg, add_comm]
  have e2 : g (η - ξ) = g (ξ - η) := by rw [← neg_sub, hgeven]
  rw [hgeven, hgeven, e1, e2, hg0] at hpd
  -- `1 - g x = u g x` with `u = p r x ≥ 0`, so `u - u² ≤ 1 - g x ≤ u`
  have hu : ∀ x, 0 ≤ p * r x := fun x ↦ mul_nonneg hp0.le (hr0 x)
  have hgp : ∀ x, 0 < g x := fun x ↦ by rw [hg]; have := hu x; positivity
  have he : ∀ x, 1 - g x = g x * (p * r x) := fun x ↦ by linear_combination -(hgm x)
  have hup : ∀ x, 1 - g x ≤ p * r x := fun x ↦ by
    have h1 : 0 ≤ g x * (p * r x) ^ 2 := mul_nonneg (hgp x).le (sq_nonneg _)
    have h2 : p * r x - (1 - g x) = g x * (p * r x) ^ 2 := by
      linear_combination (p * r x - 1) * he x
    linarith
  have hlo : ∀ x, p * r x - (p * r x) ^ 2 ≤ 1 - g x := fun x ↦ by
    have h1 : 0 ≤ g x * (p * r x) ^ 3 := mul_nonneg (hgp x).le (pow_nonneg (hu x) 3)
    have h2 : 1 - g x - (p * r x - (p * r x) ^ 2) = g x * (p * r x) ^ 3 := by
      linear_combination (1 - p * r x + (p * r x) ^ 2) * he x
    linarith
  have := hup ξ; have := hup η; have := hlo (ξ + η); have := hlo (ξ - η)
  have key : 0 ≤ 2 * p * (-δ + p * N) := by simp only [δ, N]; nlinarith
  nlinarith [mul_pos hp0 hδ]

lemma continuous_re_ψ {σ : Measure ℝ} [IsFiniteMeasure σ] (hne : ∀ ξ, charFun σ ξ ≠ 0) :
    Continuous fun ξ ↦ (ψ σ ξ).re := by
  simp only [ψ, one_div]
  exact continuous_re.comp ((continuous_charFun.inv₀ hne).sub continuous_const)

lemma charFun_eq_of_re_ψ {σ : Measure ℝ} {ξ a : ℝ} (hne : charFun σ ξ ≠ 0)
    (him : (ψ σ ξ).im = 0) (hre : (ψ σ ξ).re = a * ξ ^ 2) (ha : 0 ≤ a) :
    charFun σ ξ = 1 / (1 + (a : ℂ) * (ξ : ℂ) ^ 2) := by
  have hψ : ψ σ ξ = (a : ℂ) * (ξ : ℂ) ^ 2 := by
    apply Complex.ext
    · rw [hre]; norm_cast
    · rw [him]; norm_cast
  have hden : (1 + (a : ℂ) * (ξ : ℂ) ^ 2) ≠ 0 := by
    have h : (1 + (a : ℂ) * (ξ : ℂ) ^ 2) = ((1 + a * ξ ^ 2 : ℝ) : ℂ) := by push_cast; ring
    rw [h]
    exact_mod_cast (by positivity : (0 : ℝ) < 1 + a * ξ ^ 2).ne'
  rw [eq_div_iff hden, ← hψ]
  exact mul_one_add_ψ hne

/-- Koirala's refined version of Problem 178, with `aⱼ ≥ 0`. Elementary proof: `ψⱼ = 1/φⱼ - 1`
is real, nonnegative and satisfies the quadrilateral inequality (positive definiteness of the
characteristic functions `1 / (1 + p ψⱼ)` given by geometric infinite divisibility); since
`ψ₁ + ψ₂ = ξ²` satisfies the parallelogram law with equality, so does each `ψⱼ`, and a continuous
solution of the parallelogram law is `aⱼ ξ²`. No Lévy–Khintchine representation is used. -/
theorem scottish_book_178_refined (σ₁ σ₂ : Measure ℝ) [IsProbabilityMeasure σ₁]
    [IsProbabilityMeasure σ₂] (h₁ : GeomInfDivisible σ₁) (h₂ : GeomInfDivisible σ₂)
    (hreal : ∀ ξ : ℝ, (charFun σ₁ ξ).im = 0)
    (hΦ : ∀ ξ : ℝ, Φ (charFun σ₁ ξ) (charFun σ₂ ξ) = 1 / (1 + (ξ : ℂ) ^ 2)) :
    ∃ a₁ a₂ : ℝ, 0 ≤ a₁ ∧ 0 ≤ a₂ ∧ a₁ + a₂ = 1 ∧ ∀ ξ : ℝ,
      charFun σ₁ ξ = 1 / (1 + a₁ * (ξ : ℂ) ^ 2) ∧ charFun σ₂ ξ = 1 / (1 + a₂ * (ξ : ℂ) ^ 2) := by
  have hne := charFun_ne_zero h₁ h₂ hreal hΦ
  have hsum := ψ_add_ψ hΦ
  have him₁ : ∀ ξ, (ψ σ₁ ξ).im = 0 := fun ξ ↦ im_ψ_eq_zero (hreal ξ)
  have hsq : ∀ ξ : ℝ, ((ξ : ℂ) ^ 2).re = ξ ^ 2 ∧ ((ξ : ℂ) ^ 2).im = 0 := fun ξ ↦
    ⟨by norm_cast, by norm_cast⟩
  have him₂ : ∀ ξ, (ψ σ₂ ξ).im = 0 := fun ξ ↦ by
    have := congrArg im (hsum ξ); rw [add_im, him₁, (hsq ξ).2] at this; linarith
  have hrsum : ∀ ξ, (ψ σ₁ ξ).re + (ψ σ₂ ξ).re = ξ ^ 2 := fun ξ ↦ by
    have := congrArg re (hsum ξ); rwa [add_re, (hsq ξ).1] at this
  have q₁ := re_ψ_add_add_sub_le h₁ (fun ξ ↦ (hne ξ).1) him₁
  have q₂ := re_ψ_add_add_sub_le h₂ (fun ξ ↦ (hne ξ).2) him₂
  have par : ∀ ξ η, (ψ σ₁ (ξ + η)).re + (ψ σ₁ (ξ - η)).re = 2 * (ψ σ₁ ξ).re + 2 * (ψ σ₁ η).re ∧
      (ψ σ₂ (ξ + η)).re + (ψ σ₂ (ξ - η)).re = 2 * (ψ σ₂ ξ).re + 2 * (ψ σ₂ η).re := by
    intro ξ η
    have := q₁ ξ η; have := q₂ ξ η
    have := hrsum ξ; have := hrsum η; have := hrsum (ξ + η); have := hrsum (ξ - η)
    have : (ξ + η) ^ 2 + (ξ - η) ^ 2 = 2 * ξ ^ 2 + 2 * η ^ 2 := by ring
    constructor <;> linarith
  have e₁ := Real.eq_mul_sq_of_add_add_sub (continuous_re_ψ fun ξ ↦ (hne ξ).1)
    (fun ξ η ↦ (par ξ η).1)
  have e₂ := Real.eq_mul_sq_of_add_add_sub (continuous_re_ψ fun ξ ↦ (hne ξ).2)
    (fun ξ η ↦ (par ξ η).2)
  have ha₁ := re_ψ_nonneg h₁ (hne 1).1
  have ha₂ := re_ψ_nonneg h₂ (hne 1).2
  refine ⟨_, _, ha₁, ha₂, by simpa using hrsum 1, fun ξ ↦ ⟨?_, ?_⟩⟩
  · exact charFun_eq_of_re_ψ (hne ξ).1 (him₁ ξ) (e₁ ξ) ha₁
  · exact charFun_eq_of_re_ψ (hne ξ).2 (him₂ ξ) (e₂ ξ) ha₂

end Funktor.ScottishBook178GID
