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
import FormalConjectures.ScottishBook.«56»

/-!
# Scottish Book Problem 56: quadratic functionals on `ℝ`, Case II (first part)

Here `F z = c + A z + β z² + 2 z ψ z` with `A`, `ψ` additive. For a sequence `xₙ → 0` the
difference `F (xₙ + y) - (A xₙ + 2 (xₙ + y) ψ xₙ)` stays bounded, so it is enough to make
`|A xₙ + 2 (xₙ + y) ψ xₙ| → ∞` for every `y` (`blowUp_of_reduced`).

* `case_IIa`: `ψ = 0` and `A` discontinuous.
* `case_IIb`: `ψ` discontinuous and `A = s ψ + p · id`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

/-- A discontinuous additive function is unbounded on every neighbourhood of zero. -/
theorem exists_small_large (f : ℝ →+ ℝ) (hf : ¬ Continuous f) {ε : ℝ} (hε : 0 < ε) (M : ℝ) :
    ∃ x : ℝ, |x| < ε ∧ M < |f x| := by
  have hball : Metric.ball (0 : ℝ) ε ∈ 𝓝 (0 : ℝ) := Metric.ball_mem_nhds 0 hε
  have hnb : ¬ Bornology.IsBounded (f '' Metric.ball (0 : ℝ) ε) :=
    fun hb ↦ hf (f.continuous_of_isBounded_nhds_zero hball hb)
  rw [isBounded_iff_forall_norm_le] at hnb
  push Not at hnb
  obtain ⟨_, ⟨x, hx, rfl⟩, hlt⟩ := hnb M
  exact ⟨x, by simpa using hx, by simpa using hlt⟩

/-- Reduction: the terms of `F (xₙ + y)` not involving `A xₙ` and `ψ xₙ` are bounded. -/
theorem blowUp_of_reduced (A : ℝ → ℝ) (hA : ∀ a b, A (a + b) = A a + A b) (ψ : ℝ →+ ℝ)
    (β c : ℝ) (x : ℕ → ℝ) (hx0 : Tendsto x atTop (𝓝 0)) (hx1 : ∀ n, |x n| ≤ 1)
    (h : ∀ y, Tendsto (fun n ↦ |A (x n) + 2 * (x n + y) * ψ (x n)|) atTop atTop) :
    HasBlowUpSequence fun z ↦ c + A z + β * z ^ 2 + 2 * z * ψ z := by
  refine ⟨x, hx0, fun y ↦ ?_⟩
  have hbound : ∀ n, |A (x n) + 2 * (x n + y) * ψ (x n)| -
      (|c + A y| + |β| * (1 + |y|) ^ 2 + 2 * (1 + |y|) * |ψ y|) ≤
      |c + A (x n + y) + β * (x n + y) ^ 2 + 2 * (x n + y) * ψ (x n + y)| := by
    intro n
    have hxy : |x n + y| ≤ 1 + |y| := (abs_add_le _ _).trans (by linarith [hx1 n])
    have h1 : |β * (x n + y) ^ 2| ≤ |β| * (1 + |y|) ^ 2 := by
      rw [abs_mul, abs_pow]
      exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hxy 2) (abs_nonneg _)
    have h2 : |2 * (x n + y) * ψ y| ≤ 2 * (1 + |y|) * |ψ y| := by
      rw [abs_mul, abs_mul, abs_two]
      exact mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    have e : c + A (x n + y) + β * (x n + y) ^ 2 + 2 * (x n + y) * ψ (x n + y) =
        (A (x n) + 2 * (x n + y) * ψ (x n)) +
          ((c + A y) + β * (x n + y) ^ 2 + 2 * (x n + y) * ψ y) := by
      rw [hA, map_add]
      ring
    rw [e]
    have h3 : |(c + A y) + β * (x n + y) ^ 2 + 2 * (x n + y) * ψ y| ≤
        |c + A y| + |β| * (1 + |y|) ^ 2 + 2 * (1 + |y|) * |ψ y| :=
      (abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans (add_le_add le_rfl h1)) h2)
    have h4 := abs_sub_abs_le_abs_sub (A (x n) + 2 * (x n + y) * ψ (x n))
      (-((c + A y) + β * (x n + y) ^ 2 + 2 * (x n + y) * ψ y))
    rw [sub_neg_eq_add, abs_neg] at h4
    linarith
  exact tendsto_atTop_mono hbound (tendsto_atTop_add_const_right _ _ (h y))

/-- Case II.a: `ψ = 0` and `A` discontinuous. -/
theorem case_IIa (A : ℝ →+ ℝ) (hA : ¬ Continuous A) (β c : ℝ) :
    HasBlowUpSequence fun z ↦ c + A z + β * z ^ 2 := by
  have key : ∀ n : ℕ, ∃ x : ℝ, |x| < 1 / ((n : ℝ) + 1) ∧ (n : ℝ) < |A x| :=
    fun n ↦ exists_small_large A hA (by positivity) n
  choose x hx hAx using key
  have hx1 : ∀ n, |x n| ≤ 1 := by
    intro n
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (hx n).le.trans h1
  have hx0 : Tendsto x atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact (hx n).le
  have h := blowUp_of_reduced A (map_add A) 0 β c x hx0 hx1 fun y ↦ by
    simp only [AddMonoidHom.zero_apply, mul_zero, add_zero]
    exact tendsto_atTop_mono (fun n ↦ (hAx n).le) tendsto_natCast_atTop_atTop
  simpa using h

/-- For a discontinuous additive `ψ` there are arbitrarily small `x` with `|x ψ x|` large. -/
theorem exists_small_mul_large (ψ : ℝ →+ ℝ) (hψ : ¬ Continuous ψ) (n : ℕ) :
    ∃ x : ℝ, |x| ≤ 1 / ((n : ℝ) + 1) ∧ (n : ℝ) ≤ |x * ψ x| := by
  set N : ℝ := (n : ℝ) + 1 with hN
  have hNpos : 0 < N := by positivity
  obtain ⟨w, hw, hψw⟩ := exists_small_large ψ hψ (ε := 1 / (4 * N ^ 3)) (by positivity) 1
  have hw0 : w ≠ 0 := by
    rintro rfl
    simp at hψw
    linarith [hψw]
  have hwpos : 0 < |w| := abs_pos.mpr hw0
  obtain ⟨r, hr1, hr2⟩ := exists_rat_btwn
    (show 1 / (2 * N * |w|) < 1 / (N * |w|) by
      apply one_div_lt_one_div_of_lt (by positivity)
      nlinarith [mul_pos hNpos hwpos])
  have hrpos : (0 : ℝ) < r := lt_trans (by positivity) hr1
  refine ⟨r * w, ?_, ?_⟩
  · rw [abs_mul, abs_of_pos hrpos]
    have := mul_lt_mul_of_pos_right hr2 hwpos
    have e : 1 / (N * |w|) * |w| = 1 / N := by field_simp
    linarith
  · have hψr : ψ (r * w) = r * ψ w := by
      have h := map_ratCast_smul ψ ℝ ℝ r w
      simpa using h
    rw [hψr]
    have e : (r : ℝ) * w * (r * ψ w) = r ^ 2 * (w * ψ w) := by ring
    rw [e, abs_mul, abs_mul, abs_pow, abs_of_pos hrpos]
    -- r² |w| |ψ w| ≥ |w| / (4 N² |w|²) = 1 / (4 N² |w|) > N
    have h1 : 1 / (2 * N * |w|) ^ 2 ≤ (r : ℝ) ^ 2 := by
      rw [← one_div_pow]
      exact pow_le_pow_left₀ (by positivity) hr1.le 2
    have h2 : 1 / (2 * N * |w|) ^ 2 * (|w| * 1) ≤ (r : ℝ) ^ 2 * (|w| * |ψ w|) :=
      mul_le_mul h1 (mul_le_mul_of_nonneg_left hψw.le hwpos.le) (by positivity) (by positivity)
    have h3 : N ≤ 1 / (2 * N * |w|) ^ 2 * (|w| * 1) := by
      have e2 : 1 / (2 * N * |w|) ^ 2 * (|w| * 1) = 1 / (4 * N ^ 2 * |w|) := by
        field_simp
        ring
      rw [e2, le_div_iff₀ (by positivity)]
      have hw' : |w| * (4 * N ^ 3) < 1 := by
        rw [lt_div_iff₀ (by positivity)] at hw
        linarith
      nlinarith
    have : (n : ℝ) ≤ N := by rw [hN]; linarith
    linarith

/-- Case II.b: `ψ` discontinuous and `A = s ψ + p · id`. -/
theorem case_IIb (ψ : ℝ →+ ℝ) (hψ : ¬ Continuous ψ) (s p β c : ℝ) :
    HasBlowUpSequence fun z ↦ c + (s * ψ z + p * z) + β * z ^ 2 + 2 * z * ψ z := by
  choose x hx hxψ using exists_small_mul_large ψ hψ
  have hx1 : ∀ n, |x n| ≤ 1 := by
    intro n
    have h1 : (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
      rw [div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    exact (hx n).trans h1
  have hx0 : Tendsto x atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact hx n
  have hψn : ∀ n : ℕ, (n : ℝ) ≤ |ψ (x n)| := by
    intro n
    have h1 : |x n * ψ (x n)| ≤ |ψ (x n)| := by
      rw [abs_mul]
      exact mul_le_of_le_one_left (abs_nonneg _) (hx1 n)
    exact (hxψ n).trans h1
  refine blowUp_of_reduced (fun z ↦ s * ψ z + p * z) (fun a b ↦ by rw [map_add]; ring) ψ β c x
    hx0 hx1 fun y ↦ ?_
  have e : ∀ n, s * ψ (x n) + p * x n + 2 * (x n + y) * ψ (x n) =
      ψ (x n) * ((2 * y + s) + 2 * x n) + p * x n := fun n ↦ by ring
  simp only [e]
  have hpx : ∀ n, |p * x n| ≤ |p| := fun n ↦ by
    rw [abs_mul]
    exact mul_le_of_le_one_right (abs_nonneg _) (hx1 n)
  by_cases ht : 2 * y + s = 0
  · -- the expression is `2 xₙ ψ xₙ + p xₙ`
    have hbound : ∀ n : ℕ, 2 * (n : ℝ) - |p| ≤ |ψ (x n) * ((2 * y + s) + 2 * x n) + p * x n| := by
      intro n
      rw [ht, zero_add]
      have h1 := abs_sub_abs_le_abs_sub (ψ (x n) * (2 * x n)) (-(p * x n))
      rw [sub_neg_eq_add, abs_neg] at h1
      have h2 : |ψ (x n) * (2 * x n)| = 2 * |x n * ψ (x n)| := by
        rw [show ψ (x n) * (2 * x n) = 2 * (x n * ψ (x n)) by ring, abs_mul, abs_two]
      linarith [hxψ n, hpx n]
    refine tendsto_atTop_mono hbound (tendsto_atTop_add_const_right _ _ ?_)
    exact Tendsto.const_mul_atTop (by norm_num) tendsto_natCast_atTop_atTop
  · -- the factor `ψ xₙ` wins
    have htpos : 0 < |2 * y + s| := abs_pos.mpr ht
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) * (|2 * y + s| / 2) - |p| ≤
        |ψ (x n) * ((2 * y + s) + 2 * x n) + p * x n| := by
      filter_upwards [eventually_ge_atTop ⌈4 / |2 * y + s|⌉₊] with n hn
      have hn' : 4 / |2 * y + s| ≤ (n : ℝ) + 1 := by
        have h1 : 4 / |2 * y + s| ≤ ⌈4 / |2 * y + s|⌉₊ := Nat.le_ceil _
        have h2 : ((⌈4 / |2 * y + s|⌉₊ : ℕ) : ℝ) ≤ n := by exact_mod_cast hn
        linarith
      have hxn : 2 * |x n| ≤ |2 * y + s| / 2 := by
        have h1 := hx n
        have h2 : 1 / ((n : ℝ) + 1) ≤ |2 * y + s| / 4 := by
          rw [div_le_iff₀ (by positivity)]
          rw [div_le_iff₀ htpos] at hn'
          nlinarith
        linarith
      have h3 : |2 * y + s| / 2 ≤ |(2 * y + s) + 2 * x n| := by
        have h := abs_sub_abs_le_abs_sub (2 * y + s) (-(2 * x n))
        rw [sub_neg_eq_add, abs_neg, abs_mul, abs_two] at h
        linarith
      have h4 : (n : ℝ) * (|2 * y + s| / 2) ≤ |ψ (x n) * ((2 * y + s) + 2 * x n)| := by
        rw [abs_mul]
        exact mul_le_mul (hψn n) h3 (by positivity) (abs_nonneg _)
      have h5 := abs_sub_abs_le_abs_sub (ψ (x n) * ((2 * y + s) + 2 * x n)) (-(p * x n))
      rw [sub_neg_eq_add, abs_neg] at h5
      linarith [hpx n]
    refine tendsto_atTop_mono' atTop hev (tendsto_atTop_add_const_right _ _ ?_)
    exact Tendsto.atTop_mul_const (by positivity) tendsto_natCast_atTop_atTop

end Funktor.Open.P56

#print axioms Funktor.Open.P56.case_IIa
#print axioms Funktor.Open.P56.case_IIb
