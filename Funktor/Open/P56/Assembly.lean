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
import Funktor.Open.P56.Quadratic
import Funktor.Open.P56.CaseII

/-!
# Scottish Book Problem 56: quadratic functionals on `ℝ`, Case II.c and assembly

* `dichotomy`: if the additive `ψ` is not of the form `x ↦ c₀ x`, then either `A = s ψ + p · id`
  or `A` is unbounded on every set `{|x| < ε, |ψ x| < ε}`.
* `case_IIc`: the second alternative gives a blow-up sequence.
* `case_II`: `F z = c + A z + β z² + 2 z ψ z` with `A` or `ψ` discontinuous.
* `quadratic`: every discontinuous `F x = c + A x + B x x` on `ℝ` has a blow-up sequence.
-/

namespace Funktor.Open.P56

open ScottishBook56 Filter Topology

theorem map_rat_mul (f : ℝ →+ ℝ) (q : ℚ) (y : ℝ) : f (q * y) = q * f y := by
  have h := map_ratCast_smul f ℝ ℝ q y
  simpa using h

theorem map_nat_mul (f : ℝ →+ ℝ) (k : ℕ) (y : ℝ) : f (k * y) = k * f y := by
  have h := map_nsmul f k y
  simpa [nsmul_eq_mul] using h

theorem dichotomy (A ψ : ℝ →+ ℝ) (hψ : ¬ ∃ c₀, ∀ x, ψ x = c₀ * x) :
    (∃ s p, ∀ z, A z = s * ψ z + p * z) ∨
      ∀ ε > 0, ∀ M, ∃ x, |x| < ε ∧ |ψ x| < ε ∧ M < |A x| := by
  by_contra hcon
  rw [not_or] at hcon
  obtain ⟨h1, h2⟩ := hcon
  push Not at h2
  obtain ⟨ε, hε, M, hM⟩ := h2
  push Not at hψ
  obtain ⟨e, he⟩ := hψ (ψ 1)
  have hD : ψ e - ψ 1 * e ≠ 0 := sub_ne_zero.mpr he
  obtain ⟨s, hs⟩ : ∃ s, s * (ψ e - ψ 1 * e) = A e - A 1 * e :=
    ⟨(A e - A 1 * e) / (ψ e - ψ 1 * e), div_mul_cancel₀ _ hD⟩
  obtain ⟨p, hp⟩ : ∃ p, p = A 1 - s * ψ 1 := ⟨_, rfl⟩
  apply h1
  refine ⟨s, p, fun x ↦ ?_⟩
  -- the additive function `A' = A - s ψ - p · id` vanishes at `1` and at `e`
  obtain ⟨A', hA'⟩ : ∃ A' : ℝ → ℝ, ∀ z, A' z = A z - s * ψ z - p * z := ⟨_, fun _ ↦ rfl⟩
  suffices h0 : A' x = 0 by
    rw [hA'] at h0
    linarith
  have hA'1 : A' 1 = 0 := by rw [hA', hp]; ring
  have hA'e : A' e = 0 := by rw [hA', hp]; linear_combination -hs
  have hbound : ∀ z, |z| < ε → |ψ z| < ε → |A' z| ≤ M + |s| * ε + |p| * ε := by
    intro z hz hψz
    rw [hA']
    have t1 : |A z - s * ψ z - p * z| ≤ |A z| + |s * ψ z| + |p * z| :=
      (abs_sub _ _).trans (add_le_add (abs_sub _ _) le_rfl)
    rw [abs_mul, abs_mul] at t1
    have t2 := mul_le_mul_of_nonneg_left hψz.le (abs_nonneg s)
    have t3 := mul_le_mul_of_nonneg_left hz.le (abs_nonneg p)
    linarith [hM z hz hψz]
  set M' := M + |s| * ε + |p| * ε with hM'
  have key : ∀ k : ℕ, ((k : ℝ) + 1) * |A' x| ≤ M' := by
    intro k
    set K : ℝ := 1 + |e| + |ψ 1| + |ψ e| with hK
    have hKpos : 0 < K := by positivity
    have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
    set η : ℝ := ε / (2 * ((k : ℝ) + 1) * K) with hη
    have hηpos : 0 < η := by positivity
    obtain ⟨a₂, ha₂⟩ : ∃ a₂, a₂ * (ψ e - ψ 1 * e) = ψ x - ψ 1 * x :=
      ⟨(ψ x - ψ 1 * x) / (ψ e - ψ 1 * e), div_mul_cancel₀ _ hD⟩
    obtain ⟨a₁, ha₁⟩ : ∃ a₁, a₁ = x - a₂ * e := ⟨_, rfl⟩
    obtain ⟨q₁, hq₁⟩ := exists_rat_near a₁ hηpos
    obtain ⟨q₂, hq₂⟩ := exists_rat_near a₂ hηpos
    obtain ⟨z, hz⟩ : ∃ z, z = x - q₁ - q₂ * e := ⟨_, rfl⟩
    have hzA : A' z = A' x := by
      have e1 : A' ((q₁ : ℝ)) = q₁ * A' 1 := by
        rw [hA', hA']
        have := map_rat_mul A q₁ 1
        have := map_rat_mul ψ q₁ 1
        simp only [mul_one] at *
        rw [‹A (q₁ : ℝ) = _›, ‹ψ (q₁ : ℝ) = _›]
        ring
      have e2 : A' ((q₂ : ℝ) * e) = q₂ * A' e := by
        rw [hA', hA', map_rat_mul A, map_rat_mul ψ]
        ring
      have e3 : A' z = A' x - A' (q₁ : ℝ) - A' ((q₂ : ℝ) * e) := by
        rw [hz, hA', hA', hA', hA']
        simp only [map_sub]
        ring
      rw [e3, e1, e2, hA'1, hA'e]
      ring
    have hz1 : z = (a₁ - q₁) + (a₂ - q₂) * e := by rw [hz, ha₁]; ring
    have hz2 : ψ z = (a₁ - q₁) * ψ 1 + (a₂ - q₂) * ψ e := by
      have e1 : ψ (q₁ : ℝ) = q₁ * ψ 1 := by
        have := map_rat_mul ψ q₁ 1
        simpa using this
      rw [hz, map_sub, map_sub, map_rat_mul, e1, ha₁]
      linear_combination -ha₂
    have hzs : |z| ≤ η * K := by
      rw [hz1, hK]
      have t1 : |(a₁ - q₁) + (a₂ - q₂) * e| ≤ |a₁ - q₁| + |a₂ - q₂| * |e| := by
        rw [← abs_mul]; exact abs_add_le _ _
      have t2 := mul_le_mul_of_nonneg_right hq₂.le (abs_nonneg e)
      have := mul_nonneg hηpos.le (abs_nonneg (ψ 1))
      have := mul_nonneg hηpos.le (abs_nonneg (ψ e))
      nlinarith [hq₁.le]
    have hψzs : |ψ z| ≤ η * K := by
      rw [hz2, hK]
      have t1 : |(a₁ - q₁) * ψ 1 + (a₂ - q₂) * ψ e| ≤ |a₁ - q₁| * |ψ 1| + |a₂ - q₂| * |ψ e| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
      have t2 := mul_le_mul_of_nonneg_right hq₁.le (abs_nonneg (ψ 1))
      have t3 := mul_le_mul_of_nonneg_right hq₂.le (abs_nonneg (ψ e))
      have := mul_nonneg hηpos.le (abs_nonneg e)
      nlinarith
    have hηK : ((k : ℝ) + 1) * (η * K) < ε := by
      have e1 : ((k : ℝ) + 1) * (η * K) = ε / 2 := by
        rw [hη]; field_simp
      rw [e1]; linarith
    -- apply the bound to `w = (k + 1) z`
    have hw1 : |((k + 1 : ℕ) : ℝ) * z| < ε := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast
      exact (mul_le_mul_of_nonneg_left hzs hk1.le).trans_lt hηK
    have hw2 : |ψ (((k + 1 : ℕ) : ℝ) * z)| < ε := by
      rw [map_nat_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      push_cast
      exact (mul_le_mul_of_nonneg_left hψzs hk1.le).trans_lt hηK
    have hw3 := hbound _ hw1 hw2
    have hw4 : A' (((k + 1 : ℕ) : ℝ) * z) = ((k : ℝ) + 1) * A' x := by
      rw [hA', map_nat_mul A, map_nat_mul ψ, ← hzA, hA']
      push_cast
      ring
    rw [hw4, abs_mul, abs_of_pos hk1] at hw3
    exact hw3
  by_contra hne
  have hpos : 0 < |A' x| := abs_pos.mpr hne
  obtain ⟨k, hk⟩ := exists_nat_gt (M' / |A' x|)
  have h3 := key k
  rw [div_lt_iff₀ hpos] at hk
  nlinarith

/-- Case II.c: `A` is unbounded on every set `{|x| < ε, |ψ x| < ε}`. -/
theorem case_IIc (A ψ : ℝ →+ ℝ)
    (h : ∀ ε > 0, ∀ M, ∃ x, |x| < ε ∧ |ψ x| < ε ∧ M < |A x|) (β c : ℝ) :
    HasBlowUpSequence fun z ↦ c + A z + β * z ^ 2 + 2 * z * ψ z := by
  have key : ∀ n : ℕ, ∃ x : ℝ, |x| < 1 / ((n : ℝ) + 1) ∧ |ψ x| < 1 / ((n : ℝ) + 1) ∧
      (n : ℝ) < |A x| := fun n ↦ h _ (by positivity) n
  choose x hx hψx hAx using key
  have hle : ∀ n : ℕ, (1 : ℝ) / ((n : ℝ) + 1) ≤ 1 := by
    intro n
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
  have hx1 : ∀ n, |x n| ≤ 1 := fun n ↦ (hx n).le.trans (hle n)
  have hx0 : Tendsto x atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun n ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [Real.norm_eq_abs]
    exact (hx n).le
  refine blowUp_of_reduced A (map_add A) ψ β c x hx0 hx1 fun y ↦ ?_
  have hbound : ∀ n : ℕ, (n : ℝ) - 2 * (1 + |y|) ≤ |A (x n) + 2 * (x n + y) * ψ (x n)| := by
    intro n
    have h1 : |2 * (x n + y) * ψ (x n)| ≤ 2 * (1 + |y|) := by
      rw [abs_mul, abs_mul, abs_two]
      have hxy : |x n + y| ≤ 1 + |y| := (abs_add_le _ _).trans (by linarith [hx1 n])
      have hψ1 : |ψ (x n)| ≤ 1 := (hψx n).le.trans (hle n)
      have := mul_le_mul hxy hψ1 (abs_nonneg _) (by positivity)
      linarith
    have h2 := abs_sub_abs_le_abs_sub (A (x n)) (-(2 * (x n + y) * ψ (x n)))
    rw [sub_neg_eq_add, abs_neg] at h2
    linarith [hAx n]
  exact tendsto_atTop_mono hbound (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop)

/-- Case II: `F z = c + A z + β z² + 2 z ψ z` with `A` or `ψ` discontinuous. -/
theorem case_II (A ψ : ℝ →+ ℝ) (β c : ℝ) (h : ¬ Continuous A ∨ ¬ Continuous ψ) :
    HasBlowUpSequence fun z ↦ c + A z + β * z ^ 2 + 2 * z * ψ z := by
  by_cases hψ : ∃ c₀, ∀ x, ψ x = c₀ * x
  · obtain ⟨c₀, hc₀⟩ := hψ
    have hψc : Continuous ψ := by
      have : (ψ : ℝ → ℝ) = fun x ↦ c₀ * x := funext hc₀
      rw [this]
      fun_prop
    have hA : ¬ Continuous A := h.resolve_right (not_not.mpr hψc)
    have e : (fun z ↦ c + A z + β * z ^ 2 + 2 * z * ψ z) =
        fun z ↦ c + A z + (β + 2 * c₀) * z ^ 2 := by
      funext z
      rw [hc₀]
      ring
    rw [e]
    exact case_IIa A hA _ c
  · have hψd : ¬ Continuous ψ := by
      intro hc
      apply hψ
      refine ⟨ψ 1, fun x ↦ ?_⟩
      have := map_real_smul ψ hc x 1
      simpa [mul_comm] using this
    rcases dichotomy A ψ hψ with ⟨s, p, hsp⟩ | hunb
    · have e : (fun z ↦ c + A z + β * z ^ 2 + 2 * z * ψ z) =
          fun z ↦ c + (s * ψ z + p * z) + β * z ^ 2 + 2 * z * ψ z := by
        funext z
        rw [hsp]
      rw [e]
      exact case_IIb ψ hψd s p β c
    · exact case_IIc A ψ hunb β c

/-- Every discontinuous quadratic functional `F x = c + A x + B x x` on `ℝ` (with `A` additive
and `B` symmetric biadditive) has a blow-up sequence. -/
theorem quadratic (A : ℝ →+ ℝ) (B : ℝ →+ ℝ →+ ℝ) (hB : ∀ x y, B x y = B y x) (c : ℝ)
    (hF : ¬ Continuous fun x ↦ c + A x + B x x) :
    HasBlowUpSequence fun x ↦ c + A x + B x x := by
  by_cases hd : ∃ v, B v v + B 1 1 * v ^ 2 - 2 * v * B 1 v ≠ 0
  · obtain ⟨v, hv⟩ := hd
    exact case_I A B hB c v hv
  · push Not at hd
    set β := B 1 1 with hβ
    -- `ψ = B 1 - β · id`
    obtain ⟨ψ, hψ⟩ : ∃ ψ : ℝ →+ ℝ, ∀ z, ψ z = B 1 z - β * z :=
      ⟨B 1 - AddMonoidHom.mulLeft β, fun z ↦ by simp⟩
    have e : (fun x ↦ c + A x + B x x) = fun z ↦ c + A z + β * z ^ 2 + 2 * z * ψ z := by
      funext z
      rw [hψ]
      linear_combination hd z
    rw [e] at hF ⊢
    refine case_II A ψ β c ?_
    by_contra hcon
    rw [not_or, not_not, not_not] at hcon
    apply hF
    have h1 := hcon.1
    have h2 := hcon.2
    fun_prop

end Funktor.Open.P56

#print axioms Funktor.Open.P56.quadratic
