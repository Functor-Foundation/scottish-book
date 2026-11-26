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
import Mathlib

/-!
# A dominance lemma for polynomials in three variables

Let `p` be a real polynomial in the variables `(n, δ, s)` which depends on `n`, with the exponents
of `δ` and `s` bounded by `M`. Along a sequence with `n ≥ 1`, `δ → 0`, `0 < |s| ≤ |δ| ^ (M + 1)`
and `n |δ| ^ M |s| ^ M → ∞`, the values `|p (n, δ, s)|` tend to infinity: the leading monomial
(largest power of `n`, then smallest power of `s`, then smallest power of `δ`) dominates.
-/

namespace Funktor.Open.P56

open Filter Topology Finset

/-- A leading exponent: largest power of the variable `0`, then smallest power of the variable
`2`, then smallest power of the variable `1`. -/
theorem exists_leading (S : Finset (Fin 3 →₀ ℕ)) (hS : ∃ μ ∈ S, μ 0 ≠ 0) :
    ∃ ν ∈ S, ν 0 ≠ 0 ∧ ∀ μ ∈ S, μ ≠ ν →
      μ 0 < ν 0 ∨ (μ 0 = ν 0 ∧ ν 2 < μ 2) ∨ (μ 0 = ν 0 ∧ μ 2 = ν 2 ∧ ν 1 < μ 1) := by
  classical
  obtain ⟨μ₀, hμ₀, hne⟩ := hS
  obtain ⟨α, hα, hαmax⟩ := S.exists_max_image (fun μ ↦ μ 0) ⟨μ₀, hμ₀⟩
  obtain ⟨β, hβ, hβmin⟩ := (S.filter fun μ ↦ μ 0 = α 0).exists_min_image (fun μ ↦ μ 2)
    ⟨α, mem_filter.mpr ⟨hα, rfl⟩⟩
  obtain ⟨ν, hν, hνmin⟩ := ((S.filter fun μ ↦ μ 0 = α 0).filter fun μ ↦ μ 2 = β 2).exists_min_image
    (fun μ ↦ μ 1) ⟨β, mem_filter.mpr ⟨hβ, rfl⟩⟩
  have hν' := mem_filter.mp hν
  have hν'' := mem_filter.mp hν'.1
  refine ⟨ν, hν''.1, ?_, fun μ hμ hμν ↦ ?_⟩
  · have h : μ₀ 0 ≤ α 0 := hαmax μ₀ hμ₀
    have h2 : ν 0 = α 0 := hν''.2
    omega
  · have h0 : μ 0 ≤ α 0 := hαmax μ hμ
    have hν0 : ν 0 = α 0 := hν''.2
    have hν2 : ν 2 = β 2 := hν'.2
    by_cases e0 : μ 0 = α 0
    · have hμ2 : μ ∈ S.filter fun μ ↦ μ 0 = α 0 := mem_filter.mpr ⟨hμ, e0⟩
      have h2 : β 2 ≤ μ 2 := hβmin μ hμ2
      by_cases e2 : μ 2 = β 2
      · have hμ3 : μ ∈ (S.filter fun μ ↦ μ 0 = α 0).filter fun μ ↦ μ 2 = β 2 :=
          mem_filter.mpr ⟨hμ2, e2⟩
        have h1 : ν 1 ≤ μ 1 := hνmin μ hμ3
        have e1 : μ 1 ≠ ν 1 := by
          intro e1
          apply hμν
          ext i
          fin_cases i
          · simp only [Fin.zero_eta]; omega
          · simp only [Fin.mk_one]; exact e1
          · change μ 2 = ν 2; omega
        right; right
        exact ⟨by omega, by omega, by omega⟩
      · right; left
        exact ⟨by omega, by omega⟩
    · left
      omega

/-- The dominance lemma. -/
theorem dominance (p : MvPolynomial (Fin 3) ℝ) (M : ℕ)
    (hM : ∀ μ ∈ p.support, μ 1 ≤ M ∧ μ 2 ≤ M) (hdep : ∃ μ ∈ p.support, μ 0 ≠ 0)
    (n δ s : ℕ → ℝ) (hn : ∀ k, 1 ≤ n k) (hδ0 : ∀ k, δ k ≠ 0) (hδ1 : ∀ k, |δ k| ≤ 1)
    (hs0 : ∀ k, s k ≠ 0) (hs : ∀ k, |s k| ≤ |δ k| ^ (M + 1))
    (hδ : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun k ↦ n k * |δ k| ^ M * |s k| ^ M) atTop atTop) :
    Tendsto (fun k ↦ |MvPolynomial.eval ![n k, δ k, s k] p|) atTop atTop := by
  classical
  obtain ⟨ν, hνS, hν0, hlead⟩ := exists_leading p.support hdep
  -- the size of a monomial
  obtain ⟨mono, hmono⟩ : ∃ mono : (Fin 3 →₀ ℕ) → ℕ → ℝ,
      ∀ μ k, mono μ k = n k ^ μ 0 * |δ k| ^ μ 1 * |s k| ^ μ 2 := ⟨_, fun _ _ ↦ rfl⟩
  have hn0 : ∀ k, 0 < n k := fun k ↦ lt_of_lt_of_le one_pos (hn k)
  have hδpos : ∀ k, 0 < |δ k| := fun k ↦ abs_pos.mpr (hδ0 k)
  have hspos : ∀ k, 0 < |s k| := fun k ↦ abs_pos.mpr (hs0 k)
  have hs1 : ∀ k, |s k| ≤ 1 := fun k ↦
    (hs k).trans (pow_le_one₀ (abs_nonneg _) (hδ1 k))
  have hmono_pos : ∀ μ k, 0 < mono μ k := fun μ k ↦ by
    rw [hmono]
    have := hn0 k
    have := hδpos k
    have := hspos k
    positivity
  -- the value of a monomial
  have hterm : ∀ (μ : Fin 3 →₀ ℕ) (k : ℕ), |∏ i, (![n k, δ k, s k] i) ^ μ i| = mono μ k := by
    intro μ k
    rw [Fin.prod_univ_three, hmono]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, Matrix.tail_cons,
      Matrix.head_cons, abs_mul, abs_pow]
    rw [abs_of_pos (hn0 k)]
  -- the small factor
  obtain ⟨ε, hε⟩ : ∃ ε : ℕ → ℝ, ∀ k, ε k = |δ k| + (n k * |δ k| ^ M * |s k| ^ M)⁻¹ :=
    ⟨_, fun _ ↦ rfl⟩
  have hεlim : Tendsto ε atTop (𝓝 0) := by
    have h1 : Tendsto (fun k ↦ |δ k|) atTop (𝓝 0) := by
      simpa using hδ.abs
    have h2 := hbig.inv_tendsto_atTop
    have h3 := h1.add h2
    rw [add_zero] at h3
    exact h3.congr fun k ↦ by rw [hε]; rfl
  have hbigpos : ∀ k, 0 < n k * |δ k| ^ M * |s k| ^ M := fun k ↦ by
    have := hn0 k
    have := hδpos k
    have := hspos k
    positivity
  -- every other monomial is small compared with the leading one
  have hsmall : ∀ μ ∈ p.support, μ ≠ ν → ∀ k, mono μ k ≤ ε k * mono ν k := by
    intro μ hμ hμν k
    have hMμ := hM μ hμ
    have hMν := hM ν hνS
    have a0 := hn0 k
    have a1 := hδpos k
    have a2 := hspos k
    have d1 := hδ1 k
    have s1 := hs1 k
    have hε1 : |δ k| ≤ ε k := by
      rw [hε]
      have := inv_pos.mpr (hbigpos k)
      linarith
    have hε2 : (n k * |δ k| ^ M * |s k| ^ M)⁻¹ ≤ ε k := by
      rw [hε]
      linarith
    rw [hmono, hmono]
    rcases hlead μ hμ hμν with h | ⟨h0, h2⟩ | ⟨h0, h2, h1⟩
    · -- smaller power of `n`
      have e1 : n k ^ μ 0 * |δ k| ^ μ 1 * |s k| ^ μ 2 ≤ n k ^ μ 0 := by
        have t1 : |δ k| ^ μ 1 ≤ 1 := pow_le_one₀ a1.le d1
        have t2 : |s k| ^ μ 2 ≤ 1 := pow_le_one₀ a2.le s1
        have t3 : 0 < n k ^ μ 0 := by positivity
        calc n k ^ μ 0 * |δ k| ^ μ 1 * |s k| ^ μ 2 ≤ n k ^ μ 0 * 1 * 1 := by gcongr
          _ = n k ^ μ 0 := by ring
      have e2 : n k ^ (μ 0 + 1) * |δ k| ^ M * |s k| ^ M ≤
          n k ^ ν 0 * |δ k| ^ ν 1 * |s k| ^ ν 2 := by
        have t1 : n k ^ (μ 0 + 1) ≤ n k ^ ν 0 := pow_le_pow_right₀ (hn k) (by omega)
        have t2 : |δ k| ^ M ≤ |δ k| ^ ν 1 := pow_le_pow_of_le_one a1.le d1 hMν.1
        have t3 : |s k| ^ M ≤ |s k| ^ ν 2 := pow_le_pow_of_le_one a2.le s1 hMν.2
        gcongr
      have e3 : n k ^ μ 0 = (n k * |δ k| ^ M * |s k| ^ M)⁻¹ *
          (n k ^ (μ 0 + 1) * |δ k| ^ M * |s k| ^ M) := by
        have := (hbigpos k).ne'
        field_simp
        ring
      calc n k ^ μ 0 * |δ k| ^ μ 1 * |s k| ^ μ 2 ≤ n k ^ μ 0 := e1
        _ = (n k * |δ k| ^ M * |s k| ^ M)⁻¹ * (n k ^ (μ 0 + 1) * |δ k| ^ M * |s k| ^ M) := e3
        _ ≤ ε k * (n k ^ ν 0 * |δ k| ^ ν 1 * |s k| ^ ν 2) :=
            mul_le_mul hε2 e2 (by positivity) (le_trans (inv_pos.mpr (hbigpos k)).le hε2)
    · -- same power of `n`, larger power of `s`
      have t1 : |δ k| ^ μ 1 ≤ 1 := pow_le_one₀ a1.le d1
      have t2 : |s k| ^ μ 2 ≤ |s k| ^ (ν 2 + 1) := pow_le_pow_of_le_one a2.le s1 (by omega)
      have t3 : |s k| ^ (ν 2 + 1) ≤ |s k| ^ ν 2 * |δ k| ^ (M + 1) := by
        rw [pow_succ]
        exact mul_le_mul_of_nonneg_left (hs k) (by positivity)
      have t4 : |δ k| ^ (M + 1) ≤ |δ k| * |δ k| ^ ν 1 := by
        rw [pow_succ, mul_comm]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_of_le_one a1.le d1 hMν.1) a1.le
      rw [h0]
      calc n k ^ ν 0 * |δ k| ^ μ 1 * |s k| ^ μ 2 ≤ n k ^ ν 0 * 1 * |s k| ^ (ν 2 + 1) := by gcongr
        _ ≤ n k ^ ν 0 * 1 * (|s k| ^ ν 2 * |δ k| ^ (M + 1)) := by gcongr
        _ ≤ n k ^ ν 0 * 1 * (|s k| ^ ν 2 * (|δ k| * |δ k| ^ ν 1)) := by gcongr
        _ = |δ k| * (n k ^ ν 0 * |δ k| ^ ν 1 * |s k| ^ ν 2) := by ring
        _ ≤ ε k * (n k ^ ν 0 * |δ k| ^ ν 1 * |s k| ^ ν 2) := by gcongr
    · -- same powers of `n` and `s`, larger power of `δ`
      have t1 : |δ k| ^ μ 1 ≤ |δ k| ^ (ν 1 + 1) := pow_le_pow_of_le_one a1.le d1 (by omega)
      rw [h0, h2]
      calc n k ^ ν 0 * |δ k| ^ μ 1 * |s k| ^ ν 2 ≤ n k ^ ν 0 * |δ k| ^ (ν 1 + 1) * |s k| ^ ν 2 := by
            gcongr
        _ = |δ k| * (n k ^ ν 0 * |δ k| ^ ν 1 * |s k| ^ ν 2) := by ring
        _ ≤ ε k * (n k ^ ν 0 * |δ k| ^ ν 1 * |s k| ^ ν 2) := by gcongr
  -- lower bound for the value of `p`
  obtain ⟨c, hc⟩ : ∃ c : ℝ, c = |MvPolynomial.coeff ν p| := ⟨_, rfl⟩
  have hcpos : 0 < c := by
    rw [hc]
    exact abs_pos.mpr (MvPolynomial.mem_support_iff.mp hνS)
  obtain ⟨T, hT⟩ : ∃ T : ℝ, T = ∑ μ ∈ p.support.erase ν, |MvPolynomial.coeff μ p| := ⟨_, rfl⟩
  have hT0 : 0 ≤ T := by rw [hT]; exact sum_nonneg fun μ _ ↦ abs_nonneg _
  have hlow : ∀ k, mono ν k * (c - ε k * T) ≤ |MvPolynomial.eval ![n k, δ k, s k] p| := by
    intro k
    rw [MvPolynomial.eval_eq', ← add_sum_erase p.support _ hνS]
    have h1 : |∑ μ ∈ p.support.erase ν, MvPolynomial.coeff μ p * ∏ i, (![n k, δ k, s k] i) ^ μ i| ≤
        ε k * T * mono ν k := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      rw [hT, mul_sum, sum_mul]
      refine sum_le_sum fun μ hμ ↦ ?_
      have hμ' := mem_erase.mp hμ
      rw [abs_mul, hterm]
      have := hsmall μ hμ'.2 hμ'.1 k
      have hc0 := abs_nonneg (MvPolynomial.coeff μ p)
      calc |MvPolynomial.coeff μ p| * mono μ k ≤ |MvPolynomial.coeff μ p| * (ε k * mono ν k) := by
            gcongr
        _ = ε k * |MvPolynomial.coeff μ p| * mono ν k := by ring
    have h2 := abs_sub_abs_le_abs_sub (MvPolynomial.coeff ν p * ∏ i, (![n k, δ k, s k] i) ^ ν i)
      (-(∑ μ ∈ p.support.erase ν, MvPolynomial.coeff μ p * ∏ i, (![n k, δ k, s k] i) ^ μ i))
    rw [sub_neg_eq_add, abs_neg, abs_mul, hterm, ← hc] at h2
    nlinarith
  -- eventually `ε T ≤ c / 2`
  have hev : ∀ᶠ k in atTop, (c / 2) * (n k * |δ k| ^ M * |s k| ^ M) ≤
      |MvPolynomial.eval ![n k, δ k, s k] p| := by
    have h1 : ∀ᶠ k in atTop, ε k * T < c / 2 := by
      have := (hεlim.mul_const T)
      rw [zero_mul] at this
      exact this.eventually (gt_mem_nhds (by positivity))
    filter_upwards [h1] with k hk
    have hMν := hM ν hνS
    have h2 : n k * |δ k| ^ M * |s k| ^ M ≤ mono ν k := by
      rw [hmono]
      have t1 : n k ≤ n k ^ ν 0 := by
        calc n k = n k ^ 1 := (pow_one _).symm
          _ ≤ n k ^ ν 0 := pow_le_pow_right₀ (hn k) (by omega)
      have t2 : |δ k| ^ M ≤ |δ k| ^ ν 1 := pow_le_pow_of_le_one (hδpos k).le (hδ1 k) hMν.1
      have t3 : |s k| ^ M ≤ |s k| ^ ν 2 := pow_le_pow_of_le_one (hspos k).le (hs1 k) hMν.2
      have := hn0 k
      gcongr
    have h3 := hlow k
    have h4 := hmono_pos ν k
    have h5 := hbigpos k
    nlinarith
  exact tendsto_atTop_mono' atTop hev (Tendsto.const_mul_atTop (by positivity) hbig)

end Funktor.Open.P56

#print axioms Funktor.Open.P56.dominance
