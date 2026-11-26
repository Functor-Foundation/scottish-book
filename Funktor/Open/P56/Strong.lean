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
import Funktor.Open.P56.PsiPoly
import Funktor.Open.P56.Dominance
import FormalConjecturesForMathlib.NumberTheory.DiophantineApproximation.Separated

/-!
# Scottish Book Problem 56: blow-up sequences from the polynomial `psiPoly`

* `exists_separated_sequence`: for an irrational `r > 0` there are natural numbers `aₖ`, `nₖ` and
  positive rationals `sₖ` with `δₖ = aₖ - nₖ r ≠ 0`, `|δₖ| ≤ 1 / (k + 2)`, `sₖ ≤ |δₖ| ^ (k + 1)` and
  `nₖ |δₖ| ^ k sₖ ^ k ≥ k`.
* `strong_of_dependence`: if for every `y` the polynomial `psiPoly` attached to `y` depends on the
  variable `n`, then `F` has a blow-up sequence, namely `xₖ = sₖ • θ + aₖ • v + nₖ • (-(r • v))`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset Filter Topology

theorem exists_separated_sequence {r : ℝ} (hr : Irrational r) (hr0 : 0 < r) :
    ∃ (a n : ℕ → ℕ) (s : ℕ → ℚ), ∀ k : ℕ,
      1 ≤ n k ∧ (a k : ℝ) - n k * r ≠ 0 ∧ |(a k : ℝ) - n k * r| ≤ 1 / ((k : ℝ) + 2) ∧
        0 < s k ∧ (s k : ℝ) ≤ |(a k : ℝ) - n k * r| ^ (k + 1) ∧
        (k : ℝ) ≤ n k * |(a k : ℝ) - n k * r| ^ k * (s k : ℝ) ^ k := by
  have key : ∀ k : ℕ, ∃ (a n : ℕ) (s : ℚ),
      1 ≤ n ∧ (a : ℝ) - n * r ≠ 0 ∧ |(a : ℝ) - n * r| ≤ 1 / ((k : ℝ) + 2) ∧
        0 < s ∧ (s : ℝ) ≤ |(a : ℝ) - n * r| ^ (k + 1) ∧
        (k : ℝ) ≤ n * |(a : ℝ) - n * r| ^ k * (s : ℝ) ^ k := by
    intro k
    obtain ⟨ε, hε⟩ : ∃ ε : ℝ, ε = 1 / ((k : ℝ) + 2) := ⟨_, rfl⟩
    have hεpos : 0 < ε := by rw [hε]; positivity
    have hε1 : ε ≤ 1 := by
      rw [hε, div_le_one (by positivity)]
      linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)]
    obtain ⟨s, hs⟩ : ∃ s : ℚ, s = (1 / (2 * ((k : ℚ) + 2))) ^ (k + 1) := ⟨_, rfl⟩
    have hsR : (s : ℝ) = (ε / 2) ^ (k + 1) := by
      rw [hs, hε]
      push_cast
      congr 1
      field_simp
    have hspos : 0 < s := by rw [hs]; positivity
    have hsRpos : (0 : ℝ) < (s : ℝ) := by exact_mod_cast hspos
    have hbase : (0 : ℝ) < (ε / 2) ^ k * (s : ℝ) ^ k := by positivity
    obtain ⟨N, hN⟩ := exists_nat_ge ((k : ℝ) / ((ε / 2) ^ k * (s : ℝ) ^ k))
    obtain ⟨a, n, hNn, hlow, hup⟩ := hr.exists_nat_half_le_abs_sub_mul_le hr0 hεpos hε1 (N + 1)
    have hδpos : 0 < |(a : ℝ) - n * r| := lt_of_lt_of_le (by positivity) hlow
    refine ⟨a, n, s, by omega, abs_pos.mp hδpos, by rw [← hε]; exact hup, hspos, ?_, ?_⟩
    · rw [hsR]
      exact pow_le_pow_left₀ (by positivity) hlow _
    · have h1 : (N : ℝ) ≤ (n : ℝ) := by
        have : N ≤ n := by omega
        exact_mod_cast this
      have h2 : (ε / 2) ^ k ≤ |(a : ℝ) - n * r| ^ k := pow_le_pow_left₀ (by positivity) hlow _
      have h3 : (k : ℝ) ≤ N * ((ε / 2) ^ k * (s : ℝ) ^ k) := by
        rw [div_le_iff₀ hbase] at hN
        exact hN
      calc (k : ℝ) ≤ N * ((ε / 2) ^ k * (s : ℝ) ^ k) := h3
        _ ≤ n * (|(a : ℝ) - n * r| ^ k * (s : ℝ) ^ k) := by gcongr
        _ = n * |(a : ℝ) - n * r| ^ k * (s : ℝ) ^ k := by ring
  choose a n s h using key
  exact ⟨a, n, s, h⟩

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem strong_of_dependence {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (v θ : E) {r : ℝ}
    (hr : Irrational r) (hr0 : 0 < r) (Q : E → ℕ → ℕ → Polynomial ℝ)
    (hQ : ∀ y i j, ∀ t : ℚ,
      (Q y i j).eval (t : ℝ) = latD F v (-(r • v)) i j (y + (t : ℝ) • θ))
    (hdep : ∀ y, ∃ μ ∈ (psiPoly (Q y) r m).support, μ 0 ≠ 0) : HasBlowUpSequence F := by
  obtain ⟨a, n, s, h⟩ := exists_separated_sequence hr hr0
  obtain ⟨δ, hδdef⟩ : ∃ δ : ℕ → ℝ, ∀ k, δ k = (a k : ℝ) - n k * r := ⟨_, fun _ ↦ rfl⟩
  have hn1 : ∀ k, (1 : ℝ) ≤ (n k : ℝ) := fun k ↦ by exact_mod_cast (h k).1
  have hδ0 : ∀ k, δ k ≠ 0 := fun k ↦ by rw [hδdef]; exact (h k).2.1
  have hδle : ∀ k, |δ k| ≤ 1 / ((k : ℝ) + 2) := fun k ↦ by rw [hδdef]; exact (h k).2.2.1
  have hδ1 : ∀ k, |δ k| ≤ 1 := fun k ↦ (hδle k).trans (by
    rw [div_le_one (by positivity)]
    linarith [(Nat.cast_nonneg k : (0 : ℝ) ≤ k)])
  have hspos : ∀ k, (0 : ℝ) < (s k : ℝ) := fun k ↦ by exact_mod_cast (h k).2.2.2.1
  have hsle : ∀ k, (s k : ℝ) ≤ |δ k| ^ (k + 1) := fun k ↦ by rw [hδdef]; exact (h k).2.2.2.2.1
  have hbig : ∀ k : ℕ, (k : ℝ) ≤ n k * |δ k| ^ k * (s k : ℝ) ^ k := fun k ↦ by
    rw [hδdef]; exact (h k).2.2.2.2.2
  have hs1 : ∀ k, (s k : ℝ) ≤ 1 := fun k ↦
    (hsle k).trans (pow_le_one₀ (abs_nonneg _) (hδ1 k))
  have hδlim : Tendsto δ atTop (𝓝 0) := by
    apply squeeze_zero_norm (fun k ↦ ?_) (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
    rw [Real.norm_eq_abs]
    refine (hδle k).trans ?_
    apply one_div_le_one_div_of_le (by positivity)
    linarith
  -- the sequence
  refine ⟨fun k ↦ (s k : ℝ) • θ + a k • v + n k • (-(r • v)), ?_, fun y ↦ ?_⟩
  · have hbound : ∀ k : ℕ, ‖(s k : ℝ) • θ + a k • v + n k • (-(r • v))‖ ≤
        (‖θ‖ + ‖v‖) * (1 / ((k : ℝ) + 1)) := by
      intro k
      have e : (s k : ℝ) • θ + a k • v + n k • (-(r • v)) = (s k : ℝ) • θ + δ k • v := by
        rw [hδdef, ← Nat.cast_smul_eq_nsmul ℝ (a k), ← Nat.cast_smul_eq_nsmul ℝ (n k)]
        module
      rw [e]
      have h1 : ‖(s k : ℝ) • θ‖ ≤ 1 / ((k : ℝ) + 1) * ‖θ‖ := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_pos (hspos k)]
        have : (s k : ℝ) ≤ 1 / ((k : ℝ) + 1) := by
          refine (hsle k).trans ?_
          calc |δ k| ^ (k + 1) ≤ |δ k| ^ 1 :=
                pow_le_pow_of_le_one (abs_nonneg _) (hδ1 k) (by omega)
            _ = |δ k| := pow_one _
            _ ≤ 1 / ((k : ℝ) + 2) := hδle k
            _ ≤ 1 / ((k : ℝ) + 1) := by
                apply one_div_le_one_div_of_le (by positivity)
                linarith
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have h2 : ‖δ k • v‖ ≤ 1 / ((k : ℝ) + 1) * ‖v‖ := by
        rw [norm_smul, Real.norm_eq_abs]
        have : |δ k| ≤ 1 / ((k : ℝ) + 1) := (hδle k).trans (by
          apply one_div_le_one_div_of_le (by positivity)
          linarith)
        exact mul_le_mul_of_nonneg_right this (norm_nonneg _)
      have := norm_add_le ((s k : ℝ) • θ) (δ k • v)
      linarith
    have hlim : Tendsto (fun k : ℕ ↦ (‖θ‖ + ‖v‖) * (1 / ((k : ℝ) + 1))) atTop (𝓝 0) := by
      have := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul (‖θ‖ + ‖v‖)
      simpa using this
    exact squeeze_zero_norm hbound hlim
  · -- blow-up at `y`
    obtain ⟨p, hp⟩ : ∃ p : MvPolynomial (Fin 3) ℝ, p = psiPoly (Q y) r m := ⟨_, rfl⟩
    obtain ⟨M, hM⟩ : ∃ M : ℕ, M = max (MvPolynomial.degreeOf 1 p) (MvPolynomial.degreeOf 2 p) :=
      ⟨_, rfl⟩
    have hval : ∀ k, F ((s k : ℝ) • θ + a k • v + n k • (-(r • v)) + y) =
        MvPolynomial.eval ![(n k : ℝ), δ k, (s k : ℝ)] p := by
      intro k
      rw [hp, hδdef, eval_psiPoly hF v y θ r (Q y) (hQ y) (a k) (n k) (s k)]
      congr 1
      abel
    have hdom := dominance p M
      (fun μ hμ ↦ ⟨(MvPolynomial.monomial_le_degreeOf 1 hμ).trans
          (by rw [hM]; exact le_max_left _ _),
        (MvPolynomial.monomial_le_degreeOf 2 hμ).trans (by rw [hM]; exact le_max_right _ _)⟩)
      (by rw [hp]; exact hdep y)
      (fun k ↦ (n (k + M) : ℝ)) (fun k ↦ δ (k + M)) (fun k ↦ (s (k + M) : ℝ))
      (fun k ↦ hn1 _) (fun k ↦ hδ0 _) (fun k ↦ hδ1 _) (fun k ↦ (hspos _).ne')
      (fun k ↦ by
        rw [abs_of_pos (hspos _)]
        exact (hsle _).trans (pow_le_pow_of_le_one (abs_nonneg _) (hδ1 _) (by omega)))
      ((tendsto_add_atTop_iff_nat M).mpr hδlim)
      (by
        refine tendsto_atTop_mono (fun k ↦ ?_) tendsto_natCast_atTop_atTop
        have h1 := hbig (k + M)
        have h2 : |δ (k + M)| ^ (k + M) ≤ |δ (k + M)| ^ M :=
          pow_le_pow_of_le_one (abs_nonneg _) (hδ1 _) (by omega)
        have h3 : (s (k + M) : ℝ) ^ (k + M) ≤ (s (k + M) : ℝ) ^ M :=
          pow_le_pow_of_le_one (hspos _).le (hs1 _) (by omega)
        rw [abs_of_pos (hspos (k + M))]
        have h4 : (k : ℝ) ≤ ((k + M : ℕ) : ℝ) := by
          push_cast
          linarith [(Nat.cast_nonneg M : (0:ℝ) ≤ M)]
        have h5 : (0 : ℝ) ≤ (n (k + M) : ℝ) := Nat.cast_nonneg _
        have h6 : (0 : ℝ) ≤ |δ (k + M)| ^ (k + M) := by positivity
        have h7 : (0 : ℝ) ≤ (s (k + M) : ℝ) ^ (k + M) := pow_nonneg (hspos _).le _
        calc (k : ℝ) ≤ ((k + M : ℕ) : ℝ) := h4
          _ ≤ n (k + M) * |δ (k + M)| ^ (k + M) * (s (k + M) : ℝ) ^ (k + M) := h1
          _ ≤ n (k + M) * |δ (k + M)| ^ M * (s (k + M) : ℝ) ^ M := by gcongr)
    have hshift : Tendsto (fun k ↦ |F ((s (k + M) : ℝ) • θ + a (k + M) • v +
        n (k + M) • (-(r • v)) + y)|) atTop atTop := by
      refine hdom.congr fun k ↦ ?_
      rw [hval (k + M)]
    exact (tendsto_add_atTop_iff_nat M).mp hshift

end Funktor.Open.P56

#print axioms Funktor.Open.P56.strong_of_dependence
