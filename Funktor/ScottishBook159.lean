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
import FormalConjectures.ScottishBook.«159»
import FormalConjecturesForMathlib.Topology.ContinuousMap.PowerSeriesPartialSums

/-!
# Scottish Book Problem 159: no universal power series with bounded index, and Mazur's criterion

Proof of `ScottishBook159.scottish_book_159`. Instead of the functions `sin² (2ᵏ π x)` of the
addendum we use `N + 2` bumps of height `1` with disjoint interiors: two of them would have to be
approximated within `ε` by the same partial sum (pigeonhole), but at the peak of one of them
the two functions differ by `1`. This works for every `ε ≤ 1/2`, and the constant `1/2` serves
every `ε > 1/2`, which gives the sharp threshold `scottish_book_159.variants.threshold`.

Mazur's addendum (a bounded family of continuous functions vanishing at `0` is served by one power
series exactly when it is equicontinuous on `[0, 1]`) is Mazur's theorem in the library module
`FormalConjecturesForMathlib.Topology.ContinuousMap.PowerSeriesPartialSums`: necessity directly,
sufficiency from Arzelà–Ascoli, a Weierstrass approximation in the variable `xᵐ` (so that a block
of the series starts at any prescribed degree), and a recursive construction of one series serving
countably many targets.
-/

open Set ScottishBook159

namespace Funktor.ScottishBook159

/-- No power series serves `T` within `ε ≤ 1/2` with a bounded number of partial sums: two of
`N + 2` bumps of height `1` with disjoint interiors would share a partial sum (pigeonhole), but at
the peak of one of them the two functions differ by `1 ≥ 2 ε`. -/
theorem not_exists_of_le_half {ε : ℝ} (hε : ε ≤ 1 / 2) :
    ¬ ∃ a : ℕ → ℝ, ∃ N : ℕ, ∀ f ∈ T, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε := by
  rintro ⟨a, N, hN⟩
  have hN3 : (0 : ℝ) < N + 3 := by positivity
  set M : ℝ := 2 * (N + 3) with hM
  let c : Fin (N + 2) → ℝ := fun k ↦ ((k : ℕ) + 1 : ℝ) / (N + 3)
  let f : Fin (N + 2) → ℝ → ℝ := fun k x ↦ max 0 (1 - M * |x - c k|)
  have hc0 : ∀ k, 1 / (N + 3 : ℝ) ≤ c k := by
    intro k; simp only [c]
    gcongr; linarith [(Nat.cast_nonneg (k : ℕ) : (0 : ℝ) ≤ k)]
  have hc1 : ∀ k, c k ≤ 1 := by
    intro k; simp only [c]
    rw [div_le_one hN3]
    have : ((k : ℕ) : ℝ) ≤ N + 1 := by exact_mod_cast Nat.le_of_lt_succ k.2
    linarith
  have hcI : ∀ k, c k ∈ Icc (0 : ℝ) 1 := fun k ↦
    ⟨le_trans (by positivity) (hc0 k), hc1 k⟩
  have hfar : ∀ j k : Fin (N + 2), j ≠ k → 1 ≤ M * |c k - c j| := by
    intro j k hjk
    have hne : ((k : ℕ) : ℝ) ≠ (j : ℕ) := by
      exact_mod_cast fun h ↦ hjk (Fin.ext h).symm
    have h1 : 1 ≤ |((k : ℕ) : ℝ) - (j : ℕ)| := by
      rcases lt_or_gt_of_ne hne with h | h
      · have : ((k : ℕ) : ℝ) + 1 ≤ (j : ℕ) := by exact_mod_cast (show (k : ℕ) + 1 ≤ j by
          exact_mod_cast h)
        rw [abs_sub_comm, abs_of_pos (by linarith)]; linarith
      · have : ((j : ℕ) : ℝ) + 1 ≤ (k : ℕ) := by exact_mod_cast (show (j : ℕ) + 1 ≤ k by
          exact_mod_cast h)
        rw [abs_of_pos (by linarith)]; linarith
    have : c k - c j = (((k : ℕ) : ℝ) - (j : ℕ)) / (N + 3) := by simp only [c]; ring
    rw [this, abs_div, abs_of_pos hN3, hM]
    rw [show 2 * ((N : ℝ) + 3) * (|((k : ℕ) : ℝ) - (j : ℕ)| / (N + 3)) =
      2 * |((k : ℕ) : ℝ) - (j : ℕ)| by field_simp]
    linarith
  have hT : ∀ k, f k ∈ T := by
    intro k
    refine ⟨by fun_prop, ?_, fun x _ ↦ ⟨le_max_left _ _, max_le zero_le_one ?_⟩⟩
    · simp only [f, zero_sub, abs_neg, abs_of_pos (lt_of_lt_of_le (by positivity) (hc0 k))]
      apply max_eq_left
      have := hc0 k
      have : M * c k ≥ 2 := by
        rw [hM]
        calc 2 * ((N : ℝ) + 3) * c k ≥ 2 * ((N : ℝ) + 3) * (1 / (N + 3)) := by gcongr
          _ = 2 := by field_simp
      linarith
    · have : 0 ≤ M * |x - c k| := by rw [hM]; positivity
      linarith
  choose n hn hap using fun k ↦ hN (f k) (hT k)
  obtain ⟨j, k, hjk, heq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun k : Fin (N + 2) ↦ (⟨n k, Nat.lt_succ_of_le (hn k)⟩ : Fin (N + 1))) (by simp)
  have heq' : n j = n k := by simpa using heq
  have hk := hap k (c k) (hcI k)
  have hj := hap j (c k) (hcI k)
  rw [heq'] at hj
  have fk : f k (c k) = 1 := by simp [f]
  have fj : f j (c k) = 0 := by
    simp only [f]; apply max_eq_left; linarith [hfar j k hjk]
  rw [fk] at hk
  rw [fj] at hj
  rw [abs_lt] at hk hj
  linarith [hk.2, hj.1]

theorem scottish_book_159 :
    ¬ ∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ T, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε := by
  rintro ⟨a, ha⟩
  exact not_exists_of_le_half (ε := 1 / 4) (by norm_num) ⟨a, ha (1 / 4) (by norm_num)⟩

/-- The sharp threshold: the constant series `1/2` serves `T` within every `ε > 1/2` (all values
lie in `[0, 1]`), and `not_exists_of_le_half` excludes every `ε ≤ 1/2`. -/
theorem scottish_book_159.variants.threshold (ε : ℝ) :
    (∃ a : ℕ → ℝ, ∃ N : ℕ, ∀ f ∈ T, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) ↔ 1 / 2 < ε := by
  refine ⟨fun h ↦ not_le.1 fun hε ↦ not_exists_of_le_half hε h, fun hε ↦ ?_⟩
  refine ⟨fun _ ↦ 1 / 2, 1, fun f hf ↦ ⟨1, le_rfl, fun x hx ↦ ?_⟩⟩
  obtain ⟨h0, h1⟩ := hf.2.2 x hx
  simp only [Finset.sum_range_one, pow_zero, mul_one]
  exact abs_lt.2 ⟨by linarith, by linarith⟩

/-- The necessity half of Mazur's addendum (`equicontinuousOn_of_exists_powerSeries_partialSums` in
the library): the finitely many partial sums `P₀, …, P_N` are continuous, and every `f ∈ Φ` is
within `ε / 3` of one of them. -/
theorem scottish_book_159.variants.mazur_necessary (Φ : Set (ℝ → ℝ))
    (h : ∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) :
    EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1) :=
  equicontinuousOn_of_exists_powerSeries_partialSums h

/-- Mazur's addendum: a power series with the property of `scottish_book_159` exists for a bounded
family of continuous functions vanishing at `0` if and only if the family is equicontinuous on
`[0, 1]` (`exists_powerSeries_partialSums_iff_equicontinuousOn` in the library: sufficiency from
Arzelà–Ascoli, a Weierstrass approximation in the variable `xᵐ`, and a recursive construction of
one series serving countably many targets). -/
theorem scottish_book_159.variants.mazur (Φ : Set (ℝ → ℝ)) (M : ℝ)
    (hΦ : ∀ f ∈ Φ, ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    (∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) ↔
      EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1) :=
  exists_powerSeries_partialSums_iff_equicontinuousOn hΦ

example : type_of% @scottish_book_159.variants.mazur =
    type_of% @_root_.ScottishBook159.scottish_book_159.variants.mazur := rfl

example : type_of% @scottish_book_159.variants.mazur_necessary =
    type_of% @_root_.ScottishBook159.scottish_book_159.variants.mazur_necessary := rfl

example : type_of% @scottish_book_159 =
    type_of% @_root_.ScottishBook159.scottish_book_159 := rfl

example : type_of% @scottish_book_159.variants.threshold =
    type_of% @_root_.ScottishBook159.scottish_book_159.variants.threshold := rfl

end Funktor.ScottishBook159
