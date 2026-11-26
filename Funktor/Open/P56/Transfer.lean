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
import Funktor.Open.P56.Differences

/-!
# Scottish Book Problem 56: transfer of bounds on mixed differences

* `AS_vanish`: for a functional of degree `m`, all mixed differences of order `> m` vanish.
* `fwdDiff_iter_AS`: iterating `Δ_z` on a mixed difference gives a mixed difference of higher
  order (with the extra increments equal to `z`).
* `transfer`: if the mixed differences at `0` of all orders `> j` are bounded on small tuples,
  then for every `y` the difference `mixedDiff j h F y - mixedDiff j h F 0` is bounded on small
  tuples `h`.
* `grid_bound`: `|mixedDiff j h F y| ≤ 2 ^ j * C` if `|F| ≤ C` on the `2 ^ j` points
  `y + ∑_{i ∈ S} h i`.
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
theorem AS_congr {n : ℕ} {h h' : ℕ → E} (hh : ∀ i < n, h i = h' i) (F : E → ℝ) (x : E) :
    mixedDiff n h F x = mixedDiff n h' F x := by
  unfold mixedDiff
  refine sum_congr rfl fun S hS ↦ ?_
  congr 3
  exact sum_congr rfl fun i hi ↦ hh i (mem_range.mp (mem_powerset.mp hS hi))

theorem AS_vanish {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) :
    ∀ k, m < k → ∀ (h : ℕ → E) (x : E), mixedDiff k h F x = 0 := by
  intro k hk
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  induction d with
  | zero => exact fun h x ↦ AS_degree hF h x
  | succ d ih =>
    intro h x
    have e : m + (d + 1) + 1 = (m + d + 1) + 1 := by ring
    rw [e, mixedDiff_succ, ih (by omega), ih (by omega), sub_self]

/-- The tuple `h` on indices `< j`, extended by the constant `z`. -/
def extTuple (j : ℕ) (h : ℕ → E) (z : E) : ℕ → E := fun t ↦ if t < j then h t else z

omit [NormedSpace ℝ E] in
theorem fwdDiff_iter_AS (j : ℕ) (h : ℕ → E) (z : E) (F : E → ℝ) (i : ℕ) (x : E) :
    (fwdDiff z)^[i] (mixedDiff j h F) x = mixedDiff (j + i) (extTuple j h z) F x := by
  induction i generalizing x with
  | zero =>
    simp only [Function.iterate_zero, id_eq, add_zero]
    exact AS_congr (fun t ht ↦ by simp [extTuple, ht]) F x
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    change (fwdDiff z)^[i] (mixedDiff j h F) (x + z) - (fwdDiff z)^[i] (mixedDiff j h F) x = _
    rw [ih, ih, ← add_assoc, mixedDiff_succ]
    have : extTuple j h z (j + i) = z := by simp [extTuple]
    rw [this]

theorem transfer (F : E → ℝ) (j : ℕ) {ε M : ℝ} (hε : 0 < ε)
    (hbd : ∀ i, j < i → ∀ h : ℕ → E, (∀ t < i, ‖h t‖ < ε) → |mixedDiff i h F 0| ≤ M) (y : E) :
    ∃ C : ℝ, ∀ h : ℕ → E, (∀ t < j, ‖h t‖ < ε) → |mixedDiff j h F y - mixedDiff j h F 0| ≤ C := by
  obtain ⟨K, hK⟩ := exists_nat_gt (‖y‖ / ε)
  have hKpos : (0 : ℝ) < (K : ℝ) := lt_of_le_of_lt (by positivity) hK
  obtain ⟨z, hz⟩ : ∃ z : E, z = (K : ℝ)⁻¹ • y := ⟨_, rfl⟩
  have hyz : y = K • z := by
    rw [hz, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul, mul_inv_cancel₀ hKpos.ne', one_smul]
  have hznorm : ‖z‖ < ε := by
    rw [hz, norm_smul, norm_inv, Real.norm_of_nonneg hKpos.le, inv_mul_lt_iff₀ hKpos]
    rw [div_lt_iff₀ hε] at hK
    linarith
  refine ⟨∑ i ∈ range K, (K.choose (i + 1) : ℝ) * M, fun h hh ↦ ?_⟩
  have hN := shift_eq_sum_fwdDiff_iter z (mixedDiff j h F) K 0
  rw [zero_add, ← hyz, sum_range_succ'] at hN
  simp only [Function.iterate_zero, id_eq, Nat.choose_zero_right, one_smul] at hN
  rw [hN, add_sub_cancel_right]
  refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun i _ ↦ ?_)
  rw [nsmul_eq_mul, abs_mul, abs_of_nonneg (Nat.cast_nonneg _), fwdDiff_iter_AS]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  refine hbd (j + (i + 1)) (by omega) _ fun t _ ↦ ?_
  unfold extTuple
  split_ifs with ht
  · exact hh t ht
  · exact hznorm

omit [NormedSpace ℝ E] in
theorem grid_bound (j : ℕ) (h : ℕ → E) (F : E → ℝ) (y : E) {C : ℝ}
    (hC : ∀ S ∈ (range j).powerset, |F (y + ∑ i ∈ S, h i)| ≤ C) :
    |mixedDiff j h F y| ≤ 2 ^ j * C := by
  unfold mixedDiff
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have h1 : ∀ S ∈ (range j).powerset,
      |(-1 : ℝ) ^ (S.card + j) * F (y + ∑ i ∈ S, h i)| ≤ C := by
    intro S hS
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]
    exact hC S hS
  have h2 := sum_le_sum h1
  rw [sum_const, card_powerset, card_range, nsmul_eq_mul] at h2
  exact_mod_cast h2

end Funktor.Open.P56
