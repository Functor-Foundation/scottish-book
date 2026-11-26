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
import FormalConjecturesForMathlib.Algebra.Group.MixedDiff

/-!
# Scottish Book Problem 56: finite differences of functionals of degree `m`

* `pure_difference`: for a functional of degree `m`, the `(m + 1)`-st difference with a single
  increment vanishes.
* `AS_degree`: all mixed differences of order `m + 1` vanish (via the library lemma
  `mixedDiff_eq_zero_of_pure`, Fréchet–Đoković, in `FormalConjecturesForMathlib`).
-/

namespace Funktor.Open.P56

open ScottishBook56 Finset

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- The `(m + 1)`-st difference with a single increment of a functional of degree `m` vanishes. -/
theorem pure_difference {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (x h : E) :
    ∑ j ∈ range (m + 2), ((-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ)) *
      F (x + (j : ℝ) • h) = 0 := by
  obtain ⟨a, ha⟩ := hF x h
  obtain ⟨P, hP⟩ : ∃ P : ℕ → ℝ, ∀ k (hk : k < m + 1), P k = a ⟨k, hk⟩ :=
    ⟨fun k ↦ if hk : k < m + 1 then a ⟨k, hk⟩ else 0, fun k hk ↦ by simp [hk]⟩
  have hval : ∀ j : ℕ, F (x + (j : ℝ) • h) = ∑ k ∈ range (m + 1), P k * (j : ℝ) ^ k := by
    intro j
    have h1 := ha (j : ℚ)
    rw [Rat.cast_natCast] at h1
    rw [h1, ← Fin.sum_univ_eq_sum_range (fun k ↦ P k * (j : ℝ) ^ k)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hP i i.2]
  have key : ∑ j ∈ range (m + 2), ((-1 : ℝ) ^ (m + 1 - j) * ((m + 1).choose j : ℝ)) *
      F (x + (j : ℝ) • h) =
      (fwdDiff (1 : ℝ))^[m + 1] (fun r : ℝ ↦ ∑ k ∈ range (m + 1), P k * r ^ k) 0 := by
    rw [fwdDiff_iter_eq_sum_shift]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [hval j]
    simp [zsmul_eq_mul]
  rw [key, fwdDiff_iter_sum_mul_pow_eq_zero]
  rfl

/-- For a functional of degree `m`, all mixed differences of order `m + 1` vanish. -/
theorem AS_degree {F : E → ℝ} {m : ℕ} (hF : IsOfDegree F m) (h : ℕ → E) (x : E) :
    mixedDiff (m + 1) h F x = 0 :=
  mixedDiff_eq_zero_of_pure (fun x k ↦ pure_difference hF x k) h x

end Funktor.Open.P56

#print axioms Funktor.Open.P56.AS_degree
