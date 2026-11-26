/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 92 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 92 and its
  addendum, p. 176.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 92 and its
  addendum (Mazur, August 10, 1935).
-/

@[expose] public section

open Filter Topology

namespace ScottishBook92

/-- The weighted means `(ε₁ s₁ + ⋯ + εₙ sₙ)/(ε₁ + ⋯ + εₙ)`. -/
noncomputable def wmean (ε s : ℕ → ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ Finset.range (n + 1), ε k * s k) / ∑ k ∈ Finset.range (n + 1), ε k

/-- Admissible weights with condition (4b): positive, nonincreasing, with divergent sum. -/
def IsAdmissible (ε : ℕ → ℝ) : Prop :=
  (∀ n, 0 < ε n) ∧ Antitone ε ∧ ¬ Summable ε

/--
For a bounded sequence `(sₙ)`, can two weight sequences `(εₙ)`, `(εₙ')` satisfying (1) `εₙ > 0`,
(2) `Σ εₙ = ∞`, (3) convergence of the weighted means, and (4b) monotonicity (nonincreasing), give
different limits?

Yes (addendum, Mazur): there are such weights and a sequence of `0`s and `1`s for which both limits
exist and differ. The version with fully monotonic weights (4a) and the first question of the problem
are not stated here.
-/
@[category research solved, question, AMS 40]
theorem scottish_book_92 :
    ∃ (s ε ε' : ℕ → ℝ) (L L' : ℝ), (∀ n, s n = 0 ∨ s n = 1) ∧ IsAdmissible ε ∧ IsAdmissible ε' ∧
      Tendsto (wmean ε s) atTop (𝓝 L) ∧ Tendsto (wmean ε' s) atTop (𝓝 L') ∧ L ≠ L' := by
  sorry

end ScottishBook92
