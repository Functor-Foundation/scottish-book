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
# Scottish Book Problem 6 (S. Mazur, W. Orlicz)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 6.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 57–59 (second-edition
  commentary by S. Kwapień, with the terminology of Mazur's paper on Toeplitz summation methods,
  Studia Math. 2).
-/

@[expose] public section

namespace ScottishBook6

open Filter Topology

/-- A matrix `T = (tₙₘ)` is row-finite: each row has finitely many nonzero entries. -/
def RowFinite (T : ℕ → ℕ → ℝ) : Prop := ∀ n, {m | T n m ≠ 0}.Finite

/-- The sequence `T x`, `(T x)ₙ = ∑ₘ tₙₘ xₘ` (a finite sum for row-finite `T`). -/
noncomputable def apply (T : ℕ → ℕ → ℝ) (x : ℕ → ℝ) : ℕ → ℝ := fun n ↦ ∑ᶠ m, T n m * x m

/-- The summability field of `T`: the sequences `x` with `T x` convergent. -/
def field (T : ℕ → ℕ → ℝ) : Set (ℕ → ℝ) := {x | ∃ L, Tendsto (apply T x) atTop (𝓝 L)}

/-- A normal matrix: lower triangular with nonzero diagonal. -/
def IsNormal (D : ℕ → ℕ → ℝ) : Prop := (∀ n m, n < m → D n m = 0) ∧ ∀ n, D n n ≠ 0

/--
Is every row-finite matrix that is invertible (acts bijectively on all real sequences) equivalent
to a normal matrix, i.e. does it have the same summability field as some normal matrix?

In Mazur's terminology a row-finite matrix is a Toeplitz matrix (not the modern meaning), and two
matrices are equivalent when they transform the same sequences into convergent ones (have the
same summability field). The answer is negative
(Kwapień's commentary in the 2015 edition).
-/
@[category research solved, question, AMS 40 46]
theorem scottish_book_6 :
    ¬ ∀ T : ℕ → ℕ → ℝ, RowFinite T → Function.Bijective (apply T) →
      ∃ D : ℕ → ℕ → ℝ, IsNormal D ∧ field D = field T := by
  sorry

end ScottishBook6
