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
# Scottish Book Problem 73 (S. Mazur, W. Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 151 (problem) and
  pp. 152–153 (commentary of L. A. Harris, not marked as new in 2015).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 73.
- A. E. Taylor, *Additions to the theory of polynomials in normed linear spaces*, Tôhoku Math. J.
  44 (1938), 302–318 (publishes R. S. Martin's 1932 Caltech thesis argument).
- S. Banach, *Über homogene Polynome in (L²)*, Studia Math. 7 (1938), 36–44.
-/

@[expose] public section

namespace ScottishBook73

/-- The constants `c` such that every symmetric continuous `n`-linear map `F` between real Banach
spaces satisfies `‖F‖ ≤ c · sup_{‖x‖ ≤ 1} ‖F (x, …, x)‖`. -/
def polarizationConstants (n : ℕ) : Set ℝ :=
  {c | ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace Y]
      (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y),
      (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → X), F (v ∘ σ) = F v) →
      ∀ M : ℝ, (∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) → ‖F‖ ≤ c * M}

/--
Let `cₙ` be the smallest number such that for every symmetric `n`-linear operator `F` (from a space
of type `(B)` to such a space)
`sup_{‖xᵢ‖ ≤ 1} ‖F(x₁, …, xₙ)‖ ≤ cₙ sup_{‖x‖ ≤ 1} ‖F(x, …, x)‖` (LA-6832 writes `max`).
Is `cₙ = nⁿ / n!`?

Yes for real spaces (commentary of L. A. Harris): the lower bound `nⁿ / n! ≤ cₙ` is stated in the
problem itself; R. S. Martin proved `cₙ ≤ nⁿ/n!` in his 1932 thesis (his argument was published by
A. E. Taylor in 1938), and Harris cites extremal examples in `ℓ¹` and `L[0, 1]`. The statement
also holds for `n = 0`, where both sides equal `1`.
-/
@[category research solved, question, AMS 46 47]
theorem scottish_book_73 (n : ℕ) :
    IsLeast (polarizationConstants n) ((n : ℝ) ^ n / n.factorial) := by
  sorry

/-- The constants of `polarizationConstants` for real normed spaces, without completeness. -/
def normedPolarizationConstants (n : ℕ) : Set ℝ :=
  {c | ∀ (X Y : Type) [NormedAddCommGroup X] [NormedSpace ℝ X]
      [NormedAddCommGroup Y] [NormedSpace ℝ Y]
      (F : ContinuousMultilinearMap ℝ (fun _ : Fin n ↦ X) Y),
      (∀ (σ : Equiv.Perm (Fin n)) (v : Fin n → X), F (v ∘ σ) = F v) →
      ∀ M : ℝ, (∀ x : X, ‖x‖ ≤ 1 → ‖F (fun _ ↦ x)‖ ≤ M) → ‖F‖ ≤ c * M}

/-- The answer is the same for arbitrary real normed spaces (Harris: "for any real normed linear
spaces"); completeness plays no role. -/
@[category research solved, AMS 46 47]
theorem scottish_book_73.variants.normed (n : ℕ) :
    IsLeast (normedPolarizationConstants n) ((n : ℝ) ^ n / n.factorial) := by
  sorry

end ScottishBook73
