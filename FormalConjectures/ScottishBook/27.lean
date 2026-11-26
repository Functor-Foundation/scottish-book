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
# Scottish Book Problem 27 (Mazur, Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 27.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 27 and its
  addendum (Mazur, Orlicz, April 4, 1939).
-/

@[expose] public section

open Filter Topology

namespace ScottishBook27

/-- A continuous polynomial on `E`: a finite sum of continuous homogeneous polynomials
`x ↦ pₖ (x, …, x)` with `pₖ` continuous `k`-linear forms. -/
def IsPolynomial {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] (F : E → ℂ) : Prop :=
  ∃ (d : ℕ) (p : ∀ k : Fin (d + 1), ContinuousMultilinearMap ℂ (fun _ : Fin k ↦ E) ℂ),
    ∀ x, F x = ∑ k, p k (fun _ ↦ x)

/--
Let `E` be a complex space of type `(B)` and `F`, `G` complex polynomials on `E`. Suppose there are
`xₙ ∈ E` with `‖xₙ‖ ≤ 1`, `F(xₙ) → 0` and `G(xₙ) → 0`. Is there `x₀` with `F(x₀) = G(x₀) = 0`?

Answered positively in the addendum (Mazur, Orlicz, 1939): if `F` and `G` had no common zero, there
would be polynomials `Φ`, `Ψ` with `F Φ + G Ψ = 1`, which is impossible along `xₙ` (polynomials are
bounded on bounded sets). The status rests on the addendum only.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_27 (E : Type) [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
    (F G : E → ℂ) (hF : IsPolynomial F) (hG : IsPolynomial G)
    (h : ∃ x : ℕ → E, (∀ n, ‖x n‖ ≤ 1) ∧ Tendsto (fun n ↦ F (x n)) atTop (𝓝 0) ∧
      Tendsto (fun n ↦ G (x n)) atTop (𝓝 0)) :
    ∃ x₀, F x₀ = 0 ∧ G x₀ = 0 := by
  sorry

end ScottishBook27
