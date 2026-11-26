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
# Scottish Book Problem 74 (S. Mazur, W. Orlicz)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 74 (the inequality
  is garbled in the scan).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 153 (problem) and
  pp. 154–156 (commentary of L. A. Harris, not marked as new in 2015: yes, an easy consequence
  of the solution of Problem 73, via polarization and the multinomial theorem).
-/

@[expose] public section

namespace ScottishBook74

/--
Let `W(t₁, …, tₙ) = ∑_{k₁ + ⋯ + kₙ = n} a_{k₁…kₙ} t₁^{k₁} ⋯ tₙ^{kₙ}` be a real homogeneous
polynomial of degree `n` in `n` variables with `|W(t)| ≤ 1` whenever `|t₁| + ⋯ + |tₙ| ≤ 1`. Is
`|a_{k₁…kₙ}| ≤ nⁿ / (k₁! ⋯ kₙ!)`?

Yes (commentary of L. A. Harris, p. 154: from Problem 73, whose constant is `nⁿ / n!`).
-/
@[category research solved, question, AMS 26 46]
theorem scottish_book_74 (n : ℕ) (W : MvPolynomial (Fin n) ℝ) (hW : W.IsHomogeneous n)
    (hb : ∀ t : Fin n → ℝ, ∑ i, |t i| ≤ 1 → |MvPolynomial.eval t W| ≤ 1)
    (k : Fin n →₀ ℕ) :
    |W.coeff k| ≤ (n : ℝ) ^ n / ∏ i, ((k i).factorial : ℝ) := by
  sorry

/-- The bound is sharp for the monomial `t₁ ⋯ tₙ` (`k = (1, …, 1)`): `W = nⁿ t₁ ⋯ tₙ` satisfies the
hypothesis by the AM-GM inequality and has coefficient `nⁿ = nⁿ / (1! ⋯ 1!)`. Via formula (3) of
Harris's commentary (p. 154) this is equivalent to the lower bound `nⁿ / n! ≤ cₙ` of Problem 73
(stated in the problem; extremal `ℓ¹` examples cited on p. 152). By the improved estimate (5) of
the commentary (p. 155), `k = (1, …, 1)` is the only exponent at which the bound is sharp. -/
@[category research solved, AMS 26 46]
theorem scottish_book_74.variants.sharp (n : ℕ) (k : Fin n →₀ ℕ) (hk : ∀ i, k i = 1) :
    ∃ W : MvPolynomial (Fin n) ℝ, W.IsHomogeneous n ∧
      (∀ t : Fin n → ℝ, ∑ i, |t i| ≤ 1 → |MvPolynomial.eval t W| ≤ 1) ∧
      |W.coeff k| = (n : ℝ) ^ n / ∏ i, ((k i).factorial : ℝ) := by
  sorry

end ScottishBook74
