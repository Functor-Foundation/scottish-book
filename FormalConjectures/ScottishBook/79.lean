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
# Scottish Book Problem 79 (S. Mazur, W. Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 79, p. 159 (no
  commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 79 and the
  (unsigned, undated) addendum
  "Ad 79. Trivial. In the Euclidean space: y₁ = x₁ + k, y₂ = x₂ + φ₂(x₁), y₃ = x₃ + φ₃(x₁, x₂), …
  where k is an arbitrary constant and φ₂, …, φₙ are arbitrary polynomials in their variables".
-/

@[expose] public section

namespace ScottishBook79

open MvPolynomial

/-- Evaluation of a polynomial in two variables at `(t, s)`. -/
noncomputable def ev (P : MvPolynomial (Fin 2) ℝ) (t s : ℝ) : ℝ := eval ![t, s] P

/--
A polynomial `y = U(x)` maps a Banach space `X` one-to-one onto a Banach space `Y`, and the inverse
`x = U⁻¹(y)` is also a polynomial. Is `U` of the first degree? Not decided even when `X` and `Y` are
the Euclidean plane: if `t' = φ(t, s)`, `s' = ψ(t, s)` is a one-to-one polynomial map of the plane
onto itself whose inverse `t = Φ(t', s')`, `s = Ψ(t', s')` is polynomial, is the map affine?

Negative (the unsigned, undated addendum in the Book calls it trivial): triangular maps such as
`(t, s) ↦ (t, s + t²)`. We state the plane case, which already answers the general question
(`X = Y = ℝ²`). The original also asks for `a₁ b₂ - a₂ b₁ ≠ 0` in the affine form; we omit it,
which does not change the meaning, since an affine map with a two-sided inverse has nonzero
determinant (and omitting it only strengthens the negation).
-/
@[category research solved, question, AMS 14 46]
theorem scottish_book_79 :
    ¬ ∀ φ ψ Φ Ψ : MvPolynomial (Fin 2) ℝ,
      (∀ t s, ev Φ (ev φ t s) (ev ψ t s) = t ∧ ev Ψ (ev φ t s) (ev ψ t s) = s) →
      (∀ t' s', ev φ (ev Φ t' s') (ev Ψ t' s') = t' ∧ ev ψ (ev Φ t' s') (ev Ψ t' s') = s') →
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ, ∀ t s,
        ev φ t s = a₁ * t + b₁ * s + c₁ ∧ ev ψ t s = a₂ * t + b₂ * s + c₂ := by
  sorry

/--
In dimension one the answer is positive: a polynomial `p` over an infinite integral domain (for
example `ℝ`) that has a polynomial left inverse `q` (`q (p t) = t` for all `t`) is affine with
nonzero slope, since the degrees of `q ∘ p = X` multiply to `1`. So the plane is the smallest
Euclidean space with a non-affine example.
-/
@[category textbook, AMS 12 14]
theorem scottish_book_79.variants.one_dimensional {R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] (p q : Polynomial R) (h : ∀ t, q.eval (p.eval t) = t) :
    ∃ a b : R, a ≠ 0 ∧ ∀ t, p.eval t = a * t + b := by
  sorry

end ScottishBook79
