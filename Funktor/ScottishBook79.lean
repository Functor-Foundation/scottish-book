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
import FormalConjectures.ScottishBook.«79»

/-!
# Scottish Book Problem 79: a non-affine polynomial automorphism of the plane

Proof of `ScottishBook79.scottish_book_79` with `(t, s) ↦ (t, s + t²)`, inverse
`(t, s) ↦ (t, s - t²)` (the addendum's triangular maps). In dimension one the answer is positive
(`variants.one_dimensional`, over any infinite integral domain): if `q ∘ p = X` then
`deg q · deg p = 1`.
-/

open ScottishBook79 MvPolynomial

namespace Funktor.ScottishBook79

/-- Scottish Book Problem 79 (Mazur, Orlicz): the negative answer. -/
theorem scottish_book_79 :
    ¬ ∀ φ ψ Φ Ψ : MvPolynomial (Fin 2) ℝ,
      (∀ t s, ev Φ (ev φ t s) (ev ψ t s) = t ∧ ev Ψ (ev φ t s) (ev ψ t s) = s) →
      (∀ t' s', ev φ (ev Φ t' s') (ev Ψ t' s') = t' ∧ ev ψ (ev Φ t' s') (ev Ψ t' s') = s') →
      ∃ a₁ b₁ c₁ a₂ b₂ c₂ : ℝ, ∀ t s,
        ev φ t s = a₁ * t + b₁ * s + c₁ ∧ ev ψ t s = a₂ * t + b₂ * s + c₂ := by
  intro H
  obtain ⟨a₁, b₁, c₁, a₂, b₂, c₂, h⟩ :=
    H (X 0) (X 1 + X 0 ^ 2) (X 0) (X 1 - X 0 ^ 2)
      (fun t s ↦ by simp [ev]) (fun t s ↦ by simp [ev])
  have h0 := (h 0 0).2
  have h1 := (h 1 0).2
  have h2 := (h (-1) 0).2
  simp [ev] at h0 h1 h2
  linarith

open Polynomial in
/-- Scottish Book Problem 79 in dimension one: the answer is positive (degrees multiply). -/
theorem scottish_book_79.variants.one_dimensional {R : Type*} [CommRing R] [IsDomain R]
    [Infinite R] (p q : Polynomial R) (h : ∀ t, q.eval (p.eval t) = t) :
    ∃ a b : R, a ≠ 0 ∧ ∀ t, p.eval t = a * t + b := by
  have hc : q.comp p = Polynomial.X := Polynomial.funext fun t ↦ by simp [h]
  have hd := congrArg natDegree hc
  rw [natDegree_comp, natDegree_X] at hd
  have hp : p.natDegree = 1 := Nat.eq_one_of_mul_eq_one_left hd
  refine ⟨p.coeff 1, p.coeff 0, ?_, fun t ↦ ?_⟩
  · rw [← hp]
    exact leadingCoeff_ne_zero.mpr (ne_zero_of_natDegree_gt (n := 0) (by omega))
  · rw [eval_eq_sum_range, hp]
    simp [Finset.sum_range_succ]
    ring

end Funktor.ScottishBook79
