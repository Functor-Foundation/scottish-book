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
# Scottish Book Problem 75 (S. Mazur)

*References:*
- [Mau15] R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 75, p. 156
  (the entry and Mazur's addendum; there is no commentary).
- [Ul77] S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 75 and the
  addendum ("From the solution of Problem 55, it follows that the theorem is true in the case of a
  Euclidean space. (Mazur)"). The Euclidean solution of Problem 55 is Auerbach's (addendum to
  Problem 55, Studia Math. 5).
- [Pe97] V. Pestov, *Two 1935 questions of Mazur about polynomials in Banach spaces: a
  counter-example*, Research Report RP-97-223, Victoria University of Wellington (1997),
  arXiv:funct-an/9705002.
-/

@[expose] public section

namespace ScottishBook75

/-- Evaluation of a polynomial on `ℝⁿ` at a point of Euclidean space. -/
noncomputable def ev {n : ℕ} (W : MvPolynomial (Fin n) ℝ) (x : EuclideanSpace ℝ (Fin n)) : ℝ :=
  MvPolynomial.eval (fun i ↦ x i) W

/--
In the Euclidean `n`-space (or a Banach space) a polynomial `W(x)` and a number `α ≠ 0` are given.
If `W` is bounded in an `ε`-neighbourhood of a set `R`, is it bounded in a `δ`-neighbourhood of
`αR = {αx : x ∈ R}`?

Positive in Euclidean spaces (Mazur's addendum: it follows from Auerbach's solution of Problem 55),
which we state. Negative in Banach spaces: Pestov's continuous polynomial of degree 2 on `ℓ²` [Pe97]
is bounded near a set `R` and unbounded on `R/2` (`variants.banach`); our elementary example works
for every `α ∉ {0, 1}` (`variants.banach_every_alpha`).
-/
@[category research solved, question, AMS 12 46]
theorem scottish_book_75 (n : ℕ) (W : MvPolynomial (Fin n) ℝ) (R : Set (EuclideanSpace ℝ (Fin n)))
    (α ε : ℝ) (hα : α ≠ 0) (hε : 0 < ε) (hW : Bornology.IsBounded (ev W '' Metric.thickening ε R)) :
    ∃ δ > 0, Bornology.IsBounded (ev W '' Metric.thickening δ ((fun x ↦ α • x) '' R)) := by
  sorry

/-- Variant: in Euclidean space the answer holds for every `δ`, not only for some `δ > 0` (the
problem does not say which `δ` is meant), and also for `α = 0`. By Problem 55, `W` factors through
an affine map that is bounded on `R`, hence on every neighbourhood of `αR`. -/
@[category research solved, AMS 12 46]
theorem scottish_book_75.variants.forall_delta (n : ℕ) (W : MvPolynomial (Fin n) ℝ)
    (R : Set (EuclideanSpace ℝ (Fin n))) (α ε : ℝ) (hε : 0 < ε)
    (hW : Bornology.IsBounded (ev W '' Metric.thickening ε R)) (δ : ℝ) :
    Bornology.IsBounded (ev W '' Metric.thickening δ ((fun x ↦ α • x) '' R)) := by
  sorry

/-- `ℓ²`, the real Hilbert space of square-summable sequences. -/
abbrev L2 : Type := lp (fun _ : ℕ ↦ ℝ) 2

/-- The question in a Banach space is negative: Pestov [Pe97] gives a continuous polynomial of
degree 2 on `ℓ²`, here written as `W(x) = B(x, x) + L(x) + c`, bounded in a neighbourhood of a set
`R` and unbounded on `R/2`. (Our proof uses its own elementary example, not Pestov's.) The linear
part matters, see `variants.homogeneous`. -/
@[category research solved, AMS 46]
theorem scottish_book_75.variants.banach :
    ¬ ∀ (B : L2 →L[ℝ] L2 →L[ℝ] ℝ) (L : L2 →L[ℝ] ℝ) (c : ℝ) (R : Set L2) (α ε : ℝ), α ≠ 0 → 0 < ε →
      Bornology.IsBounded ((fun x ↦ B x x + L x + c) '' Metric.thickening ε R) →
      ∃ δ > 0, Bornology.IsBounded
        ((fun x ↦ B x x + L x + c) '' Metric.thickening δ ((fun x ↦ α • x) '' R)) := by
  sorry

/-- Variant: one counterexample works for every `α ∉ {0, 1}`: a continuous polynomial of degree 2 on
`ℓ²`, bounded in a neighbourhood of a set `R` and unbounded already on `αR` (so on every
neighbourhood of `αR`). This all-`α` form is our observation; [Pe97] states the case `α = 1/2`. For
`α = 1` (take `δ = ε`) and `α = 0` (`W` is bounded on balls) the answer is trivially positive. -/
@[category research solved, AMS 46]
theorem scottish_book_75.variants.banach_every_alpha :
    ∃ (B : L2 →L[ℝ] L2 →L[ℝ] ℝ) (L : L2 →L[ℝ] ℝ) (c : ℝ) (R : Set L2) (ε : ℝ), 0 < ε ∧
      Bornology.IsBounded ((fun x ↦ B x x + L x + c) '' Metric.thickening ε R) ∧
      ∀ α : ℝ, α ≠ 0 → α ≠ 1 →
        ¬ Bornology.IsBounded ((fun x ↦ B x x + L x + c) '' ((fun x ↦ α • x) '' R)) := by
  sorry

/-- Variant: for a homogeneous function of degree `k`, `f(cx) = cᵏ f(x)` (for instance a homogeneous
polynomial such as `W(x) = B(x, x)`), the answer is positive in every real normed space, with
`δ = |α| ε`: `f(αx) = αᵏ f(x)` and the `|α| ε`-neighbourhood of `αR` is `α` times the
`ε`-neighbourhood of `R`. So the example in `variants.banach` needs both a quadratic and a linear
part (a constant does not matter, and for `L(x) + c` alone the answer is also positive). -/
@[category textbook, AMS 46]
theorem scottish_book_75.variants.homogeneous {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f : E → ℝ) (k : ℕ) (hf : ∀ (c : ℝ) (x : E), f (c • x) = c ^ k * f x)
    (R : Set E) (α ε : ℝ) (hα : α ≠ 0) (hε : 0 < ε)
    (hW : Bornology.IsBounded (f '' Metric.thickening ε R)) :
    ∃ δ > 0, Bornology.IsBounded (f '' Metric.thickening δ ((fun x ↦ α • x) '' R)) := by
  sorry

end ScottishBook75
