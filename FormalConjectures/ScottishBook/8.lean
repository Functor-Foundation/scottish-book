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
# Scottish Book Problem 8 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 8, commentary by
  S. Kwapień.
- [EL86] P. P. B. Eggermont, Y. J. Leung, *On a factorization problem for convergent sequences and
  on Hankel forms in bounded sequences*, Proc. Amer. Math. Soc. 96 (1986), 269–274.
- [Pe82] V. V. Peller, *Estimates of functions of power bounded operators on Hilbert spaces*,
  J. Operator Theory 7 (1982).
- [Pe07] V. V. Peller, *On S. Mazur's problems 8 and 88 from the Scottish Book*, Studia Math. 180
  (2007), 191–198, [arXiv:math/0703716](https://arxiv.org/abs/math/0703716).
- [LR09] C. Lennard, D. Radelet, *The Mazur product map on Hardy-type sequence spaces*,
  J. Math. Anal. Appl. 350 (2009), 384–392.
-/

@[expose] public section

open Filter Topology Finset

namespace ScottishBook8

/--
(a) Is every series summable by the first (Cesàro) mean a Cauchy product of two convergent series?
(Prize: five small beers.)

Answered negatively. According to the commentary, the solution was found in 1984, independently by
Eggermont and Leung [EL86] and by Kwapień and Pełczyński (a lecture of 1985); the problem reduces to
one on Hankel matrices, Peller's results of 1982 [Pe82] contain the answer, and [Pe07] derives it
from them; another solution is in [LR09]. We state form (a): `c` is Cesàro summable when the
averages of its partial sums converge; `a`, `b` are convergent series. The problem does not name
the field; we state it for real sequences (a real counterexample does not formally exclude complex
factors; the variant `scottish_book_8.variants.complex_factors` excludes them, and
`scottish_book_8.variants.complex` states the question for complex series). The equivalent form
(b) is the variant `scottish_book_8.variants.b`.
-/
@[category research solved, question, AMS 40]
theorem scottish_book_8 :
    ¬ ∀ c : ℕ → ℝ,
      (∃ s, Tendsto (fun N : ℕ ↦ (∑ M ∈ range N, ∑ n ∈ range (M + 1), c n) / N) atTop (𝓝 s)) →
      ∃ a b : ℕ → ℝ, (∃ A, Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 A)) ∧
        (∃ B, Tendsto (fun N ↦ ∑ n ∈ range N, b n) atTop (𝓝 B)) ∧
        ∀ n, c n = ∑ k ∈ range (n + 1), a k * b (n - k) := by
  sorry

/--
(b) Can one find, for every convergent sequence `z`, two convergent sequences `x`, `y` with
`z_n = (x_1 y_n + x_2 y_{n-1} + ⋯ + x_n y_1) / n`? (Given in the entry as equivalent to (a).)

Answered negatively, as (a). Indices start at `0` here, so the `n`-th term is the average of
`n + 1` products.
-/
@[category research solved, question, AMS 40]
theorem scottish_book_8.variants.b :
    ¬ ∀ z : ℕ → ℝ, (∃ L, Tendsto z atTop (𝓝 L)) →
      ∃ x y : ℕ → ℝ, (∃ X, Tendsto x atTop (𝓝 X)) ∧ (∃ Y, Tendsto y atTop (𝓝 Y)) ∧
        ∀ n, z n = (∑ k ∈ range (n + 1), x k * y (n - k)) / (n + 1) := by
  sorry

/--
Form (a) for complex sequences: is every Cesàro summable complex series a Cauchy product of two
convergent complex series? Answered negatively, as (a). Neither this variant nor the real statement
`scottish_book_8` implies the other; both follow from `scottish_book_8.variants.complex_factors`.
-/
@[category research solved, question, AMS 40]
theorem scottish_book_8.variants.complex :
    ¬ ∀ c : ℕ → ℂ,
      (∃ s, Tendsto (fun N : ℕ ↦ (∑ M ∈ range N, ∑ n ∈ range (M + 1), c n) / N) atTop (𝓝 s)) →
      ∃ a b : ℕ → ℂ, (∃ A, Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 A)) ∧
        (∃ B, Tendsto (fun N ↦ ∑ n ∈ range N, b n) atTop (𝓝 B)) ∧
        ∀ n, c n = ∑ k ∈ range (n + 1), a k * b (n - k) := by
  sorry

/--
Form (a) with a real series and complex factors: some Cesàro summable real series is not a Cauchy
product of two convergent complex series. This is the strongest of the three forms: it implies
`scottish_book_8` (real factors are complex factors) and `scottish_book_8.variants.complex` (a
real series is a complex one).
-/
@[category research solved, question, AMS 40]
theorem scottish_book_8.variants.complex_factors :
    ¬ ∀ c : ℕ → ℝ,
      (∃ s, Tendsto (fun N : ℕ ↦ (∑ M ∈ range N, ∑ n ∈ range (M + 1), c n) / N) atTop (𝓝 s)) →
      ∃ a b : ℕ → ℂ, (∃ A, Tendsto (fun N ↦ ∑ n ∈ range N, a n) atTop (𝓝 A)) ∧
        (∃ B, Tendsto (fun N ↦ ∑ n ∈ range N, b n) atTop (𝓝 B)) ∧
        ∀ n, (c n : ℂ) = ∑ k ∈ range (n + 1), a k * b (n - k) := by
  sorry

end ScottishBook8
