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
# Scottish Book Problem 88 (Mazur)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 88 and the
  second-edition commentary by S. Kwapień (p. 174 of the 2nd ed.).
- S. Kwapień, A. Pełczyński, *The main triangle projection in matrix spaces and its applications*,
  Studia Math. 34 (1970), 43–68 (Zbl 0189.43505); credited with the solution in the commentary.
- P. P. B. Eggermont, Y. J. Leung, *On a factorization problem for convergent sequences and on
  Hankel forms in bounded sequences*, Proc. Amer. Math. Soc. 96 (1986), 269–274.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 88.
- [Pe07] V. V. Peller, *On S. Mazur's problems 8 and 88 from the Scottish Book*, Studia Math. 180
  (2007), 191–198, arXiv:math/0703716 (the negative answer from §5 of Peller, J. Operator Theory 7
  (1982); it credits a 1985 lecture of Kwapień and Pełczyński and Eggermont–Leung).
-/

@[expose] public section

namespace ScottishBook88

/-- Mazur's condition: for every bounded sequence `x`, each inner series `Σₙ a_{m+n} xₙ` converges
and the series `Σₘ |Σₙ a_{m+n} xₙ|` converges (indices from `0`, so `a_{m+n}` is `a_{m+n-1}` of the
original). Requiring (absolute) summability of the inner series is no restriction: already for
`m = 0` and `xₙ = sign aₙ` the book's hypothesis forces `Σ |aₙ| < ∞`. -/
def MazurCondition (a : ℕ → ℝ) : Prop :=
  ∀ x : ℕ → ℝ, (∃ C, ∀ n, |x n| ≤ C) →
    (∀ m, Summable fun n ↦ a (m + n) * x n) ∧
      Summable fun m ↦ |∑' n, a (m + n) * x n|

/--
If for every bounded sequence `(xₙ)` the series `Σₘ |Σₙ a_{m+n-1} xₙ|` converges, does
`Σ n |aₙ|` converge?

No. Kwapień's commentary (2nd ed., p. 174) credits S. Kwapień and A. Pełczyński, Studia Math. 34
(1970); see also Eggermont–Leung (1986) and [Pe07], where the negative answer follows from
Peller's 1982 results on Hankel matrices. Real sequences, as in the book; the complex case is
equivalent in both directions (split `x` and `a` into real and imaginary parts). Banach's remark
on matrices in the entry is `scottish_book_88.variants.banach_remark`.
-/
@[category research solved, question, AMS 40 47]
theorem scottish_book_88 :
    ¬ ∀ a : ℕ → ℝ, MazurCondition a → Summable fun n : ℕ ↦ ((n : ℝ) + 1) * |a n| := by
  sorry

/--
Banach's remark in the entry: there is a matrix `(a_{mn})` such that for every bounded sequence
`(xₙ)` the series `Σₘ |Σₙ a_{mn} xₙ|` converges, while `Σₘ (|a_{m1}| + |a_{m2}| + ⋯)` diverges.

This follows from `scottish_book_88` with the Hankel matrix `a_{mn} = a_{m+n}`, since
`Σₘ Σₙ |a_{m+n}| = Σₖ (k + 1) |aₖ|`.
-/
@[category research solved, AMS 40 47]
theorem scottish_book_88.variants.banach_remark :
    ∃ A : ℕ → ℕ → ℝ,
      (∀ x : ℕ → ℝ, (∃ C, ∀ n, |x n| ≤ C) →
        (∀ m, Summable fun n ↦ A m n * x n) ∧ Summable fun m ↦ |∑' n, A m n * x n|) ∧
      ¬ Summable fun m ↦ ∑' n, |A m n| := by
  sorry

end ScottishBook88
