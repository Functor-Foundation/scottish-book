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
# Scottish Book Problem 109 (S. Mazur, S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 109 (October 16,
  1935) and the addendum ("An affirmative answer for the first question was found by Docents,
  Dr. S. Kaczmarz and Dr. A. Turowicz. March 1938").
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 195–197 (the problem
  and its addendum; commentary by W. A. Beyer; the second-edition commentary, p. 197, notes that
  the wording is vague and that the original question may have been different).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, arXiv:2603.27867, Problem 109 ("Must there
  always exist, in the set R, a function f such that its indefinite integral does not belong to the
  set R?").
- [KT39] S. Kaczmarz, A. Turowicz, *Sur l'irrationalité des intégrales indéfinies*, Studia Math. 8
  (1939), 129–134.
-/

@[expose] public section

namespace ScottishBook109

/-- `R(f₁, …, fₙ)` on an interval `I`: the functions equal on `I` to `P(f₁, …, fₙ)/Q(f₁, …, fₙ)` for
real polynomials `P`, `Q` with `Q(f₁, …, fₙ)` nonzero on `I`. -/
def RatClosure {n : ℕ} (f : Fin n → ℝ → ℝ) (I : Set ℝ) : Set (ℝ → ℝ) :=
  {g | ∃ P Q : MvPolynomial (Fin n) ℝ, ∀ x ∈ I,
    MvPolynomial.eval (fun i ↦ f i x) Q ≠ 0 ∧
      g x = MvPolynomial.eval (fun i ↦ f i x) P / MvPolynomial.eval (fun i ↦ f i x) Q}

/--
Given `n` functions of a real variable `f₁, …, fₙ`, let `R(f₁, …, fₙ)` be the set of functions
obtained from them by rational operations. Must there always exist in `R` a function whose
indefinite integral does not belong to `R`?

Answered positively by Kaczmarz and Turowicz [KT39] (see the addendum). Interpretation: the `fᵢ`
are arbitrary functions; `R` is taken on a bounded open interval `(a, b)`, with denominators
nonvanishing there; "indefinite integral" is read as an antiderivative on `(a, b)`: some `g ∈ R`
has no antiderivative on `(a, b)` in `R`. The 2015 commentary notes that the wording admits other
readings. The second
question (with `R` also closed under composition) is not stated: we found no published answer.
-/
@[category research solved, question, AMS 12 26]
theorem scottish_book_109 (n : ℕ) (f : Fin n → ℝ → ℝ) (a b : ℝ) (hab : a < b) :
    ∃ g ∈ RatClosure f (Set.Ioo a b), ¬ ∃ G ∈ RatClosure f (Set.Ioo a b),
      ∀ x ∈ Set.Ioo a b, HasDerivAt G (g x) x := by
  sorry

end ScottishBook109
