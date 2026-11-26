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
# Scottish Book Problem 17.1 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 17.1, p. 85
  (Remark), and the Second Edition Commentary by A. Olevskii, p. 86.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 17.1.
- [Za47] Z. Zahorski, *Sur l'ensemble des points singuliers d'une fonction d'une variable réelle
  admettant les dérivées de tous les ordres*, Fund. Math. 34 (1947), 183–245.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

open Set Filter
open scoped ContDiff

namespace ScottishBook17_1

/--
Let `f` be continuous on `[0,1]`. Is there a perfect set `C` and an analytic function `φ` with
`f = φ` on `C`?

Answered negatively by Zahorski [Za47] (Remark in Mauldin 2015, p. 85; the history is in
[DSZ26, §2.1]). We take `φ` real analytic on a neighbourhood of `[0,1]`. The idea of the proof is
Zahorski's, as he described it ([DSZ26, §2.1]): take a smooth function whose Taylor series has
radius of convergence `0` at every point; if it agreed with `φ` on a perfect set, Rolle's theorem
would make all its derivatives equal to those of `φ` at a point of the set. Stronger forms are
`scottish_book_17_1.variants.local` and `scottish_book_17_1.variants.isolated`.
-/
@[category research solved, question, AMS 26]
theorem scottish_book_17_1 :
    ¬ ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ∃ C ⊆ Icc (0 : ℝ) 1, Perfect C ∧ C.Nonempty ∧
      ∃ φ : ℝ → ℝ, AnalyticOnNhd ℝ φ (Icc 0 1) ∧ ∀ x ∈ C, f x = φ x := by
  sorry

/--
The stronger negation in which `φ` is only required to be analytic at the points of `C` (that is,
on a neighbourhood of `C`, not of `[0,1]`). It follows from
`scottish_book_17_1.variants.isolated`.
-/
@[category research solved, AMS 26]
theorem scottish_book_17_1.variants.local :
    ¬ ∀ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) → ∃ C ⊆ Icc (0 : ℝ) 1, Perfect C ∧ C.Nonempty ∧
      ∃ φ : ℝ → ℝ, AnalyticOnNhd ℝ φ C ∧ ∀ x ∈ C, f x = φ x := by
  sorry

/--
Zahorski's form of the answer, as summarized in the zbMATH review of [Za47] (Zbl 0033.25504): there
is a function `f` such that the equation `f(x) = φ(x)` has only isolated solutions for every
analytic `φ`. We state it with `f` smooth on `ℝ` and `φ` arbitrary: no point at which `φ` is
analytic is an accumulation point of the set where `f = φ`. We have not checked in [Za47] on which
domain Zahorski assumes `φ` analytic; this form implies both readings above.
-/
@[category research solved, AMS 26]
theorem scottish_book_17_1.variants.isolated :
    ∃ f : ℝ → ℝ, ContDiff ℝ ∞ f ∧
      ∀ (φ : ℝ → ℝ) (x : ℝ), AnalyticAt ℝ φ x → ¬ AccPt x (𝓟 {y | f y = φ y}) := by
  sorry

end ScottishBook17_1
