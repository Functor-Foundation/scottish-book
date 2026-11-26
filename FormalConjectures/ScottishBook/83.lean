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
# Scottish Book Problem 83 (Auerbach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 83, p. 164 (no
  commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 83 and its
  addendum (Marcinkiewicz).
-/

@[expose] public section

open Filter Topology Set

namespace ScottishBook83

/--
Suppose a continuous function `f` satisfies at every point
`limsup_{h → 0} |f(x + h) - f(x)| / |h|^α < M` for constants `M` and `0 < α < 1`. Does `f`
satisfy a Hölder condition?

Answered negatively by Marcinkiewicz (signed addendum): a function made of triangles of height
`1/n` over intervals `(1/n - xₙ, 1/n + xₙ)`; the addendum leaves `xₙ` unspecified, and to defeat
every exponent `xₙ` has to decay faster than any power of `1/n`. We state the strong negative
form: no Hölder condition with any exponent on `[0, 1]` (in particular not with exponent `α`).
The pointwise hypothesis is written with an eventual bound, which is equivalent to the `limsup`
form up to the choice of `M`. The easy positive part of the original (a Hölder condition with
exponent `α` and constant `M` on each interval of a dense family) is `variants.dense_intervals`.
-/
@[category research solved, question, AMS 26]
theorem scottish_book_83 :
    ¬ ∀ (f : ℝ → ℝ) (M α : ℝ), 0 < α → α < 1 → Continuous f →
      (∀ x, ∀ᶠ h in 𝓝[≠] 0, |f (x + h) - f x| ≤ M * |h| ^ α) →
      ∃ β : ℝ, 0 < β ∧ ∃ C, ∀ x ∈ Icc (0 : ℝ) 1, ∀ y ∈ Icc (0 : ℝ) 1,
        |f x - f y| ≤ C * |x - y| ^ β := by
  sorry

/--
The easy positive part noted in the problem: under the pointwise hypothesis (with constant `M`
and any exponent `α`), every nondegenerate interval `[a, b]` contains a nondegenerate interval
`[c, d]` on which `f` satisfies the Hölder condition with the same exponent `α` and the same
constant `M`. (Baire category: the sets where the bound holds for all `0 < |h| ≤ 1/(n+1)` are
closed and cover the line.)
-/
@[category textbook, AMS 26 54]
theorem scottish_book_83.variants.dense_intervals (f : ℝ → ℝ) (M α : ℝ) (hf : Continuous f)
    (hM : ∀ x, ∀ᶠ h in 𝓝[≠] 0, |f (x + h) - f x| ≤ M * |h| ^ α) (a b : ℝ) (hab : a < b) :
    ∃ c d, a ≤ c ∧ c < d ∧ d ≤ b ∧
      ∀ x ∈ Icc c d, ∀ y ∈ Icc c d, |f x - f y| ≤ M * |x - y| ^ α := by
  sorry

end ScottishBook83
