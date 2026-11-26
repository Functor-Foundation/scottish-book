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
# Scottish Book Problem 39 (Auerbach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 39 (p. 112),
  addendum and commentary by W. A. Beyer and R. D. Mauldin (p. 113).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 39 and its
  addendum.
- [Le07] H. Lebesgue, *Sur les transformations ponctuelles transformant les plans en plans qu'on
  peut définir par des procédés analytiques*, Atti Accad. Sci. Torino 42 (1907), 532–539.
- [St10] E. Steinitz, *Algebraische Theorie der Körper*, J. Reine Angew. Math. 137 (1910),
  167–309.
- [Ka27] E. Kamke, *Zur Definition der affinen Abbildung*, Jahresber. Dtsch. Math.-Ver. 36 (1927),
  145–156.
-/

@[expose] public section

namespace ScottishBook39

/--
An absolute value on the reals: `φ(x) > 0` for `x ≠ 0`, `φ(x + y) ≤ φ(x) + φ(y)`,
`φ(xy) = φ(x) φ(y)`. The continuous ones are `|x|^α` with `0 < α ≤ 1`. Do there exist
discontinuous ones?

Answered affirmatively (addendum, Mazur, April 10, 1937): take `|f(x)|` for a discontinuous
additive and multiplicative map `f` of `ℂ` (the addendum credits Lebesgue [Le07]; discontinuous
automorphisms of `ℂ` exist by Steinitz [St10]; see Kamke [Ka27]).

Read literally, the question has a trivial positive answer. Condition (1) reads `φ(x) ≥ 0`,
`φ(x) ≢ 0, 1` (the symbol is garbled in both LA-6832 and the 2015 text); read as "not identically
`0` and not identically `1`", it excludes exactly the two degenerate solutions of (2) and (3), so
(1)–(3) say precisely that `φ` is an `AbsoluteValue ℝ ℝ`, and the trivial absolute value (`0` at
`0`, `1` elsewhere) qualifies and is discontinuous at `0`. If `≢ 0, 1` is read as "not only the
values `0` and `1`", the question is `variants.nontrivial`, which Mazur's example answers.
-/
@[category research solved, question, AMS 12 26]
theorem scottish_book_39 : ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ := by
  sorry

/-- The classification of the continuous absolute values on `ℝ` stated in the problem. -/
@[category research solved, AMS 12 26]
theorem scottish_book_39.variants.continuous (φ : AbsoluteValue ℝ ℝ) (hφ : Continuous φ) :
    ∃ α : ℝ, 0 < α ∧ α ≤ 1 ∧ ∀ x, φ x = |x| ^ α := by
  sorry

/-- A discontinuous absolute value on `ℝ` taking a value other than `0` and `1`, as in
Mazur's addendum (`|f(x)|` for a discontinuous automorphism `f` of `ℂ`). -/
@[category research solved, AMS 12 26]
theorem scottish_book_39.variants.nontrivial :
    ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ ∧ ∃ x, φ x ≠ 0 ∧ φ x ≠ 1 := by
  sorry

/-- Mazur's addendum (p. 113) in general: for *every* discontinuous additive and multiplicative
map `f` of `ℂ`, the function `x ↦ |f(x)|` on the reals satisfies (1)–(3) and is discontinuous
(the commentary by Beyer and Mauldin gives the argument for automorphisms of `ℂ`). A nonzero
additive and multiplicative map sends `1` to `1`, and the zero map is continuous, so these maps
are exactly the discontinuous ring homomorphisms `ℂ →+* ℂ`. -/
@[category research solved, AMS 12 26]
theorem scottish_book_39.variants.of_ringHom (f : ℂ →+* ℂ) (hf : ¬ Continuous f) :
    ∃ φ : AbsoluteValue ℝ ℝ, (∀ x : ℝ, φ x = ‖f x‖) ∧ ¬ Continuous φ := by
  sorry

/-- A discontinuous *non-archimedean* absolute value on `ℝ`, small at `2`. Every continuous
absolute value is `|x| ^ α` with `α > 0` (`variants.continuous`), so it is archimedean and exceeds
`1` at `2`. One example is `x ↦ ‖e x‖` for a field isomorphism `e` of `ℂ` onto the algebraic
closure of `ℚ_[2]` (then `φ 2 = 1 / 2`); `e` exists since both fields are algebraically closed of
characteristic zero and of cardinality continuum, hence of the same transcendence degree over `ℚ`
[St10]. -/
@[category textbook, AMS 12 26]
theorem scottish_book_39.variants.nonarchimedean :
    ∃ φ : AbsoluteValue ℝ ℝ, ¬ Continuous φ ∧ IsNonarchimedean φ ∧ φ 2 < 1 := by
  sorry

end ScottishBook39
