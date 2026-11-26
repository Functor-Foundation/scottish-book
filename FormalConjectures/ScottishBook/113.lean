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
# Scottish Book Problem 113 (Schreier)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 113.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 113.
- Solution (signed R. D. Mauldin) in the 2nd edition, pp. 205–206: for a continuous automorphism the
  conjugating map is a homeomorphism of `ℝ` onto `ℝ`, using [FS55].
- [FS55] N. J. Fine, G. E. Schweigert, *On the group of homeomorphisms of an arc*, Ann. of Math. (2)
  62 (1955), 237–253.
- [Ma64] K. D. Magill, Jr., *Semigroups of continuous functions*, Amer. Math. Monthly 71 (1964),
  984–988, Zbl 0133.16002 (related: for a class of spaces including `ℝ`, the semigroups of
  continuous self-maps are isomorphic only if the spaces are homeomorphic).
- [Ma67] K. D. Magill, Jr., *Automorphisms of the semigroup of all differentiable functions*,
  Glasgow Math. J. 8 (1967), 63–66 (the differentiable analogue).
-/

@[expose] public section

namespace ScottishBook113

/--
Let `C` be the space of continuous real functions of a real variable, with uniform convergence
on bounded intervals, and let `F : C → C` be continuous, bijective, and multiplicative for
composition: `F (f ∘ g) = F f ∘ F g`. Is `F f = h ∘ f ∘ h⁻¹` for a continuous strictly monotone
`h` with `h t → -∞` as `t → -∞` and `h t → +∞` as `t → +∞`?

`C(ℝ, ℝ)` carries the compact-open topology, which is uniform convergence on compact sets.
Read literally (`h` increasing), the answer is no: `F f = (-·) ∘ f ∘ (-·)` satisfies the
hypotheses, and comparing the images of constant maps forces `h = -id`
(`scottish_book_113.variants.literal`). We state the corrected question, with `h` any
homeomorphism of `ℝ` (increasing or decreasing). In this form the answer is yes: this is the
theorem proved in the Solution of the second edition (pp. 205–206, using [FS55]), and continuity
of `F` is not needed (`scottish_book_113.variants.no_continuity`).
-/
@[category research solved, question, AMS 20 54]
theorem scottish_book_113 (F : C(ℝ, ℝ) ≃ C(ℝ, ℝ)) (hF : Continuous F)
    (hcomp : ∀ f g : C(ℝ, ℝ), F (f.comp g) = (F f).comp (F g)) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ f : C(ℝ, ℝ), F f = ((h : C(ℝ, ℝ)).comp f).comp (h.symm : C(ℝ, ℝ)) := by
  sorry

/--
The question as printed (2nd ed., p. 205), with `h` increasing (a continuous strictly monotone
`h` with `h t → ∓∞` as `t → ∓∞` is an increasing homeomorphism of `ℝ`). The answer is no:
conjugation by `x ↦ -x` is a continuous automorphism, and it is conjugation by `h = -id` only.
-/
@[category research solved, AMS 20 54]
theorem scottish_book_113.variants.literal :
    ¬ ∀ F : C(ℝ, ℝ) ≃ C(ℝ, ℝ), Continuous F →
      (∀ f g : C(ℝ, ℝ), F (f.comp g) = (F f).comp (F g)) →
      ∃ h : ℝ ≃ₜ ℝ, StrictMono h ∧
        ∀ f : C(ℝ, ℝ), F f = ((h : C(ℝ, ℝ)).comp f).comp (h.symm : C(ℝ, ℝ)) := by
  sorry

/--
The corrected question without the continuity of `F`: every automorphism of the composition
semigroup `C(ℝ, ℝ)` is conjugation by a homeomorphism of `ℝ`.
-/
@[category research solved, AMS 20 54]
theorem scottish_book_113.variants.no_continuity (F : C(ℝ, ℝ) ≃ C(ℝ, ℝ))
    (hcomp : ∀ f g : C(ℝ, ℝ), F (f.comp g) = (F f).comp (F g)) :
    ∃ h : ℝ ≃ₜ ℝ, ∀ f : C(ℝ, ℝ), F f = ((h : C(ℝ, ℝ)).comp f).comp (h.symm : C(ℝ, ℝ)) := by
  sorry

end ScottishBook113
