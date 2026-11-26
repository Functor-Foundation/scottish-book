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
# Scottish Book Problem 162 (Steinhaus)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 162.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 162 and its
  addendum.
- [MO40] S. Mazur, W. Orlicz, *Sur quelques propriétés de fonctions périodiques et
  presque-périodiques*, Studia Math. 9 (1940), 1–16 (Théorème 1, p. 5; the second question on
  pp. 13–14), as cited in the Second Edition Remark.
-/

@[expose] public section

open MeasureTheory Filter Set

namespace ScottishBook162

/--
Let `f` be measurable, `1`-periodic, with values `±1`. Do we have, almost everywhere,
`limsup f(nx) = +1` and `liminf f(nx) = -1`?

Read literally the answer is no (`f = 1` is a counterexample), so we add the hypothesis that both
values are taken on sets of positive measure. In this form the answer is yes: by the addendum
(M. Eidelheit, October 16, 1937), a more general theorem of Banach holds: for a measurable
`1`-periodic `f`, almost everywhere `limsup f(nx)` and `liminf f(nx)` are the essential supremum
and infimum of `f`; it was published in a more general form in [MO40, Théorème 1], without
Banach's name. For `±1`-valued `f`, "`f(nx) = 1` for infinitely many `n`" is the same as
`limsup f(nx) = 1`; the `limsup` form is `scottish_book_162.variants.limsup`. The source says
Lebesgue measurable; we use Borel measurability, which changes `f` only on a null set (Banach's
theorem for Lebesgue measurable `f` is `scottish_book_162.variants.banach_lebesgue`). The second
question of the entry is `scottish_book_162.variants.general`.
-/
@[category research solved, question, AMS 28 37]
theorem scottish_book_162 (f : ℝ → ℝ) (hf : Measurable f) (hper : Function.Periodic f 1)
    (hval : ∀ x, f x = 1 ∨ f x = -1)
    (hpos : 0 < volume {x ∈ Icc (0 : ℝ) 1 | f x = 1})
    (hneg : 0 < volume {x ∈ Icc (0 : ℝ) 1 | f x = -1}) :
    ∀ᵐ x, (∃ᶠ n : ℕ in atTop, f (n * x) = 1) ∧ (∃ᶠ n : ℕ in atTop, f (n * x) = -1) := by
  sorry

/--
The question in its `limsup` / `liminf` form, with the same added hypothesis as the main statement.
-/
@[category research solved, AMS 28 37]
theorem scottish_book_162.variants.limsup (f : ℝ → ℝ) (hf : Measurable f)
    (hper : Function.Periodic f 1) (hval : ∀ x, f x = 1 ∨ f x = -1)
    (hpos : 0 < volume {x ∈ Icc (0 : ℝ) 1 | f x = 1})
    (hneg : 0 < volume {x ∈ Icc (0 : ℝ) 1 | f x = -1}) :
    ∀ᵐ x, limsup (fun n : ℕ ↦ f (n * x)) atTop = 1 ∧
      liminf (fun n : ℕ ↦ f (n * x)) atTop = -1 := by
  sorry

/--
Banach's theorem from the addendum (M. Eidelheit, October 16, 1937; 2nd ed., p. 259): for an
arbitrary measurable (Borel, see the main statement) `1`-periodic `f`, almost everywhere
`limsup f(nx)` equals the essential upper bound of `f` on `[0, 1]` and `liminf f(nx)` equals its
essential lower bound. Nothing is assumed
about boundedness, so these bounds may be `±∞`, and we compute in `EReal`. The Second Edition
Remark (p. 259) notes that the theorem was published in a more general form in [MO40, Théorème 1].
For `±1`-valued `f` taking both values on sets of positive measure it gives `variants.limsup`, from
which the main statement follows.
-/
@[category research solved, AMS 28 37]
theorem scottish_book_162.variants.banach (f : ℝ → ℝ) (hf : Measurable f)
    (hper : Function.Periodic f 1) :
    ∀ᵐ x : ℝ, Filter.limsup (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essSup (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) ∧
      Filter.liminf (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essInf (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) := by
  sorry

/--
Banach's theorem from the addendum for `f` measurable (L), as in the problem: here
`NullMeasurable f volume`, i.e. preimages of Borel sets are Lebesgue measurable. Otherwise the same
as `variants.banach`.
-/
@[category research solved, AMS 28 37]
theorem scottish_book_162.variants.banach_lebesgue (f : ℝ → ℝ) (hf : NullMeasurable f volume)
    (hper : Function.Periodic f 1) :
    ∀ᵐ x : ℝ, Filter.limsup (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essSup (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) ∧
      Filter.liminf (fun n : ℕ ↦ ((f (n * x) : ℝ) : EReal)) atTop =
        essInf (fun y : ℝ ↦ ((f y : ℝ) : EReal)) (volume.restrict (Icc 0 1)) := by
  sorry

/--
The second question of the entry: if the `f n` are measurable, uniformly bounded, and `f n` has
period `1 / n`, is `limsup f n x` constant almost everywhere, and is `liminf f n x` constant almost
everywhere?

Status: the Second Edition Remark (2nd ed., p. 259) says that [MO40, pp. 13–14] gives an
equivalent formulation and a partial answer. We have not searched the later literature, so the
status after 2015 is not established.
-/
@[category research open, AMS 28]
theorem scottish_book_162.variants.general :
    ∀ f : ℕ → ℝ → ℝ, (∀ n, Measurable (f n)) → (∃ C : ℝ, ∀ (n : ℕ) (x : ℝ), |f n x| ≤ C) →
      (∀ n : ℕ, 1 ≤ n → Function.Periodic (f n) (1 / (n : ℝ))) →
      (∃ c : ℝ, ∀ᵐ x : ℝ, Filter.limsup (fun n : ℕ ↦ f n x) atTop = c) ∧
        (∃ c : ℝ, ∀ᵐ x : ℝ, Filter.liminf (fun n : ℕ ↦ f n x) atTop = c) := by
  sorry

end ScottishBook162
