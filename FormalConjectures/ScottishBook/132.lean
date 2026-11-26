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
# Scottish Book Problem 132 (Sierpiński)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 132 and its
  commentary, pp. 235–236.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 132 (February 25,
  1936).
- [Si36] W. Sierpiński, *Sur une fonction universelle de deux variables réelles*, Bull. Int. Acad.
  Polon. Sci. Lett., Cl. Sci. Math. Nat., Sér. A (1936), 8–12.
- [LMSW14] P. B. Larson, A. W. Miller, J. Steprāns, W. A. R. Weiss, *Universal functions*, Fund.
  Math. 227 (2014), 197–245, doi:10.4064/fm227-3-1, arXiv:1204.5197.
-/

@[expose] public section

namespace ScottishBook132

/-- `F` is universal: every function of two real variables is `F (φ x) (φ y)` for some `φ`. -/
def IsUniversal (F : ℝ → ℝ → ℝ) : Prop :=
  ∀ f : ℝ → ℝ → ℝ, ∃ φ : ℝ → ℝ, ∀ x y, f x y = F (φ x) (φ y)

/--
Is there a Baire function `F(x, y)` of two real variables such that for every function `f(x, y)`
there is a function `φ(x)` with `f(x, y) = F(φ(x), φ(y))` for all real `x`, `y`?

The question as asked is independent of ZFC: under the continuum hypothesis Sierpiński constructed
such a function [Si36]; under Martin's axiom there is one of Baire class `2` on the Cantor space
[LMSW14] (the forms `F(φ(x), φ(y))` and `F(h(x), k(y))` are equivalent there); no universal
function is of Baire class `1` [LMSW14]; and it is consistent that there is no universal function
at all, Borel or not [LMSW14]. The main statement is the direction that is provable: under the
continuum hypothesis a Borel universal function exists [Si36]. The consistency of the negative
answer (a forcing argument) and the version under Martin's axiom are not formalized; the question
without the hypothesis is recorded as `variants.unconditional`.
"Baire function" is read as Borel measurable (Baire functions on the plane are exactly the Borel
functions).
-/
@[category research solved, AMS 3 26]
theorem scottish_book_132 :
    Cardinal.aleph.{0} 1 = Cardinal.continuum.{0} →
      ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧ IsUniversal F := by
  sorry

/-- The question of Problem 132 without extra hypotheses: is there a Borel universal function?

This statement is **independent of ZFC**: it holds under the continuum hypothesis (Sierpiński, see
`scottish_book_132`) and fails in some models of ZFC [LMSW14], so its `sorry` cannot be filled
either way. The category records that the problem is settled (by the independence result), not that
this statement is decided in ZFC; the repository has no separate category for independent
statements. -/
@[category research solved, question, AMS 3 26]
theorem scottish_book_132.variants.unconditional :
    ∃ F : ℝ → ℝ → ℝ, Measurable (Function.uncurry F) ∧ IsUniversal F := by
  sorry

end ScottishBook132
