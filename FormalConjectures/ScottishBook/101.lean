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
# Scottish Book Problem 101 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 101, p. 186
  (solution by A. Ehrenfeucht, with a note relaying Ulam that C. Chevalley had a solution shortly after the war).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 101.
-/

@[expose] public section

namespace ScottishBook101

/-- A group `U` of permutations of `ℕ` is *infinitely transitive* (Ulam): for any two infinite
sets `A`, `B` with infinite complements some element of `U` maps `A` onto `B`. -/
def IsInfinitelyTransitive (U : Subgroup (Equiv.Perm ℕ)) : Prop :=
  ∀ A B : Set ℕ, A.Infinite → Aᶜ.Infinite → B.Infinite → Bᶜ.Infinite → ∃ f ∈ U, f '' A = B

/--
Is every infinitely transitive group of permutations of the integers the group `S∞` of all
permutations? We index the integers by `ℕ`; any bijection `ℕ ≃ ℤ` carries the statement over.

No. Solution by A. Ehrenfeucht (Mauldin 2015, p. 186): the permutations that are increasing on
each piece of some finite partition of `ℕ` form an infinitely transitive subgroup (map `A`
increasingly onto `B` and `Aᶜ` increasingly onto `Bᶜ`), and it is proper, since the permutation
reversing the order in each block `n², …, (n + 1)² − 1` is not of this form. Ulam reported there
that C. Chevalley had found a solution shortly after the Second World War. The 1977 edition
(LA-6832) prints the problem without a solution.
-/
@[category research solved, question, AMS 20]
theorem scottish_book_101 :
    ¬ ∀ U : Subgroup (Equiv.Perm ℕ), IsInfinitelyTransitive U → U = ⊤ := by
  sorry

/-- Variant: an infinitely transitive group of permutations of `ℕ` has the cardinality of the
continuum; in particular it is uncountable. The sets `A` with `A` and its complement infinite are
continuum many, and each of them is the image of one fixed such set under an element of the group.
-/
@[category textbook, AMS 20]
theorem scottish_book_101.variants.card (U : Subgroup (Equiv.Perm ℕ))
    (hU : IsInfinitelyTransitive U) : Cardinal.mk U = Cardinal.continuum := by
  sorry

end ScottishBook101
