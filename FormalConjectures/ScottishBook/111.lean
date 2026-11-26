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
# Scottish Book Problem 111 (Schreier)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 111.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 111.
- [Ga95] F. Galvin, *Generating countable sets of permutations*, J. London Math. Soc. (2) 51
  (1995), 230–242.
- [LRM18] F. Le Roux, K. Mann, *Strong distortion in transformation groups*, Bull. London Math.
  Soc. 50 (2018), 46–62, arXiv:1610.06720.
-/

@[expose] public section

namespace ScottishBook111

/-- Every countable set of elements of `G` lies in a finitely generated subgroup. -/
def CountablyInFG (G : Type*) [Group G] : Prop :=
  ∀ S : Set G, S.Countable → ∃ H : Subgroup G, H.FG ∧ S ⊆ H

/--
Is there an uncountable group in which every countable sequence of elements is contained in a
finitely generated subgroup? In particular, do `S∞` and the group of homeomorphisms of the
interval have this property?

Yes: `S∞` by Galvin [Ga95] (every countable set lies in a 2-generated subgroup), the
homeomorphisms of `[0, 1]` by Le Roux and Mann [LRM18]. The first part follows from the second.
-/
@[category research solved, question, AMS 20 54]
theorem scottish_book_111 :
    (∃ (G : Type) (_ : Group G), Uncountable G ∧ CountablyInFG G) ∧
      CountablyInFG (Equiv.Perm ℕ) ∧ CountablyInFG (unitInterval ≃ₜ unitInterval) := by
  sorry

/-- The first question alone: there is an uncountable group in which every countable set of
elements lies in a finitely generated subgroup. Mycielski's comment answers it with a chain of
amalgamated free products; it also follows from the second question for `S∞`, since `S∞` is
uncountable. -/
@[category research solved, AMS 20]
theorem scottish_book_111.variants.uncountable :
    ∃ (G : Type) (_ : Group G), Uncountable G ∧ CountablyInFG G := by
  sorry

/-- The second question for `S∞` alone: every countable set of permutations of `ℕ` lies in a
finitely generated subgroup. Galvin [Ga95] proves that a subgroup with two generators suffices. -/
@[category research solved, AMS 20]
theorem scottish_book_111.variants.perm : CountablyInFG (Equiv.Perm ℕ) := by
  sorry

/-- The second question for the homeomorphisms of the interval alone: every countable set of
homeomorphisms of `[0, 1]` lies in a finitely generated subgroup. Le Roux and Mann [LRM18,
Theorem 1.2 and Proposition 2.1] prove this for `Homeo(ℝ) ≅ Homeo([0, 1])`; their Section 2
treats the orientation-preserving subgroup, of index 2. -/
@[category research solved, AMS 20 54]
theorem scottish_book_111.variants.homeomorph : CountablyInFG (unitInterval ≃ₜ unitInterval) := by
  sorry

end ScottishBook111
