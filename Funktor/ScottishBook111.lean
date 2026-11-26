/-
Copyright 2026 Functor Foundation.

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
import Funktor.ScottishBook111Perm
import FormalConjecturesForMathlib.Topology.Order.UnitIntervalSchreier

/-!
# Scottish Book Problem 111: the homeomorphisms of the interval and the main statement

The question for the homeomorphisms of `[0, 1]` is `unitInterval.exists_finite_closure_of_countable`
from the library, after Le Roux and Mann (2018): a countable family of increasing homeomorphisms,
seen as order automorphisms of `ℝ`, is conjugated by one piecewise affine automorphism into a
family of products `g * h * k` with `g` and `h` supported on two fixed disjoint unions of
intervals and `k` compactly supported, and each of the three families lies in a finitely
generated subgroup by Fisher's construction. Decreasing homeomorphisms differ from increasing
ones by the reflection `t ↦ 1 - t`. Together with `Funktor.ScottishBook111Perm` this proves the main statement.
-/

open ScottishBook111

namespace Funktor.ScottishBook111

/-- Every countable set of homeomorphisms of `[0, 1]` lies in a finitely generated subgroup. -/
theorem countablyInFG_homeomorph : CountablyInFG (unitInterval ≃ₜ unitInterval) := by
  intro S hS
  obtain ⟨T, hT, hST⟩ := unitInterval.exists_finite_closure_of_countable S hS
  exact ⟨Subgroup.closure T, ⟨hT.toFinset, by simp⟩, hST⟩

/-- The variant `homeomorph` of Scottish Book Problem 111. -/
theorem scottish_book_111_homeomorph :
    type_of% ScottishBook111.scottish_book_111.variants.homeomorph :=
  countablyInFG_homeomorph

/-- The main statement of Scottish Book Problem 111: all three questions are answered
affirmatively. -/
theorem scottish_book_111 : type_of% ScottishBook111.scottish_book_111 :=
  ⟨Funktor.ScottishBook111Perm.scottish_book_111_uncountable,
    Funktor.ScottishBook111Perm.countablyInFG_perm, countablyInFG_homeomorph⟩

end Funktor.ScottishBook111
