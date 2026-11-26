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
import FormalConjectures.ScottishBook.«45»
import FormalConjecturesForMathlib.Topology.Algebra.Group.ThreeHomomorphisms

/-!
# Scottish Book Problem 45 for three homomorphisms, groups with small open normal subgroups

Let `K` be a complete metric group, not assumed separable or nilpotent, in which every
neighbourhood of the identity contains an open normal subgroup, and let `V = U₁ U₂ U₃` be the
pointwise product of three homomorphisms of `K`. If the restriction of `V` to every closed
separable subgroup has the Baire property (in particular, if `V` is Borel), then `V` is continuous.

The proof is in the library:

* `FormalConjecturesForMathlib/GroupTheory/ThreeHomomorphisms.lean`: if a product of three
  homomorphisms `P →* K` is `1` on a set of a nontrivial right-invariant filter closed under
  countable intersections, then it is `1` everywhere and the three ranges generate a nilpotent
  group (`MonoidHom.isNilpotent_and_mul_mul_eq_one_of_eventually`); a lemma on germs
  (`MonoidHom.eventually_mul_eq_of_eventually`).
* `FormalConjecturesForMathlib/Topology/Algebra/Group/ThreeHomomorphisms.lean`: the topological
  argument (`MonoidHom.continuous_mul_mul_of_baireMeasurable`).

Not reviewed by a human.
-/

namespace Funktor.Open.P45

open ScottishBook45

/-- Problem 45 for `n = 3`, product with the Baire property relative to closed separable
subgroups, complete metric group with small open normal subgroups, not assumed separable. -/
theorem three_baire_restricted : type_of% @scottish_book_45.variants.three_baire_restricted := by
  intro K _ _ _ _ hK U₁ U₂ U₃ hU
  exact MonoidHom.continuous_mul_mul_of_baireMeasurable hK hK U₁ U₂ U₃ hU

/-- Problem 45 for `n = 3`, Borel product, complete metric group with small open normal subgroups,
not assumed separable. -/
theorem three_borel : type_of% @scottish_book_45.variants.three_borel := by
  intro K _ _ _ _ _ _ hK U₁ U₂ U₃ hU
  exact three_baire_restricted hK U₁ U₂ U₃ fun S _ _ O hO =>
    ((hU.comp measurable_subtype_coe) hO.measurableSet).baireMeasurableSet

/-- Problem 45 for `n = 3`, product with the Baire property, complete metric group with at most
continuum many elements and with small open normal subgroups, not assumed separable. -/
theorem three_baire_continuum : type_of% @scottish_book_45.variants.three_baire_continuum := by
  intro K _ _ _ _ hcard hK U₁ U₂ U₃ hU
  exact MonoidHom.continuous_mul_mul_of_baireMeasurable_of_mk_le_continuum hcard hK hK U₁ U₂ U₃ hU

end Funktor.Open.P45
