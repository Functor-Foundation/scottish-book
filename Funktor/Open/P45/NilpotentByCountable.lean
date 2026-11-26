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
import FormalConjecturesForMathlib.Topology.Algebra.Group.NilpotentByCountable

/-!
# Scottish Book Problem 45 for nilpotent-by-countable groups, every `n`, without separability

Let `K` be a complete metric group with a nilpotent normal subgroup `N` of countable index, and let
`U₁, …, Uₙ` be homomorphisms of `K`. If the pointwise product `x ↦ U₁ x * ⋯ * Uₙ x` is continuous
on a comeagre set, then it is continuous. The same conclusion holds if the product is Borel, or
has the Baire property relative to every closed separable subgroup (both by restriction to closed
separable subgroups, as in `Borel.lean` and `Baire.lean`), or has the Baire property and `K` has
at most continuum many elements. `K` need not be separable or nilpotent and `N` need not be closed;
the case `N = K` is `Nilpotent.lean`.

The proof is in
`FormalConjecturesForMathlib/Topology/Algebra/Group/NilpotentByCountable.lean`:

* the subgroup `S = ⋂ᵢ Uᵢ⁻¹(N)` has countably many left cosets, so it is not meagre
  (`MonoidHom.not_isMeagre_iInf_comap`);
* on every coset `c * S` the product is `s ↦ ∏ᵢ (Uᵢ c * Uᵢ s)`, a polynomial map of degree at most
  the nilpotency class of `N` (`MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_const_mul`, the
  Lazard–Leibman theorem for the filtration of `K` by the lower central series of `N`);
* a map which is polynomial of bounded degree along the cosets of a non-meagre subgroup and
  continuous on a comeagre set is continuous
  (`Group.continuous_of_isPolynomialMapOfDegreeLE_coset_of_continuousOn_residual`).
-/

namespace Funktor.Open.P45

open ScottishBook45

/-- Problem 45 for nilpotent-by-countable groups and every `n`, product continuous on a comeagre
set. -/
theorem nilpotent_by_countable : type_of% @scottish_book_45.variants.nilpotent_by_countable := by
  intro K _ _ _ _ N _ _ _ n U C hC hU
  exact MonoidHom.continuous_prod_ofFn_of_continuousOn_residual_of_countable_quotient N U hC hU

/-- Problem 45 for nilpotent-by-countable groups and every `n`, Borel product. -/
theorem nilpotent_by_countable_borel :
    type_of% @scottish_book_45.variants.nilpotent_by_countable_borel := by
  intro K _ _ _ _ _ _ N _ _ _ n U hU
  exact MonoidHom.continuous_prod_ofFn_of_measurable_of_countable_quotient N U hU

/-- Problem 45 for nilpotent-by-countable groups and every `n`, product with the Baire property
relative to closed separable subgroups. -/
theorem nilpotent_by_countable_baire_restricted :
    type_of% @scottish_book_45.variants.nilpotent_by_countable_baire_restricted := by
  intro K _ _ _ _ N _ _ _ n U hU
  exact MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_countable_quotient N U hU

/-- Problem 45 for nilpotent-by-countable groups with at most continuum many elements and every
`n`, product with the Baire property. -/
theorem nilpotent_by_countable_baire_continuum :
    type_of% @scottish_book_45.variants.nilpotent_by_countable_baire_continuum := by
  intro K _ _ _ _ hK N _ _ _ n U hU
  exact MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_mk_le_continuum_of_countable_quotient
    hK N U hU

/-- Consistency check: the nilpotent case (`Nilpotent.lean`) is the case `N = ⊤`. -/
theorem nilpotent_of_nilpotent_by_countable : type_of% @scottish_book_45.variants.nilpotent := by
  intro K _ _ _ _ _ n U C hC hU
  have : Group.IsNilpotent (⊤ : Subgroup K) := Group.isNilpotent_top.2 inferInstance
  exact nilpotent_by_countable ⊤ n U C hC hU

end Funktor.Open.P45
