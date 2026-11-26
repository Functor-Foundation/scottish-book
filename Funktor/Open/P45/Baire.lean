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
import FormalConjecturesForMathlib.Topology.Algebra.Group.BaireProduct

/-!
# Scottish Book Problem 45 for products with the Baire property in the restricted sense

Let `K` be a complete metric group, not assumed separable, and let `V = U₁ ⋯ Uₙ` be the pointwise
product of homomorphisms of `K`. Assume that for every closed separable subgroup `S` of `K` the
restriction of `V` to `S` has the Baire property in `S` (true for Borel `V`, for `V` measurable
with respect to the Souslin sets, and for every `V` with the Baire property in the restricted sense
of Kuratowski). Then `V` is continuous when `n = 2` and, for every `n`, when `K` is nilpotent.

The proof (`FormalConjecturesForMathlib/Topology/Algebra/Group/BaireProduct.lean`): a convergent
sequence and its limit lie in a closed separable subgroup `S` of `K`, which is a Polish group. The
restriction of `V` to `S` is a map with the Baire property from a Polish space to a metric space,
so it is continuous on a comeagre subset of `S`
(`exists_mem_residual_continuousOn_of_polishSpace`, a theorem of ZFC: a Polish space has no
Kuratowski partition, `FormalConjecturesForMathlib/Topology/Baire/KuratowskiPartition.lean`). The
theorems for products that are continuous on a comeagre set (`Two.lean`, `Nilpotent.lean`, in the
form for homomorphisms `S → K`) then give continuity of `V` on `S`.

The Borel versions in `Borel.lean` are special cases (`n_eq_two_borel'`, `nilpotent_borel'`).

If `K` has at most continuum many elements, the Baire property of `V` on `K` itself suffices
(`n_eq_two_baire_continuum`, `nilpotent_baire_continuum`): a complete metric space with at most
continuum many points has no Kuratowski partition, so `V` is continuous on a comeagre subset of `K`
(`exists_mem_residual_continuousOn_of_mk_le_continuum`,
`FormalConjecturesForMathlib/Topology/Baire/KuratowskiPartitionContinuum.lean`).
-/

namespace Funktor.Open.P45

open ScottishBook45

/-- Problem 45 for `n = 2`, product with the Baire property relative to closed separable subgroups,
complete metric group not assumed separable. -/
theorem n_eq_two_baire_restricted :
    type_of% @scottish_book_45.variants.n_eq_two_baire_restricted := by
  intro K _ _ _ _ U₁ U₂ hU
  exact MonoidHom.continuous_mul_of_baireMeasurable U₁ U₂ hU

/-- Problem 45 for nilpotent groups and every `n`, product with the Baire property relative to
closed separable subgroups, complete metric group not assumed separable. -/
theorem nilpotent_baire_restricted :
    type_of% @scottish_book_45.variants.nilpotent_baire_restricted := by
  intro K _ _ _ _ _ n U hU
  have : Group.IsNilpotent (⊤ : Subgroup K) := Group.isNilpotent_top.2 inferInstance
  exact MonoidHom.continuous_prod_ofFn_of_baireMeasurable ⊤ U (fun _ _ => Subgroup.mem_top _) hU

/-- The Borel version for `n = 2` is a special case of `n_eq_two_baire_restricted`. -/
theorem n_eq_two_borel' : type_of% @scottish_book_45.variants.n_eq_two_borel := by
  intro K _ _ _ _ _ _ U₁ U₂ hU
  exact n_eq_two_baire_restricted U₁ U₂ fun S _ _ O hO =>
    ((hU.comp measurable_subtype_coe) hO.measurableSet).baireMeasurableSet

/-- The Borel version for nilpotent groups is a special case of `nilpotent_baire_restricted`. -/
theorem nilpotent_borel' : type_of% @scottish_book_45.variants.nilpotent_borel := by
  intro K _ _ _ _ _ _ _ n U hU
  exact nilpotent_baire_restricted n U fun S _ _ O hO =>
    ((hU.comp measurable_subtype_coe) hO.measurableSet).baireMeasurableSet

/-- Problem 45 for `n = 2`, product with the Baire property, complete metric group with at most
continuum many elements, not assumed separable. -/
theorem n_eq_two_baire_continuum :
    type_of% @scottish_book_45.variants.n_eq_two_baire_continuum := by
  intro K _ _ _ _ hK U₁ U₂ hU
  exact MonoidHom.continuous_mul_of_baireMeasurable_of_mk_le_continuum hK U₁ U₂ hU

/-- Problem 45 for nilpotent groups and every `n`, product with the Baire property, complete
metric group with at most continuum many elements, not assumed separable. -/
theorem nilpotent_baire_continuum :
    type_of% @scottish_book_45.variants.nilpotent_baire_continuum := by
  intro K _ _ _ _ _ hK n U hU
  have : Group.IsNilpotent (⊤ : Subgroup K) := Group.isNilpotent_top.2 inferInstance
  exact MonoidHom.continuous_prod_ofFn_of_baireMeasurable_of_mk_le_continuum hK ⊤ U
    (fun _ _ => Subgroup.mem_top _) hU

end Funktor.Open.P45
