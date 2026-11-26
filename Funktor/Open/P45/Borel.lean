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
import FormalConjecturesForMathlib.Topology.Algebra.Group.BorelProduct

/-!
# Scottish Book Problem 45 in the wording of the entry, without separability

The entry assumes that the pointwise product `V = U₁ ⋯ Uₙ` of homomorphisms of a complete metric
group `K` is "of a Baire class"; such a map is Borel measurable. We prove that a Borel `V` is
continuous when `n = 2` and, for every `n`, when `K` is nilpotent. No separability is assumed.

The proof (`FormalConjecturesForMathlib/Topology/Algebra/Group/BorelProduct.lean`): a convergent
sequence and its limit lie in a closed separable subgroup `S` of `K`, which is a Polish group. The
restriction of `V` to `S` is a Borel map from a Polish space to a metric space, so its range is
separable (`Measurable.isSeparable_range_of_polishSpace`, a theorem of ZFC) and it is continuous
on a comeagre subset of `S`. The theorems for products that are continuous on a comeagre set
(`Two.lean`, `Nilpotent.lean`, in the form for homomorphisms `S → K`) then give continuity of `V`
on `S`.
-/

namespace Funktor.Open.P45

open ScottishBook45

/-- Problem 45 for `n = 2`, Borel product, complete metric group not assumed separable. -/
theorem n_eq_two_borel : type_of% @scottish_book_45.variants.n_eq_two_borel := by
  intro K _ _ _ _ _ _ U₁ U₂ hU
  exact MonoidHom.continuous_mul_of_measurable U₁ U₂ hU

/-- Problem 45 for nilpotent groups and every `n`, Borel product, complete metric group not assumed
separable. -/
theorem nilpotent_borel : type_of% @scottish_book_45.variants.nilpotent_borel := by
  intro K _ _ _ _ _ _ _ n U hU
  have : Group.IsNilpotent (⊤ : Subgroup K) := Group.isNilpotent_top.2 inferInstance
  exact MonoidHom.continuous_prod_ofFn_of_measurable ⊤ U (fun _ _ => Subgroup.mem_top _) hU

end Funktor.Open.P45
