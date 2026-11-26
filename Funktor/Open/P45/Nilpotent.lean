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
import FormalConjecturesForMathlib.Topology.Algebra.Group.PolynomialMap

/-!
# Scottish Book Problem 45 for nilpotent groups, every `n`, without separability

Let `U₁, …, Uₙ` be homomorphisms of a first-countable Baire topological group `P` into a
topological group `K` whose values lie in a nilpotent subgroup `Γ` of `K`. If the pointwise product
`x ↦ U₁ x * ⋯ * Uₙ x` is continuous on a comeagre set, then it is continuous. No separability,
metrisability or completeness of `K` is used.

The proof has two parts, both in `FormalConjecturesForMathlib`:

* Leibman's theorem for products of homomorphisms
  (`MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_of_mem`, via the Lazard–Leibman theorem for the
  lower central series): the product is a polynomial map of degree at most the nilpotency class
  of `Γ`;
* a polynomial map that is continuous on a comeagre set is continuous
  (`Group.IsPolynomialMapOfDegreeLE.continuous_of_continuousOn_residual`).
-/

namespace Funktor.Open.P45

open ScottishBook45

/-- Problem 45 for homomorphisms with values in a nilpotent subgroup: general form. -/
theorem nilpotent_range {P K : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [BaireSpace P] [FirstCountableTopology P] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
    (Γ : Subgroup K) [Group.IsNilpotent Γ] (n : ℕ) (U : Fin n → P →* K) (hΓ : ∀ i x, U i x ∈ Γ)
    (C : Set P) (hC : C ∈ residual P)
    (hU : ContinuousOn (fun x => (List.ofFn fun i => U i x).prod) C) :
    Continuous fun x => (List.ofFn fun i => U i x).prod :=
  MonoidHom.continuous_prod_ofFn_of_continuousOn_residual Γ U hΓ hC hU

/-- The nilpotent case, with the type of the statement file. -/
theorem nilpotent : type_of% @scottish_book_45.variants.nilpotent := by
  intro K _ _ _ _ _ n U C hC hU
  have : Group.IsNilpotent (⊤ : Subgroup K) := Group.isNilpotent_top.2 inferInstance
  exact nilpotent_range ⊤ n U (fun _ _ => Subgroup.mem_top _) C hC hU

end Funktor.Open.P45
