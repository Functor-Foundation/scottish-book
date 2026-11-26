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
# Scottish Book Problem 133 (Eilenberg)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 133 and its
  commentary (R. Engelking).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 133.
-/

@[expose] public section

namespace ScottishBook133

/-- `𝒱` refines `𝒰`: every set of `𝒱` lies in some set of `𝒰`. -/
def Refines {X : Type} (𝒱 𝒰 : Set (Set X)) : Prop := ∀ V ∈ 𝒱, ∃ U ∈ 𝒰, V ⊆ U

/--
Given a cover of a metric space by open-and-closed sets, find a cover by pairwise disjoint
open-and-closed sets refining it. (The problem includes Problem 127; for separable spaces the
solution is trivial.)

In general no such refinement exists (1981 commentary of Engelking: Roy's space, which has
`ind = 0` but `dim > 0`). The separable case is `variants.separable`.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_133 :
    ¬ ∀ (X : Type) [MetricSpace X] (𝒰 : Set (Set X)), (∀ U ∈ 𝒰, IsClopen U) → ⋃₀ 𝒰 = Set.univ →
      ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsClopen V) ∧ ⋃₀ 𝒱 = Set.univ ∧ 𝒱.PairwiseDisjoint id ∧
        Refines 𝒱 𝒰 := by
  sorry

/-- The separable case, called trivial in the problem. -/
@[category research solved, AMS 54]
theorem scottish_book_133.variants.separable (X : Type) [MetricSpace X]
    [TopologicalSpace.SeparableSpace X] (𝒰 : Set (Set X)) (h𝒰 : ∀ U ∈ 𝒰, IsClopen U)
    (hcov : ⋃₀ 𝒰 = Set.univ) :
    ∃ 𝒱 : Set (Set X), (∀ V ∈ 𝒱, IsClopen V) ∧ ⋃₀ 𝒱 = Set.univ ∧ 𝒱.PairwiseDisjoint id ∧
      Refines 𝒱 𝒰 := by
  sorry

end ScottishBook133
