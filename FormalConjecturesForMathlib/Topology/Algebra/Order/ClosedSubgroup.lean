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

public import Mathlib.Topology.Algebra.Order.Archimedean

/-!
# Closed subgroups of archimedean groups

A closed subgroup of an archimedean linearly ordered commutative group with the order topology is
either the whole group or cyclic. This is the closed case of `Subgroup.dense_or_cyclic`.

## Main statements

* `Subgroup.eq_top_or_exists_eq_zpowers_of_isClosed`
* `AddSubgroup.eq_top_or_exists_eq_zmultiples_of_isClosed`
-/

@[expose] public section

variable {G : Type*} [CommGroup G] [LinearOrder G] [IsOrderedMonoid G] [TopologicalSpace G]
  [OrderTopology G] [MulArchimedean G]

/-- A closed subgroup of an archimedean linear ordered multiplicative commutative group with
order topology is either the whole group or cyclic. -/
@[to_additive /-- A closed additive subgroup of an archimedean linear ordered additive commutative
group with order topology is either the whole group or cyclic. -/]
theorem Subgroup.eq_top_or_exists_eq_zpowers_of_isClosed (S : Subgroup G)
    (hS : IsClosed (S : Set G)) : S = ⊤ ∨ ∃ a : G, S = Subgroup.zpowers a := by
  rcases S.dense_or_cyclic with hd | ⟨a, rfl⟩
  · left
    rw [← SetLike.coe_set_eq, Subgroup.coe_top, ← hS.closure_eq, hd.closure_eq]
  · exact Or.inr ⟨a, (Subgroup.zpowers_eq_closure a).symm⟩
