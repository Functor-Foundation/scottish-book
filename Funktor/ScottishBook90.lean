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
import FormalConjectures.ScottishBook.«90»

/-!
# Scottish Book Problem 90, variant: one generator does not suffice

Proof of `ScottishBook90.scottish_book_90.variants.one_generator`. The powers of `a` commute, so the
closure of the cyclic subgroup is a commutative subgroup (Hausdorff topological group); if it is
dense, it is the whole group.
-/

namespace Funktor.ScottishBook90

/-- In a Hausdorff topological group, a dense cyclic subgroup forces commutativity. -/
theorem mul_comm_of_dense_zpowers {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] {a : G}
    (hd : Dense ((Subgroup.zpowers a : Subgroup G) : Set G)) (x y : G) : x * y = y * x := by
  let C := (Subgroup.zpowers a).commGroupTopologicalClosure fun u v ↦ by
    obtain ⟨m, hm⟩ := Subgroup.mem_zpowers_iff.1 u.2
    obtain ⟨n, hn⟩ := Subgroup.mem_zpowers_iff.1 v.2
    apply Subtype.ext
    simp only [Subgroup.coe_mul, ← hm, ← hn, ← zpow_add, add_comm]
  have hmem : ∀ z : G, z ∈ (Subgroup.zpowers a).topologicalClosure := fun z ↦ by
    rw [← SetLike.mem_coe, Subgroup.topologicalClosure_coe, hd.closure_eq]
    trivial
  exact congrArg Subtype.val (C.mul_comm ⟨x, hmem x⟩ ⟨y, hmem y⟩)

/-- Proof of `ScottishBook90.scottish_book_90.variants.one_generator`. -/
theorem scottish_book_90_variants_one_generator :
    type_of% @ScottishBook90.scottish_book_90.variants.one_generator := by
  intro G _ _ _ _ hG a hd
  obtain ⟨x, y, hxy⟩ := hG
  exact hxy (mul_comm_of_dense_zpowers hd x y)

end Funktor.ScottishBook90
