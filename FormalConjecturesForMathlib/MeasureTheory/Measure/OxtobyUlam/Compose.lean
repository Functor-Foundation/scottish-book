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

public import Mathlib.Algebra.GroupWithZero.Nat
public import Mathlib.Algebra.Order.Group.Nat
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Homeomorph.Defs

/-!
# Composing homeomorphisms with disjoint supports; words of a given length

`compList` composes a list of homeomorphisms. If each `g i` is the identity off an open set `U i`,
maps `U i` into itself, and the sets `U i` are pairwise disjoint, the composite agrees with `g i`
on `U i` and is the identity off their union. `words k` lists the words of length `k`.
-/

@[expose] public section

open Set

namespace OxtobyUlam

variable {X : Type*} [TopologicalSpace X]

/-- The composite of a list of homeomorphisms (the head is applied last). -/
def compList : List (X ≃ₜ X) → X ≃ₜ X
  | [] => Homeomorph.refl X
  | g :: l => (compList l).trans g

theorem compList_cons_apply (g : X ≃ₜ X) (l : List (X ≃ₜ X)) (x : X) :
    compList (g :: l) x = g (compList l x) := rfl

section Disjoint

variable {ι : Type*} (U : ι → Set X) (g : ι → X ≃ₜ X)

theorem compList_apply_of_forall_not_mem :
    ∀ L : List ι, (∀ i ∈ L, ∀ x, x ∉ U i → g i x = x) →
      ∀ x, (∀ i ∈ L, x ∉ U i) → compList (L.map g) x = x
  | [], _, _, _ => rfl
  | a :: L, hfix, x, hx => by
    rw [List.map_cons, compList_cons_apply,
      compList_apply_of_forall_not_mem L (fun i hi ↦ hfix i (List.mem_cons_of_mem a hi)) x
        fun i hi ↦ hx i (List.mem_cons_of_mem a hi)]
    exact hfix a List.mem_cons_self x (hx a List.mem_cons_self)

theorem compList_apply_of_mem :
    ∀ L : List ι, (∀ i ∈ L, ∀ x, x ∉ U i → g i x = x) → (∀ i ∈ L, ∀ x, x ∈ U i → g i x ∈ U i) →
      L.Nodup → L.Pairwise (fun i j ↦ Disjoint (U i) (U j)) →
      ∀ i ∈ L, ∀ x ∈ U i, compList (L.map g) x = g i x
  | [], _, _, _, _, i, hi, _, _ => by simp at hi
  | a :: L, hfix, hmaps, hnd, hpw, i, hi, x, hx => by
    have hfix' : ∀ i ∈ L, ∀ x, x ∉ U i → g i x = x := fun i hi ↦ hfix i (List.mem_cons_of_mem a hi)
    have hmaps' : ∀ i ∈ L, ∀ x, x ∈ U i → g i x ∈ U i :=
      fun i hi ↦ hmaps i (List.mem_cons_of_mem a hi)
    rw [List.map_cons, compList_cons_apply]
    rw [List.pairwise_cons] at hpw
    rw [List.nodup_cons] at hnd
    rcases List.mem_cons.1 hi with rfl | hiL
    · rw [compList_apply_of_forall_not_mem U g L hfix' x fun j hj hxj ↦
        Set.disjoint_left.1 (hpw.1 j hj) hx hxj]
    · rw [compList_apply_of_mem L hfix' hmaps' hnd.2 hpw.2 i hiL x hx]
      refine hfix a List.mem_cons_self _ fun ha ↦ ?_
      exact Set.disjoint_left.1 (hpw.1 i hiL) ha (hmaps i hi x hx)

end Disjoint

/-- The words of length `k`. -/
def words : ℕ → List (List Bool)
  | 0 => [[]]
  | k + 1 => (words k).flatMap fun s ↦ [false :: s, true :: s]

theorem mem_words : ∀ {k : ℕ} {s : List Bool}, s ∈ words k ↔ s.length = k
  | 0, s => by cases s <;> simp [words]
  | k + 1, s => by
    cases s with
    | nil => simp [words]
    | cons b s =>
      simp only [words, List.mem_flatMap, List.mem_cons, List.mem_nil_iff, or_false,
        List.length_cons, add_left_inj]
      constructor
      · rintro ⟨t, ht, h | h⟩ <;> · rw [List.cons.injEq] at h; rw [h.2]; exact mem_words.1 ht
      · intro hs
        refine ⟨s, mem_words.2 hs, ?_⟩
        cases b <;> simp

theorem nodup_words : ∀ k, (words k).Nodup
  | 0 => by simp [words]
  | k + 1 => by
    rw [words, List.nodup_flatMap]
    refine ⟨fun s _ ↦ by simp, ?_⟩
    refine (nodup_words k).pairwise_of_forall_ne fun s _ t _ hst ↦ ?_
    simp only [Function.onFun, List.disjoint_cons_left, List.mem_cons, List.cons.injEq, not_or,
      List.not_mem_nil, or_false]
    simp [hst]

end OxtobyUlam
