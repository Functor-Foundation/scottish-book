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

public import Mathlib.Order.UpperLower.CompleteLattice
public import Mathlib.Order.UpperLower.Principal
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Algebra.Group.Hom.Basic
public import Mathlib.Algebra.Group.Equiv.Defs

/-!
# Automorphisms of the lattice of lower sets

Every lower set is the supremum of the principal lower sets `LowerSet.Iic a` it contains, and a
principal lower set belongs to every family of lower sets with supremum equal to it (it is
completely join-irreducible). An order automorphism of `LowerSet α` preserves suprema, so it maps
principal lower sets to principal lower sets and is induced by an order automorphism of `α`.

Mathlib's `OrderIso.lowerSetSupIrred` (Birkhoff's representation theorem) covers finite
distributive lattices; the statement here holds for every partial order.

## Main statements

* `LowerSet.sSup_Iic_image`: a lower set is the supremum of the principal lower sets below it.
* `LowerSet.Iic_mem_of_sSup_eq_Iic`: principal lower sets are completely join-irreducible.
* `LowerSet.exists_map_Iic_eq_Iic`: order automorphisms of `LowerSet α` permute principal lower
  sets.
* `LowerSet.mapMulEquiv`: `(α ≃o α) ≃* (LowerSet α ≃o LowerSet α)`.
-/

@[expose] public section

namespace LowerSet

variable {α : Type*}

section Preorder

variable [Preorder α]

theorem Iic_le_Iic {a b : α} : Iic a ≤ Iic b ↔ a ≤ b := Iic_le

/-- A lower set is the supremum of the principal lower sets of its elements. -/
theorem sSup_Iic_image (s : LowerSet α) : sSup (Iic '' (s : Set α)) = s := by
  refine le_antisymm (sSup_le ?_) fun x hx ↦ ?_
  · rintro _ ⟨a, ha, rfl⟩
    exact Iic_le.mpr ha
  · exact Iic_le.mp (le_sSup (Set.mem_image_of_mem _ hx))

/-- A principal lower set is completely join-irreducible: it belongs to every family of lower
sets whose supremum it is. -/
theorem Iic_mem_of_sSup_eq_Iic {a : α} {S : Set (LowerSet α)} (h : sSup S = Iic a) :
    Iic a ∈ S := by
  have ha : a ∈ sSup S := h ▸ (le_refl a : a ∈ Iic a)
  rw [← SetLike.mem_coe, coe_sSup] at ha
  obtain ⟨s, hs, has⟩ := Set.mem_iUnion₂.mp ha
  exact le_antisymm (h ▸ le_sSup hs) (Iic_le.mpr has) ▸ hs

/-- A completely join-irreducible lower set is principal. -/
theorem exists_eq_Iic_of_forall_sSup_eq {s : LowerSet α}
    (h : ∀ S : Set (LowerSet α), sSup S = s → s ∈ S) : ∃ a, s = Iic a := by
  obtain ⟨a, -, ha⟩ := h _ (sSup_Iic_image s)
  exact ⟨a, ha.symm⟩

/-- An order automorphism of `LowerSet α` maps principal lower sets to principal lower sets. -/
theorem exists_map_Iic_eq_Iic (e : LowerSet α ≃o LowerSet α) (a : α) : ∃ b, e (Iic a) = Iic b := by
  refine exists_eq_Iic_of_forall_sSup_eq fun S hS ↦ ?_
  have : sSup (e.symm '' S) = Iic a := by
    rw [sSup_image, ← OrderIso.map_sSup, hS, e.symm_apply_apply]
  obtain ⟨_, hs, hs'⟩ := Iic_mem_of_sSup_eq_Iic this
  rw [← hs', e.apply_symm_apply]
  exact hs

/-- An order automorphism of `α` acts on the lattice of lower sets (`LowerSet.map`). -/
def mapMonoidHom : (α ≃o α) →* (LowerSet α ≃o LowerSet α) where
  toFun := map
  map_one' := map_refl
  map_mul' f g := RelIso.ext fun _ ↦ (map_map f g).symm

@[simp]
theorem mapMonoidHom_apply (f : α ≃o α) (s : LowerSet α) : mapMonoidHom f s = map f s := rfl

end Preorder

variable [PartialOrder α]

theorem mapMonoidHom_injective : Function.Injective (mapMonoidHom (α := α)) := by
  refine (injective_iff_map_eq_one _).mpr fun f hf ↦ RelIso.ext fun a ↦ ?_
  have := congrArg (fun e : LowerSet α ≃o LowerSet α ↦ e (Iic a)) hf
  change map f (Iic a) = Iic a at this
  rw [map_Iic] at this
  exact Iic_injective this

theorem mapMonoidHom_surjective : Function.Surjective (mapMonoidHom (α := α)) := by
  intro e
  choose g hg using exists_map_Iic_eq_Iic e
  choose g' hg' using exists_map_Iic_eq_Iic e.symm
  have h1 : ∀ a, g' (g a) = a := fun a ↦ Iic_injective (by rw [← hg', ← hg, e.symm_apply_apply])
  have h2 : ∀ a, g (g' a) = a := fun a ↦ Iic_injective (by rw [← hg, ← hg', e.apply_symm_apply])
  let f : α ≃o α :=
    { toFun := g, invFun := g', left_inv := h1, right_inv := h2
      map_rel_iff' := fun {a b} ↦ by
        change g a ≤ g b ↔ a ≤ b
        rw [← Iic_le_Iic, ← hg, ← hg, e.le_iff_le, Iic_le_Iic] }
  refine ⟨f, RelIso.ext fun s ↦ ?_⟩
  rw [mapMonoidHom_apply, ← sSup_Iic_image s, OrderIso.map_sSup, OrderIso.map_sSup]
  refine biSup_congr fun t ht ↦ ?_
  obtain ⟨a, -, rfl⟩ := ht
  rw [map_Iic, hg]
  rfl

/-- The automorphism group of a partial order is the automorphism group of its lattice of lower
sets. -/
noncomputable def mapMulEquiv : (α ≃o α) ≃* (LowerSet α ≃o LowerSet α) :=
  MulEquiv.ofBijective mapMonoidHom ⟨mapMonoidHom_injective, mapMonoidHom_surjective⟩

@[simp]
theorem mapMulEquiv_apply (f : α ≃o α) (s : LowerSet α) : mapMulEquiv f s = map f s := rfl

end LowerSet
