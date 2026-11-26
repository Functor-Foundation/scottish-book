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

public import Mathlib.Algebra.Group.Hom.Defs
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Algebra.Order.Group.End

/-!
# Automorphisms of a bounded linear order and of its interior

For a bounded linear order `α`, every automorphism fixes `⊥` and `⊤`, so the automorphisms of `α`
are the automorphisms of `Ioo ⊥ ⊤` extended by fixing the endpoints.

## Main definitions

* `OrderIso.extendIoo e`: the automorphism of `α` extending an automorphism `e` of `Ioo ⊥ ⊤`;
  `OrderIso.extendIooHom α` is the same map as a group homomorphism;
* `OrderIso.restrictIoo f`: the restriction of an automorphism of `α` to `Ioo ⊥ ⊤`;
* `OrderIso.conjHom ι`: conjugation by an order isomorphism `ι : β ≃o γ`, as a group
  homomorphism `(β ≃o β) →* (γ ≃o γ)`.

## Main statements

* `OrderIso.extendIoo_restrictIoo`: `extendIoo (restrictIoo f) = f`.
-/

@[expose] public section

open Function Set

theorem Set.eq_bot_or_eq_top_of_notMem_Ioo {α : Type*} [LinearOrder α] [BoundedOrder α] {x : α}
    (hx : x ∉ Ioo (⊥ : α) ⊤) : x = ⊥ ∨ x = ⊤ := by
  simpa only [mem_Ioo, not_and_or, not_lt, le_bot_iff, top_le_iff] using hx

namespace OrderIso

section ExtendIoo

variable {α : Type*} [LinearOrder α] [BoundedOrder α]

/-- The function underlying `OrderIso.extendIoo`. -/
def extendIooFun (e : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) (x : α) : α :=
  if hx : x ∈ Ioo (⊥ : α) ⊤ then (e ⟨x, hx⟩ : α) else x

theorem strictMono_extendIooFun (e : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) :
    StrictMono (extendIooFun e) := by
  intro x y hxy
  unfold extendIooFun
  split_ifs with hx hy hy
  · exact e.strictMono (show (⟨x, hx⟩ : Ioo (⊥ : α) ⊤) < ⟨y, hy⟩ from hxy)
  · rcases eq_bot_or_eq_top_of_notMem_Ioo hy with rfl | rfl
    · exact absurd hxy (not_lt.2 bot_le)
    · exact (e ⟨x, hx⟩).2.2
  · rcases eq_bot_or_eq_top_of_notMem_Ioo hx with rfl | rfl
    · exact (e ⟨y, hy⟩).2.1
    · exact absurd hxy (not_lt.2 le_top)
  · exact hxy

theorem extendIooFun_symm (e : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) (x : α) :
    extendIooFun e.symm (extendIooFun e x) = x := by
  unfold extendIooFun
  by_cases hx : x ∈ Ioo (⊥ : α) ⊤
  · rw [dif_pos hx, dif_pos (e ⟨x, hx⟩).2]
    simp
  · rw [dif_neg hx, dif_neg hx]

/-- The automorphism of a bounded linear order extending an automorphism of `Ioo ⊥ ⊤` by fixing
`⊥` and `⊤`. -/
def extendIoo (e : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) : α ≃o α where
  toFun := extendIooFun e
  invFun := extendIooFun e.symm
  left_inv := extendIooFun_symm e
  right_inv x := by simpa using extendIooFun_symm e.symm x
  map_rel_iff' := (strictMono_extendIooFun e).le_iff_le

theorem extendIoo_apply_of_mem (e : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) {x : α}
    (hx : x ∈ Ioo (⊥ : α) ⊤) : extendIoo e x = e ⟨x, hx⟩ :=
  dif_pos hx

theorem extendIoo_apply_of_notMem (e : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) {x : α}
    (hx : x ∉ Ioo (⊥ : α) ⊤) : extendIoo e x = x :=
  dif_neg hx

variable (α) in
/-- `OrderIso.extendIoo` as a group homomorphism. -/
def extendIooHom : (Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤) →* (α ≃o α) where
  toFun := extendIoo
  map_one' := by
    ext x
    by_cases hx : x ∈ Ioo (⊥ : α) ⊤
    · rw [extendIoo_apply_of_mem _ hx]; rfl
    · rw [extendIoo_apply_of_notMem _ hx]; rfl
  map_mul' e f := by
    ext x
    change extendIoo (e * f) x = extendIoo e (extendIoo f x)
    by_cases hx : x ∈ Ioo (⊥ : α) ⊤
    · rw [extendIoo_apply_of_mem _ hx, extendIoo_apply_of_mem _ hx,
        extendIoo_apply_of_mem _ (f ⟨x, hx⟩).2]
      rfl
    · rw [extendIoo_apply_of_notMem _ hx, extendIoo_apply_of_notMem _ hx,
        extendIoo_apply_of_notMem _ hx]

theorem mem_Ioo_bot_top_apply (f : α ≃o α) {x : α} (hx : x ∈ Ioo (⊥ : α) ⊤) :
    f x ∈ Ioo (⊥ : α) ⊤ := by
  rw [← f.map_bot, ← f.map_top]
  exact ⟨f.strictMono hx.1, f.strictMono hx.2⟩

/-- The restriction of an automorphism of a bounded linear order to `Ioo ⊥ ⊤`. -/
def restrictIoo (f : α ≃o α) : Ioo (⊥ : α) ⊤ ≃o Ioo (⊥ : α) ⊤ where
  toFun x := ⟨f x, f.mem_Ioo_bot_top_apply x.2⟩
  invFun x := ⟨f.symm x, f.symm.mem_Ioo_bot_top_apply x.2⟩
  left_inv x := Subtype.ext (f.symm_apply_apply x)
  right_inv x := Subtype.ext (f.apply_symm_apply x)
  map_rel_iff' := f.le_iff_le

theorem extendIoo_restrictIoo (f : α ≃o α) : extendIoo (restrictIoo f) = f := by
  ext x
  by_cases hx : x ∈ Ioo (⊥ : α) ⊤
  · rw [extendIoo_apply_of_mem _ hx]; rfl
  · rw [extendIoo_apply_of_notMem _ hx]
    rcases eq_bot_or_eq_top_of_notMem_Ioo hx with rfl | rfl
    · exact f.map_bot.symm
    · exact f.map_top.symm

end ExtendIoo

section ConjHom

variable {β γ : Type*} [Preorder β] [Preorder γ]

/-- Conjugation by an order isomorphism, as a group homomorphism between automorphism groups;
the underlying map is `OrderIso.orderIsoCongr ι ι`. -/
def conjHom (ι : β ≃o γ) : (β ≃o β) →* (γ ≃o γ) where
  toFun := orderIsoCongr ι ι
  map_one' := by ext x; simp [RelIso.one_apply]
  map_mul' e f := by ext x; simp [RelIso.mul_apply]

@[simp]
theorem conjHom_apply (ι : β ≃o γ) (e : β ≃o β) : conjHom ι e = orderIsoCongr ι ι e := rfl

theorem conjHom_apply_conj (ι : β ≃o γ) (g : γ ≃o γ) :
    conjHom ι ((ι.trans g).trans ι.symm) = g := by
  ext x
  simp

end ConjHom

end OrderIso
