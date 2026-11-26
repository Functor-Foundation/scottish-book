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

public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.Group.End
public import Mathlib.Data.Int.ConditionallyCompleteOrder

/-!
# Lifts of circle homeomorphisms and periodic extension

`HomeoCircle.Lift.L`: the group of order automorphisms of `ℝ` commuting with `x ↦ x + 1`
(lifts of orientation-preserving homeomorphisms of the circle). `extHom`: an order automorphism of
an interval `(α, β)` with `β ≤ α + 1`, extended periodically (identity off `(α, β) + ℤ`), as a group
homomorphism into `L`. Strict monotonicity of the extension is assembled from
`coe_apply_lt_of_not_mem`, `lt_coe_apply_of_not_mem`, `extFun_lt_extFun_of_kk_eq` (within one
period window) and `extFun_lt_extFun_of_kk_lt` (across windows).
-/

@[expose] public section

namespace HomeoCircle

open Set

namespace Lift

/-- The group of lifts: order automorphisms of `ℝ` commuting with `x ↦ x + 1`. -/
def L : Subgroup (ℝ ≃o ℝ) where
  carrier := {F | ∀ x, F (x + 1) = F x + 1}
  one_mem' := fun _ ↦ rfl
  mul_mem' := fun {F G} hF hG x ↦ by simp only [RelIso.mul_apply, hG x, hF (G x)]
  inv_mem' := fun {F} hF x ↦ by
    apply F.injective
    rw [RelIso.apply_inv_self, hF, RelIso.apply_inv_self]

lemma mem_L_add_int {F : ℝ ≃o ℝ} (hF : F ∈ L) (x : ℝ) (k : ℤ) : F (x + k) = F x + k := by
  induction k using Int.induction_on with
  | zero => simp
  | succ n ih =>
    have := hF (x + n)
    push_cast at *
    rw [← add_assoc, this, ih]; ring
  | pred n ih =>
    have := hF (x + (-(n : ℤ) - 1))
    push_cast at *
    rw [show x + (-(n : ℝ) - 1) + 1 = x + -(n : ℝ) by ring, ih] at this
    linarith

variable {α β : ℝ}

/-- The period index `⌊x - α⌋`. -/
noncomputable def kk (α x : ℝ) : ℤ := ⌊x - α⌋

lemma kk_spec (α x : ℝ) : α ≤ x - kk α x ∧ x - kk α x < α + 1 := by
  have h1 := Int.floor_le (x - α)
  have h2 := Int.lt_floor_add_one (x - α)
  rw [kk]
  constructor <;> linarith

lemma kk_eq {x : ℝ} {k : ℤ} (h1 : α ≤ x - k) (h2 : x - k < α + 1) : kk α x = k := by
  rw [kk, Int.floor_eq_iff]
  constructor <;> linarith

/-- Periodic extension of an order automorphism of `(α, β)` (with `β ≤ α + 1`). -/
noncomputable def extFun (σ : Ioo α β ≃o Ioo α β) (x : ℝ) : ℝ :=
  if h : x - kk α x ∈ Ioo α β then (σ ⟨x - kk α x, h⟩ : ℝ) + kk α x else x

lemma extFun_of_mem (σ : Ioo α β ≃o Ioo α β) {x : ℝ} (h : x - kk α x ∈ Ioo α β) :
    extFun σ x = (σ ⟨x - kk α x, h⟩ : ℝ) + kk α x := dif_pos h

lemma extFun_of_not_mem (σ : Ioo α β ≃o Ioo α β) {x : ℝ} (h : x - kk α x ∉ Ioo α β) :
    extFun σ x = x := dif_neg h

lemma extFun_window (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) (x : ℝ) :
    α ≤ extFun σ x - kk α x ∧ extFun σ x - kk α x < α + 1 := by
  unfold extFun
  split_ifs with h
  · have := (σ ⟨x - kk α x, h⟩).2
    constructor <;> linarith [this.1, this.2]
  · exact kk_spec α x

lemma kk_extFun (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) (x : ℝ) :
    kk α (extFun σ x) = kk α x :=
  kk_eq (extFun_window hαβ σ x).1 (extFun_window hαβ σ x).2

lemma kk_add_one (x : ℝ) : kk α (x + 1) = kk α x + 1 := by
  have := kk_spec α x
  exact kk_eq (by push_cast; linarith) (by push_cast; linarith)

lemma extFun_add_one (σ : Ioo α β ≃o Ioo α β) (x : ℝ) : extFun σ (x + 1) = extFun σ x + 1 := by
  have hk := kk_add_one (α := α) x
  have hr : x + 1 - ((kk α x + 1 : ℤ) : ℝ) = x - kk α x := by push_cast; ring
  unfold extFun
  simp only [hk, hr]
  split_ifs <;> push_cast <;> ring

/-- The value of `extFun` inside the window. -/
lemma extFun_sub (σ : Ioo α β ≃o Ioo α β) (x : ℝ) :
    extFun σ x - kk α x = if h : x - kk α x ∈ Ioo α β then (σ ⟨x - kk α x, h⟩ : ℝ)
      else x - kk α x := by
  unfold extFun
  split_ifs <;> ring

lemma extFun_mem_iff (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) (x : ℝ) :
    extFun σ x - kk α (extFun σ x) ∈ Ioo α β ↔ x - kk α x ∈ Ioo α β := by
  rw [kk_extFun hαβ, extFun_sub]
  split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ (σ _).2⟩
  · exact Iff.rfl

lemma extFun_comp (hαβ : β ≤ α + 1) (σ τ : Ioo α β ≃o Ioo α β) (x : ℝ) :
    extFun σ (extFun τ x) = extFun (σ * τ) x := by
  have hk := kk_extFun hαβ τ x
  by_cases h : x - kk α x ∈ Ioo α β
  · have h' : extFun τ x - kk α (extFun τ x) ∈ Ioo α β := (extFun_mem_iff hαβ τ x).2 h
    have hv : extFun τ x - kk α (extFun τ x) = (τ ⟨x - kk α x, h⟩ : ℝ) := by
      rw [hk, extFun_sub, dif_pos h]
    have hsub : (⟨extFun τ x - kk α (extFun τ x), h'⟩ : Ioo α β) = τ ⟨x - kk α x, h⟩ :=
      Subtype.ext hv
    rw [extFun_of_mem σ h', extFun_of_mem (σ * τ) h, RelIso.mul_apply, hsub, hk]
  · have h' : ¬ extFun τ x - kk α (extFun τ x) ∈ Ioo α β := fun hh ↦
      h ((extFun_mem_iff hαβ τ x).1 hh)
    rw [extFun_of_not_mem σ h', extFun_of_not_mem τ h, extFun_of_not_mem (σ * τ) h]

lemma extFun_one (x : ℝ) : extFun (1 : Ioo α β ≃o Ioo α β) x = x := by
  unfold extFun
  split_ifs <;> simp

/-- An order automorphism of `(α, β)` sends a point of `(α, β)` below any larger real number
outside `(α, β)`. -/
lemma coe_apply_lt_of_not_mem (σ : Ioo α β ≃o Ioo α β) {s : Ioo α β} {t : ℝ} (hst : (s : ℝ) < t)
    (ht : t ∉ Ioo α β) : (σ s : ℝ) < t := by
  have htβ : β ≤ t := not_lt.1 fun h ↦ ht ⟨s.2.1.trans hst, h⟩
  exact (σ s).2.2.trans_le htβ

/-- A real number outside `(α, β)` lies below the image of any larger point of `(α, β)` under an
order automorphism of `(α, β)`. -/
lemma lt_coe_apply_of_not_mem (σ : Ioo α β ≃o Ioo α β) {s : ℝ} {t : Ioo α β} (hst : s < t)
    (hs : s ∉ Ioo α β) : s < σ t := by
  have hsα : s ≤ α := not_lt.1 fun h ↦ hs ⟨h, hst.trans t.2.2⟩
  exact hsα.trans_lt (σ t).2.1

/-- On a single period window, `extFun σ` is strictly increasing. -/
lemma extFun_lt_extFun_of_kk_eq (σ : Ioo α β ≃o Ioo α β) {x y : ℝ} (hk : kk α x = kk α y)
    (hxy : x < y) : extFun σ x < extFun σ y := by
  suffices extFun σ x - kk α x < extFun σ y - kk α y by rw [hk] at this; linarith
  have hr : x - kk α x < y - kk α y := by rw [hk]; linarith
  rw [extFun_sub, extFun_sub]
  split_ifs with h1 h2 h2
  · exact σ.strictMono (show (⟨x - kk α x, h1⟩ : Ioo α β) < ⟨y - kk α y, h2⟩ from hr)
  · exact coe_apply_lt_of_not_mem σ hr h2
  · exact lt_coe_apply_of_not_mem σ hr h1
  · exact hr

/-- If `y` lies in a later period window than `x`, then `extFun σ x < extFun σ y`. -/
lemma extFun_lt_extFun_of_kk_lt (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) {x y : ℝ}
    (hk : kk α x < kk α y) : extFun σ x < extFun σ y := by
  have : (kk α x : ℝ) + 1 ≤ kk α y := by exact_mod_cast hk
  linarith [extFun_window hαβ σ x, extFun_window hαβ σ y]

lemma strictMono_extFun (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) : StrictMono (extFun σ) := by
  intro x y hxy
  rcases (Int.floor_mono (sub_le_sub_right hxy.le α) : kk α x ≤ kk α y).lt_or_eq with hlt | heq
  · exact extFun_lt_extFun_of_kk_lt hαβ σ hlt
  · exact extFun_lt_extFun_of_kk_eq σ heq hxy

/-- The periodic extension of an order automorphism of `(α, β)`, `β ≤ α + 1`, as an order
automorphism of `ℝ`. -/
noncomputable def ext (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) : ℝ ≃o ℝ :=
  (strictMono_extFun hαβ σ).orderIsoOfSurjective _ fun y ↦
    ⟨extFun σ⁻¹ y, by rw [extFun_comp hαβ, mul_inv_cancel, extFun_one]⟩

lemma ext_apply (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) (x : ℝ) :
    ext hαβ σ x = extFun σ x := rfl

lemma ext_mem_L (hαβ : β ≤ α + 1) (σ : Ioo α β ≃o Ioo α β) : ext hαβ σ ∈ L :=
  fun x ↦ extFun_add_one σ x

lemma ext_mul (hαβ : β ≤ α + 1) (σ τ : Ioo α β ≃o Ioo α β) :
    ext hαβ (σ * τ) = ext hαβ σ * ext hαβ τ := by
  ext x
  simp only [RelIso.mul_apply, ext_apply]
  exact (extFun_comp hαβ σ τ x).symm

/-- Periodic extension as a group homomorphism into the group of lifts. -/
noncomputable def extHom (hαβ : β ≤ α + 1) : (Ioo α β ≃o Ioo α β) →* L where
  toFun σ := ⟨ext hαβ σ, ext_mem_L hαβ σ⟩
  map_one' := Subtype.ext (by ext x; exact extFun_one x)
  map_mul' σ τ := Subtype.ext (ext_mul hαβ σ τ)

end Lift

end HomeoCircle
