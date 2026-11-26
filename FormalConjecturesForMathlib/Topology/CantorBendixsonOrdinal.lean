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

public import Mathlib.SetTheory.Cardinal.Aleph
public import Mathlib.SetTheory.Cardinal.Ordinal
public import Mathlib.Topology.CantorBendixson
public import Mathlib.Topology.Order.Compact

/-!
# Countable compact spaces of arbitrary countable Cantor–Bendixson rank

In a well-ordered type with its order topology, a point whose position `typein x` is a nonzero
multiple of `ω ^ a` lies in the `a`-th Cantor–Bendixson derivative of the space
(`CantorBendixson.typein_mem_iteratedDerivedSet_univ`). The proof uses three auxiliary lemmas:
`Ordinal.exists_mul_lt_of_lt_mul_of_isSuccLimit` (a multiple of `b` between `c` and `b * o` for a
successor limit `o`), `CantorBendixson.exists_lt_typein_eq` (every ordinal below `typein x` is the
position of a point below `x`) and `mem_derivedSet_of_forall_lt_exists_mem_Ioo` (a point
approached from the left by points of `s` lies in the derived set of `s`). Consequently the
ordinal `ω ^ a + 1` (as `Ordinal.ToType`) is a countable compact Hausdorff space whose `a`-th
derivative is nonempty for every countable ordinal `a`
(`CantorBendixson.exists_countable_compactSpace_iteratedDerivedSet_nonempty`).
-/

@[expose] public section

open Set Topology Filter Ordinal CantorBendixson Order

namespace CantorBendixson

universe u

variable {T : Type u} [LinearOrder T] [WellFoundedLT T] [TopologicalSpace T] [OrderTopology T]

local notation "τ" => Ordinal.typein (α := T) (· < ·)

/- ### Auxiliary lemmas -/

/-- If `c < b * o` with `b ≠ 0` and `o` a successor limit, then some multiple `b * d` of `b`
lies strictly between `c` and `b * o`. -/
theorem _root_.Ordinal.exists_mul_lt_of_lt_mul_of_isSuccLimit {b c o : Ordinal.{u}} (hb : b ≠ 0)
    (ho : IsSuccLimit o) (h : c < b * o) : ∃ d, c < b * d ∧ b * d < b * o :=
  ⟨succ (c / b), lt_mul_succ_div c hb,
    (mul_lt_mul_iff_right₀ (pos_iff_ne_zero.2 hb)).2 (ho.succ_lt ((lt_mul_iff_div_lt hb).1 h))⟩

omit [TopologicalSpace T] [OrderTopology T] in
/-- In a well-ordered type, every ordinal below the position of `x` is the position of some
point below `x`. -/
theorem exists_lt_typein_eq {x : T} {o : Ordinal.{u}} (h : o < τ x) : ∃ y < x, τ y = o := by
  obtain ⟨y, hy⟩ := typein_surj (α := T) (· < ·) (h.trans (typein_lt_type _ x))
  exact ⟨y, (typein_lt_typein (α := T) (· < ·)).1 (hy ▸ h), hy⟩

/-- In a linearly ordered space, a point `x` that is not minimal and is approached from the left
by points of `s` (every `l < x` is followed by a point of `s` in `(l, x)`) lies in the derived
set of `s`. -/
theorem _root_.mem_derivedSet_of_forall_lt_exists_mem_Ioo {X : Type*} [LinearOrder X]
    [TopologicalSpace X] [OrderTopology X] {s : Set X} {x : X} (hx : ∃ l, l < x)
    (h : ∀ l < x, ∃ y ∈ s, y ∈ Ioo l x) : x ∈ derivedSet s := by
  rw [mem_derivedSet, accPt_iff_nhds]
  intro U hU
  obtain ⟨l, hlx, hlU⟩ := exists_Ioc_subset_of_mem_nhds hU hx
  obtain ⟨y, hys, hly, hyx⟩ := h l hlx
  exact ⟨y, ⟨hlU ⟨hly, hyx.le⟩, hys⟩, hyx.ne⟩

/- ### Points at multiples of `ω ^ a` -/

/-- In a well-ordered space, a point whose position is a nonzero multiple of `ω ^ a` lies in the
`a`-th Cantor–Bendixson derivative of the space. -/
theorem typein_mem_iteratedDerivedSet_univ (a : Ordinal.{u}) :
    ∀ x : T, τ x ≠ 0 → ω ^ a ∣ τ x → x ∈ (univ : Set T)ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => intro x _ _; simp
  | add_one a ih =>
    rintro x hx0 ⟨k, hk⟩
    have hω : ω ^ a ≠ 0 := (opow_pos a omega0_pos).ne'
    have hk0 : k ≠ 0 := by rintro rfl; rw [mul_zero] at hk; exact hx0 hk
    have hx : τ x = ω ^ a * (ω * k) := by rw [hk, opow_add, opow_one, mul_assoc]
    rw [iteratedDerivedSet_succ]
    refine ⟨mem_derivedSet_of_forall_lt_exists_mem_Ioo ?_ fun l hlx => ?_,
      ih x hx0 (hx ▸ dvd_mul_right _ _)⟩
    · obtain ⟨y, hy, -⟩ := exists_lt_typein_eq (pos_iff_ne_zero.2 hx0)
      exact ⟨y, hy⟩
    obtain ⟨d, hld, hdx⟩ := Ordinal.exists_mul_lt_of_lt_mul_of_isSuccLimit hω
      (isSuccLimit_mul_left isSuccLimit_omega0 (pos_iff_ne_zero.2 hk0))
      (hx ▸ (typein_lt_typein (α := T) (· < ·)).2 hlx)
    obtain ⟨y, hyx, hy⟩ := exists_lt_typein_eq (hx ▸ hdx)
    refine ⟨y, ih y (hy ▸ (hld.trans_le' zero_le).ne') (hy ▸ dvd_mul_right _ _), ?_, hyx⟩
    exact (typein_lt_typein (α := T) (· < ·)).1 (hy ▸ hld)
  | limit a ha ih =>
    intro x hx0 hdvd
    rw [iteratedDerivedSet_limit ha, mem_iInter]
    intro b
    exact ih b b.2 x hx0 (dvd_trans (opow_dvd_opow ω b.2.le) hdvd)


/-- A well-ordered type with a greatest element is compact in its order topology. -/
theorem compactSpace_of_wellFoundedLT_of_isMax {m : T} (hm : IsMax m) : CompactSpace T := by
  have hne : Nonempty T := ⟨m⟩
  let : OrderBot T := WellFoundedLT.toOrderBot T
  let := WellFoundedLT.conditionallyCompleteLinearOrderBot T
  refine ⟨?_⟩
  have : (univ : Set T) = Icc ⊥ m := by
    ext x; simp [hm.isTop x]
  rw [this]; exact isCompact_Icc

/-- If some point of a well-ordered space sits at position `ω ^ a`, the `a`-th Cantor–Bendixson
derivative of the space is nonempty. -/
theorem iteratedDerivedSet_univ_nonempty_of_typein {x : T} {a : Ordinal.{u}}
    (hx : τ x = ω ^ a) : ((univ : Set T)ᵈ[a]).Nonempty :=
  ⟨x, typein_mem_iteratedDerivedSet_univ a x (hx ▸ (opow_pos a omega0_pos).ne') (hx ▸ dvd_rfl)⟩

universe v

open Cardinal

/-- For every countable ordinal `a` there is a countable compact Hausdorff space whose `a`-th
Cantor–Bendixson derivative is nonempty: the ordinal `ω ^ a + 1` with its order topology. -/
theorem exists_countable_compactSpace_iteratedDerivedSet_nonempty {a : Ordinal.{v}}
    (ha : a < ω₁) : ∃ (K : Type v) (_ : TopologicalSpace K), CompactSpace K ∧ T2Space K ∧
      Countable K ∧ ((univ : Set K)ᵈ[a]).Nonempty := by
  set o : Ordinal.{v} := ω ^ a + 1
  let : TopologicalSpace o.ToType := Preorder.topology _
  have : OrderTopology o.ToType := ⟨rfl⟩
  have hlt : ω ^ a < typeLT o.ToType := by rw [type_toType]; exact lt_add_one _
  obtain ⟨m, hm⟩ := typein_surj (α := o.ToType) (· < ·) hlt
  have hmax : IsMax m := by
    intro y hy
    by_contra h
    have h1 := (typein_lt_typein (α := o.ToType) (· < ·)).2 (lt_of_not_ge h)
    have h2 := typein_lt_type (α := o.ToType) (· < ·) y
    rw [type_toType, hm] at *
    exact absurd (Order.add_one_le_of_lt h1) (not_le.2 h2)
  refine ⟨o.ToType, inferInstance, compactSpace_of_wellFoundedLT_of_isMax hmax, inferInstance,
    ?_, iteratedDerivedSet_univ_nonempty_of_typein hm⟩
  rw [← Cardinal.mk_le_aleph0_iff, Cardinal.mk_toType]
  rw [← ord_aleph, lt_ord] at ha
  have hc : a.card ≤ ℵ₀ := by
    rw [← Order.lt_succ_iff, Cardinal.succ_aleph0]; simpa using ha
  have hp : (ω ^ a).card ≤ ℵ₀ :=
    (card_opow_le ω a).trans (max_le le_rfl (max_le (by simp) hc))
  have h1 : (1 : Ordinal.{v}).card ≤ ℵ₀ := by rw [card_one]; exact one_le_aleph0
  rw [card_add]; exact add_le_aleph0.2 ⟨hp, h1⟩

end CantorBendixson
