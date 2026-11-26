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

public import Mathlib.Topology.Order.Compact

/-!
# Components of open sets in a conditionally complete linear order

A point `x` of an open set `s` lies in a maximal open interval `(a, b) ⊆ s` whose endpoints are
not in `s`, provided `s` misses a point `c ≤ x` and a point `d ≥ x`; then `c ≤ a` and `b ≤ d`.
The endpoints are `a = sSup (Iic x ∩ sᶜ)` and `b = sInf (Ici x ∩ sᶜ)`, attained because these
sets are closed and nonempty.

## Main results

* `IsOpen.exists_Ioo_subset_of_mem`: the component `(a, b)` of `s` through `x`.
-/

@[expose] public section

open Set

namespace IsOpen

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [TopologicalSpace α] [OrderTopology α]

/-- A point `x` of an open set `s` of a conditionally complete linear order, with points outside
`s` at `c ≤ x` and `d ≥ x`, lies in a component `(a, b)` of `s`: `Ioo a b ⊆ s`, the endpoints are
not in `s`, and `c ≤ a < x < b ≤ d`. -/
theorem exists_Ioo_subset_of_mem {s : Set α} (hs : IsOpen s) {c d x : α} (hx : x ∈ s)
    (hcx : c ≤ x) (hc : c ∉ s) (hxd : x ≤ d) (hd : d ∉ s) :
    ∃ a b, c ≤ a ∧ a < x ∧ x < b ∧ b ≤ d ∧ Ioo a b ⊆ s ∧ a ∉ s ∧ b ∉ s := by
  set L := Iic x ∩ sᶜ
  set R := Ici x ∩ sᶜ
  have hcL : c ∈ L := ⟨hcx, hc⟩
  have hdR : d ∈ R := ⟨hxd, hd⟩
  have hLb : BddAbove L := ⟨x, fun _ h ↦ h.1⟩
  have hRb : BddBelow R := ⟨x, fun _ h ↦ h.1⟩
  have haL : sSup L ∈ L := (isClosed_Iic.inter hs.isClosed_compl).csSup_mem ⟨c, hcL⟩ hLb
  have hbR : sInf R ∈ R := (isClosed_Ici.inter hs.isClosed_compl).csInf_mem ⟨d, hdR⟩ hRb
  have hax : sSup L < x := lt_of_le_of_ne (show sSup L ≤ x from haL.1) fun h ↦ haL.2 (h ▸ hx)
  have hxb : x < sInf R := lt_of_le_of_ne' (show x ≤ sInf R from hbR.1) fun h ↦ hbR.2 (h ▸ hx)
  refine ⟨sSup L, sInf R, le_csSup hLb hcL, hax, hxb, csInf_le hRb hdR, fun y hy ↦ ?_,
    haL.2, hbR.2⟩
  by_contra hys
  rcases le_total y x with hyx | hxy
  · exact absurd (le_csSup hLb ⟨hyx, hys⟩) (not_le.2 hy.1)
  · exact absurd (csInf_le hRb ⟨hxy, hys⟩) (not_le.2 hy.2)

end IsOpen
