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
import FormalConjectures.ScottishBook.«31»

/-!
# Scottish Book Problem 31: connected and simple compact groups

In a compact Hausdorff group a conjugacy class is compact, and conjugations act transitively on it
by homeomorphisms of the group. Hence a conjugacy class with an interior point is open and closed.
In a connected group it is then the whole group, so the group is trivial. An infinite simple compact
group is connected: otherwise it is totally disconnected, has a proper open normal subgroup, and so
is discrete and finite.
-/

namespace Funktor.Open.P31

open ScottishBook31 Set

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem conjClass_eq_range (g : G) : {h | IsConj g h} = range fun x : G ↦ x * g * x⁻¹ := by
  ext h
  exact isConj_iff

theorem isClosed_conjClass [CompactSpace G] [T2Space G] (g : G) : IsClosed {h | IsConj g h} := by
  rw [conjClass_eq_range]
  exact (isCompact_range (by fun_prop)).isClosed

/-- A conjugacy class with an interior point is open. -/
theorem isOpen_conjClass_of_interior (g : G) (h : (interior {h | IsConj g h}).Nonempty) :
    IsOpen {h | IsConj g h} := by
  obtain ⟨y, hy⟩ := h
  rw [← subset_interior_iff_isOpen]
  intro z hz
  have hyc' : y ∈ {h | IsConj g h} := interior_subset hy
  have hyc : IsConj g y := hyc'
  -- `z = w * y * w⁻¹`
  obtain ⟨w, hw⟩ := isConj_iff.mp (hyc.symm.trans hz)
  let e : G ≃ₜ G := (Homeomorph.mulLeft w).trans (Homeomorph.mulRight w⁻¹)
  have he : e '' {h | IsConj g h} = {h | IsConj g h} := by
    ext u
    constructor
    · rintro ⟨v, hv, rfl⟩
      exact IsConj.trans hv (isConj_iff.mpr ⟨w, rfl⟩)
    · intro hu
      refine ⟨w⁻¹ * u * w, IsConj.trans hu (isConj_iff.mpr ⟨w⁻¹, by simp⟩), ?_⟩
      simp [e, mul_assoc]
  have : e y ∈ interior (e '' {h | IsConj g h}) := by
    rw [← e.image_interior]
    exact mem_image_of_mem _ hy
  rw [he] at this
  have hez : e y = z := by simpa [e] using hw
  rwa [hez] at this

/-- In a nontrivial connected compact Hausdorff group conjugacy classes are nowhere dense. -/
theorem isNowhereDense_conjClass [CompactSpace G] [T2Space G] [ConnectedSpace G] [Nontrivial G]
    (g : G) : IsNowhereDense {h | IsConj g h} := by
  rw [(isClosed_conjClass g).isNowhereDense_iff]
  by_contra hne
  have hopen := isOpen_conjClass_of_interior g (nonempty_iff_ne_empty.mpr hne)
  have huniv : {h | IsConj g h} = univ :=
    IsClopen.eq_univ ⟨isClosed_conjClass g, hopen⟩ ⟨g, IsConj.refl g⟩
  have h1 : (1 : G) ∈ {h | IsConj g h} := by rw [huniv]; exact mem_univ _
  have hg : g = 1 := isConj_one_left.mp h1
  obtain ⟨x, hx⟩ := exists_ne (1 : G)
  have hx' : x ∈ {h | IsConj g h} := by rw [huniv]; exact mem_univ _
  have hx'' : IsConj g x := hx'
  rw [hg] at hx''
  exact hx (isConj_one_right.mp hx'')

/-- The connected case, as stated in `FormalConjectures/ScottishBook/31.lean`. -/
theorem connected : type_of% @scottish_book_31.variants.connected := by
  intro G _ _ _ _ _ _ g
  exact (isNowhereDense_conjClass g).isMeagre

/-- An infinite simple compact Hausdorff group is connected. -/
theorem connectedSpace_of_simple [CompactSpace G] [T2Space G] [IsSimpleGroup G] [Infinite G] :
    ConnectedSpace G := by
  have hnorm : (Subgroup.connectedComponentOfOne G).Normal := ⟨fun n hn x ↦ by
    have hc : Continuous fun y : G ↦ x * y * x⁻¹ := by fun_prop
    have h := hc.image_connectedComponent_subset (1 : G) (mem_image_of_mem _ hn)
    have h' : x * n * x⁻¹ ∈ connectedComponent (1 : G) := by simpa using h
    exact h'⟩
  rcases hnorm.eq_bot_or_eq_top with hbot | htop
  · exfalso
    have hcc : connectedComponent (1 : G) = {1} :=
      congrArg (fun H : Subgroup G ↦ (H : Set G)) hbot
    have : TotallyDisconnectedSpace G := totallyDisconnectedSpace_iff_connectedComponent_one.mpr hcc
    obtain ⟨x, hx⟩ := exists_ne (1 : G)
    obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one
      (isOpen_compl_singleton (x := x)) (show (1 : G) ∈ ({x} : Set G)ᶜ from fun h ↦ hx h.symm)
    have hNbot : N.toSubgroup = ⊥ := by
      rcases (inferInstance : N.toSubgroup.Normal).eq_bot_or_eq_top with h | h
      · exact h
      · exfalso
        have hxN : x ∈ N.toSubgroup := by rw [h]; exact Subgroup.mem_top x
        exact hN hxN rfl
    have hopen : IsOpen ({1} : Set G) := by
      have h := N.toOpenSubgroup.isOpen
      have hset : (N.toOpenSubgroup : Set G) = {1} :=
        congrArg (fun H : Subgroup G ↦ (H : Set G)) hNbot
      rwa [hset] at h
    have := discreteTopology_of_isOpen_singleton_one hopen
    have hfin : Finite G := finite_of_compact_of_discrete
    exact not_finite G
  · exact connectedSpace_iff_connectedComponent.mpr
      ⟨1, congrArg (fun H : Subgroup G ↦ (H : Set G)) htop⟩

/-- The simple case, as stated in `FormalConjectures/ScottishBook/31.lean`. -/
theorem simple : type_of% @scottish_book_31.variants.simple := by
  intro G _ _ _ _ _ _ g
  have : ConnectedSpace G := connectedSpace_of_simple
  exact (isNowhereDense_conjClass g).isMeagre

end Funktor.Open.P31
