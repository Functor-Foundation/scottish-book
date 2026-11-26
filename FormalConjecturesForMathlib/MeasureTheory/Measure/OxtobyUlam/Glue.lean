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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Boxes
public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Compose

/-!
# Gluing local homeomorphisms over the boxes of one level

For homeomorphisms `g s` that are the identity off the open boxes of level `K`, the composite `G`
over the words of length `K` agrees with `g t` on the closed box of `t`, fixes the boundary of every
box of level at most `K`, and maps every such box onto itself.
-/

@[expose] public section

open Set Function

namespace OxtobyUlam

variable {n : ℕ} [NeZero n] {cut : List Bool → ℝ} {K : ℕ}

theorem box_congr {cut' : List Bool → ℝ} (h : ∀ s : List Bool, s.length < K → cut' s = cut s) :
    ∀ s : List Bool, s.length ≤ K → box (n := n) cut' s = box cut s
  | [], _ => rfl
  | b :: s, hs => by
    have hs' : s.length < K := by simpa using hs
    simp only [box]
    rw [box_congr h s hs'.le, h s hs']

/-- An open box of a deeper level lies in the open box of its ancestor or misses the other box. -/
theorem box_ioo_subset_or_disjoint (h : Valid (n := n) cut K) {s t : List Bool}
    (hst : s.length ≤ t.length) (ht : t.length ≤ K) :
    (box (n := n) cut t).ioo ⊆ (box cut s).ioo ∨ Disjoint (box (n := n) cut s).set (box cut t).ioo := by
  set u := t.drop (t.length - s.length) with hu
  have hul : u.length = s.length := by simp [hu]; omega
  have hsub : (box (n := n) cut t).ioo ⊆ (box cut u).ioo := by
    have ht' : t = t.take (t.length - s.length) ++ u := (List.take_append_drop _ _).symm
    have hle : (t.take (t.length - s.length) ++ u).length ≤ K := by rw [← ht']; exact ht
    have := box_ioo_subset_of_suffix h (s := u) (t.take (t.length - s.length)) hle
    rw [← ht'] at this
    exact this
  by_cases hus : u = s
  · exact Or.inl (hus ▸ hsub)
  · right
    have hd := box_ioo_disjoint h s u hul.symm (hul ▸ hst.trans ht) (Ne.symm hus)
    exact (BoxC.disjoint_set_ioo (box_lt h s (hst.trans ht)) hd).mono_right hsub

section Glue

variable (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
  (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)

/-- The glued homeomorphism. -/
noncomputable def glue (K : ℕ) : (Fin n → ℝ) ≃ₜ (Fin n → ℝ) := compList ((words K).map g)

include hfix in
theorem maps_ioo {s : List Bool} (hs : s.length = K) {x : Fin n → ℝ}
    (hx : x ∈ (box (n := n) cut s).ioo) : g s x ∈ (box (n := n) cut s).ioo := by
  by_contra h
  have := hfix s hs (g s x) h
  exact h (by rw [(g s).injective this]; exact hx)

include hfix in
theorem glue_apply_of_not_mem {x : Fin n → ℝ}
    (hx : ∀ t : List Bool, t.length = K → x ∉ (box (n := n) cut t).ioo) : glue g K x = x :=
  compList_apply_of_forall_not_mem (fun t ↦ (box (n := n) cut t).ioo) g (words K)
    (fun t ht ↦ hfix t (mem_words.1 ht)) x fun t ht ↦ hx t (mem_words.1 ht)

include hfix in
theorem glue_apply_of_mem_ioo (h : Valid (n := n) cut K) {t : List Bool} (ht : t.length = K)
    {x : Fin n → ℝ} (hx : x ∈ (box (n := n) cut t).ioo) : glue g K x = g t x :=
  compList_apply_of_mem (fun t ↦ (box (n := n) cut t).ioo) g (words K)
    (fun t ht ↦ hfix t (mem_words.1 ht)) (fun _ ht _ hx ↦ maps_ioo g hfix (mem_words.1 ht) hx)
    (nodup_words K) ((nodup_words K).pairwise_of_forall_ne fun s hs t ht hst ↦
      box_ioo_disjoint h s t ((mem_words.1 hs).trans (mem_words.1 ht).symm)
        (mem_words.1 ht).le hst) t (mem_words.2 ht) x hx

include hfix in
/-- On the closed box of `t` the glued map agrees with `g t`. -/
theorem glue_apply_of_mem (h : Valid (n := n) cut K) {t : List Bool} (ht : t.length = K)
    {x : Fin n → ℝ} (hx : x ∈ (box (n := n) cut t).set) : glue g K x = g t x := by
  by_cases hxi : x ∈ (box (n := n) cut t).ioo
  · exact glue_apply_of_mem_ioo g hfix h ht hxi
  · rw [hfix t ht x hxi]
    refine glue_apply_of_not_mem g hfix fun u hu hxu ↦ ?_
    exact Set.disjoint_left.1 (box_bdry_disjoint_ioo h (s := t) (t := u) (by omega) hu.le)
      ⟨hx, hxi⟩ hxu

include hfix in
/-- The glued map fixes the boundary of every box of level at most `K`. -/
theorem glue_apply_of_mem_bdry (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K)
    {x : Fin n → ℝ} (hx : x ∈ (box (n := n) cut s).bdry) : glue g K x = x :=
  glue_apply_of_not_mem g hfix fun u hu hxu ↦
    Set.disjoint_left.1 (box_bdry_disjoint_ioo h (s := s) (t := u) (by omega) hu.le) hx hxu

include hfix in
theorem glue_symm_apply_of_mem_bdry (h : Valid (n := n) cut K) {s : List Bool}
    (hs : s.length ≤ K) {x : Fin n → ℝ} (hx : x ∈ (box (n := n) cut s).bdry) :
    (glue g K).symm x = x := by
  rw [Homeomorph.symm_apply_eq, glue_apply_of_mem_bdry g hfix h hs hx]

include hfix in
/-- `g t` maps the closed box of `t` into itself. -/
theorem maps_set {t : List Bool} (ht : t.length = K) {x : Fin n → ℝ}
    (hx : x ∈ (box (n := n) cut t).set) : g t x ∈ (box (n := n) cut t).set := by
  by_cases hxi : x ∈ (box (n := n) cut t).ioo
  · exact BoxC.ioo_subset_set _ (maps_ioo g hfix ht hxi)
  · rw [hfix t ht x hxi]; exact hx

include hfix in
/-- The glued map sends every box of level at most `K` into itself. -/
theorem glue_mapsTo (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K)
    {x : Fin n → ℝ} (hx : x ∈ (box (n := n) cut s).set) : glue g K x ∈ (box (n := n) cut s).set := by
  by_cases hin : ∃ t : List Bool, t.length = K ∧ x ∈ (box (n := n) cut t).ioo
  · obtain ⟨t, ht, hxt⟩ := hin
    rw [glue_apply_of_mem_ioo g hfix h ht hxt]
    rcases box_ioo_subset_or_disjoint h (s := s) (t := t) (by omega) ht.le with hsub | hd
    · exact BoxC.ioo_subset_set _ (hsub (maps_ioo g hfix ht hxt))
    · exact absurd hxt (Set.disjoint_left.1 hd hx)
  · push Not at hin
    rw [glue_apply_of_not_mem g hfix fun t ht ↦ hin t ht]
    exact hx

include hfix in
/-- The inverse of the glued map sends every box of level at most `K` into itself. -/
theorem glue_symm_mapsTo (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K)
    {y : Fin n → ℝ} (hy : y ∈ (box (n := n) cut s).set) :
    (glue g K).symm y ∈ (box (n := n) cut s).set := by
  set x := (glue g K).symm y with hxdef
  have hyx : glue g K x = y := by simp [hxdef]
  by_cases hin : ∃ t : List Bool, t.length = K ∧ x ∈ (box (n := n) cut t).ioo
  · obtain ⟨t, ht, hxt⟩ := hin
    have hyt : y ∈ (box (n := n) cut t).ioo := by
      rw [← hyx, glue_apply_of_mem_ioo g hfix h ht hxt]; exact maps_ioo g hfix ht hxt
    rcases box_ioo_subset_or_disjoint h (s := s) (t := t) (by omega) ht.le with hsub | hd
    · exact BoxC.ioo_subset_set _ (hsub hxt)
    · exact absurd hyt (Set.disjoint_left.1 hd hy)
  · push Not at hin
    rw [← hyx, glue_apply_of_not_mem g hfix fun t ht ↦ hin t ht] at hy
    exact hy

include hfix in
theorem glue_image (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K) :
    glue g K '' (box (n := n) cut s).set = (box (n := n) cut s).set := by
  refine Subset.antisymm (image_subset_iff.2 fun x hx ↦ glue_mapsTo g hfix h hs hx)
    fun y hy ↦ ⟨(glue g K).symm y, glue_symm_mapsTo g hfix h hs hy, by simp⟩

include hfix in
theorem glue_symm_image (h : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K) :
    (glue g K).symm '' (box (n := n) cut s).set = (box (n := n) cut s).set := by
  conv_lhs => rw [← glue_image g hfix h hs]
  rw [← image_comp]
  simp

include hfix in
/-- Inside a box of level `K` the glued map has the same preimages as the local map. -/
theorem glue_preimage_eq (h : Valid (n := n) cut K) {t : List Bool} (ht : t.length = K)
    {S : Set (Fin n → ℝ)} (hS : S ⊆ (box (n := n) cut t).set) :
    glue g K ⁻¹' S = g t ⁻¹' S := by
  ext x
  constructor
  · intro hx
    have hxt : x ∈ (box (n := n) cut t).set := by
      have := glue_symm_mapsTo g hfix h ht.le (hS hx)
      simpa using this
    show g t x ∈ S
    rw [← glue_apply_of_mem g hfix h ht hxt]; exact hx
  · intro hx
    have hxt : x ∈ (box (n := n) cut t).set := by
      by_cases hxi : x ∈ (box (n := n) cut t).ioo
      · exact BoxC.ioo_subset_set _ hxi
      · have := hS hx
        change g t x ∈ _ at this
        rwa [hfix t ht x hxi] at this
    show glue g K x ∈ S
    rw [glue_apply_of_mem g hfix h ht hxt]; exact hx

include hfix in
theorem glue_apply_eq_self_of_not_mem_cube (h : Valid (n := n) cut K) {x : Fin n → ℝ}
    (hx : x ∉ (box (n := n) cut []).ioo) : glue g K x = x :=
  glue_apply_of_not_mem g hfix fun t ht hxt ↦ hx <|
    box_ioo_subset_of_suffix h (s := []) t (by simpa using ht.le) (by simpa using hxt)

include hfix in
theorem preimage_set_eq {t : List Bool} (ht : t.length = K) :
    g t ⁻¹' (box (n := n) cut t).set = (box (n := n) cut t).set := by
  ext x
  constructor
  · intro hx
    by_cases hxi : x ∈ (box (n := n) cut t).ioo
    · exact BoxC.ioo_subset_set _ hxi
    · have : g t x ∈ (box (n := n) cut t).set := hx
      rwa [hfix t ht x hxi] at this
  · intro hx; exact maps_set g hfix ht hx

end Glue

end OxtobyUlam
