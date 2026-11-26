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

public import Mathlib.Topology.CantorBendixson
public import Mathlib.SetTheory.Ordinal.Arithmetic

/-!
# Iterated derived sets: ranks of points and embeddings

Complements to `Mathlib.Topology.CantorBendixson` for the transfinite sequence `sᵈ[a]` of
Cantor-Bendixson derivatives of a set.

## Main statements

* `CantorBendixson.exists_mem_notMem_add_one`: a point of `s` outside `sᵈ[a]` has a rank: an
  ordinal `b < a` with `x ∈ sᵈ[b]` and `x ∉ sᵈ[b + 1]`.
* `CantorBendixson.exists_nhds_inter_subset_singleton`: a point of rank `b` is isolated in
  `sᵈ[b]`.
* `CantorBendixson.image_iteratedDerivedSet_subset`: a continuous injective map sends `sᵈ[a]`
  into `(f '' s)ᵈ[a]`; `Topology.IsEmbedding.image_iteratedDerivedSet`: for an embedding the two
  sets are equal; `CantorBendixson.image_val_iteratedDerivedSet_univ`: the derivatives of a
  subspace are the derivatives of the set.
* `CantorBendixson.exists_isolated_of_iteratedDerivedSet_eq_empty`: if some derivative of `s` is
  empty, every nonempty subset of `s` has a relatively isolated point.
* `accPt_principal_inter_iff_of_mem_nhds`: intersecting with a neighbourhood of `x` does not
  change whether `x` is an accumulation point; `relDerivedSet_inter_of_isOpen`: the relative
  derived set commutes with the trace on an open set.
* `CantorBendixson.iteratedDerivedSet_inter_of_isOpen`: the derivatives of the trace of `s` on an
  open set are the traces of the derivatives;
  `Topology.IsOpenEmbedding.preimage_iteratedDerivedSet_univ`: an open embedding pulls the
  derivatives of the target back to the derivatives of the source.
* `CantorBendixson.countable_of_iteratedDerivedSet_eq_empty`: in a second-countable space, a set
  with an empty derivative is countable.
* `Ordinal.two_mul_lt_of_isSuccLimit`: `2 * a < o` for `a` below a limit ordinal `o`;
  `Ordinal.two_mul_add_two_le`: `2 * b + 2 ≤ 2 * a` for `b + 1 ≤ a`.
-/

@[expose] public section

open Set Filter Topology Order

namespace Ordinal

/-- Below a limit ordinal, doubling (`a` copies of `2`) stays below the limit. -/
theorem two_mul_lt_of_isSuccLimit {a : Ordinal} :
    ∀ {o : Ordinal}, IsSuccLimit o → a < o → 2 * a < o := by
  induction a using Ordinal.limitRecOn with
  | zero =>
    intro o _ h
    simpa using h
  | add_one a ih =>
    intro o ho h
    have h1 : 2 * a < o := ih ho ((lt_add_one a).trans h)
    have h2 : 2 * a + 2 = 2 * a + 1 + 1 := by rw [add_assoc, one_add_one_eq_two]
    rw [mul_add_one, h2]
    exact ho.add_one_lt (ho.add_one_lt h1)
  | limit a ha ih =>
    intro o _ h
    refine lt_of_le_of_lt ?_ h
    rw [mul_le_iff_of_isSuccLimit ha]
    exact fun b hb ↦ (ih b hb ha hb).le

theorem two_mul_add_two_le {a b : Ordinal} (h : b + 1 ≤ a) : 2 * b + 2 ≤ 2 * a := by
  rw [← mul_add_one]
  gcongr

end Ordinal

/- ### Accumulation points and open sets -/

section DerivedSet

variable {X : Type*} [TopologicalSpace X]

/-- Intersecting a set with a neighbourhood of `x` does not change whether `x` is an
accumulation point of it. -/
theorem accPt_principal_inter_iff_of_mem_nhds {x : X} {s U : Set X} (hU : U ∈ 𝓝 x) :
    AccPt x (𝓟 (s ∩ U)) ↔ AccPt x (𝓟 s) := by
  refine ⟨fun h ↦ h.mono (principal_mono.mpr inter_subset_left), fun h ↦ ?_⟩
  rw [accPt_iff_nhds] at h ⊢
  intro V hV
  obtain ⟨y, ⟨hyV, hy⟩, hne⟩ := h (V ∩ U) (inter_mem hV hU)
  exact ⟨y, ⟨hyV.1, hy, hyV.2⟩, hne⟩

/-- The relative derived set of the trace of `t` on an open set `U` is the trace of the relative
derived set of `t`. -/
theorem relDerivedSet_inter_of_isOpen {U : Set X} (hU : IsOpen U) (t : Set X) :
    relDerivedSet (t ∩ U) = relDerivedSet t ∩ U := by
  ext x
  simp only [relDerivedSet_apply, mem_inter_iff, mem_derivedSet]
  constructor
  · rintro ⟨h1, h2, h3⟩
    exact ⟨⟨(accPt_principal_inter_iff_of_mem_nhds (hU.mem_nhds h3)).1 h1, h2⟩, h3⟩
  · rintro ⟨⟨h1, h2⟩, h3⟩
    exact ⟨(accPt_principal_inter_iff_of_mem_nhds (hU.mem_nhds h3)).2 h1, h2, h3⟩

end DerivedSet

namespace CantorBendixson

universe u

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {s : Set X} {a : Ordinal.{u}}
  {x : X}

theorem iteratedDerivedSet_subset (s : Set X) (a : Ordinal.{u}) : sᵈ[a] ⊆ s := by
  have h := iteratedDerivedSet_antitone s (show (0 : Ordinal.{u}) ≤ a from zero_le)
  rwa [iteratedDerivedSet_zero] at h

theorem mem_iteratedDerivedSet_add_one :
    x ∈ sᵈ[a + 1] ↔ x ∈ sᵈ[a] ∧ AccPt x (𝓟 sᵈ[a]) := by
  rw [iteratedDerivedSet_succ, relDerivedSet_apply, mem_inter_iff, mem_derivedSet, and_comm]

/-- A point of `s` outside the derivative `sᵈ[a]` has a rank below `a`. -/
theorem exists_mem_notMem_add_one (hx : x ∈ s) (ha : x ∉ sᵈ[a]) :
    ∃ b < a, x ∈ sᵈ[b] ∧ x ∉ sᵈ[b + 1] := by
  obtain ⟨c, hc, hmin⟩ := WellFounded.has_min Ordinal.lt_wf {c | x ∉ sᵈ[c]} ⟨a, ha⟩
  have hlt : ∀ d < c, x ∈ sᵈ[d] := fun d hd ↦ by_contra fun h ↦ hmin d h hd
  have hca : c ≤ a := le_of_not_gt fun h ↦ ha (hlt a h)
  rcases Ordinal.zero_or_succ_or_isSuccLimit c with rfl | ⟨b, rfl⟩ | hlim
  · exact absurd (by simpa using hx) hc
  · refine ⟨b, lt_of_lt_of_le (Order.lt_succ b) hca, hlt b (Order.lt_succ b), ?_⟩
    rwa [← Order.succ_eq_add_one]
  · refine absurd ?_ hc
    rw [iteratedDerivedSet_limit hlim]
    exact mem_iInter.mpr fun d ↦ hlt d.1 d.2

/-- A point of `sᵈ[a]` outside `sᵈ[a + 1]` is isolated in `sᵈ[a]`. -/
theorem exists_nhds_inter_subset_singleton (hxa : x ∈ sᵈ[a]) (hx : x ∉ sᵈ[a + 1]) :
    ∃ U ∈ 𝓝 x, U ∩ sᵈ[a] ⊆ {x} := by
  have h : ¬ AccPt x (𝓟 sᵈ[a]) := fun h ↦ hx (mem_iteratedDerivedSet_add_one.mpr ⟨hxa, h⟩)
  rw [accPt_iff_nhds] at h
  push Not at h
  obtain ⟨U, hU, hUx⟩ := h
  exact ⟨U, hU, fun y hy ↦ hUx y hy⟩

/-- A continuous injective map sends the derivatives of `s` into the derivatives of the image. -/
theorem image_iteratedDerivedSet_subset {f : X → Y} (hf : Continuous f)
    (hinj : Function.Injective f) (s : Set X) (a : Ordinal.{u}) :
    f '' sᵈ[a] ⊆ (f '' s)ᵈ[a] := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ]
    rintro _ ⟨x, ⟨hx1, hx2⟩, rfl⟩
    exact ⟨derivedSet_mono _ _ ih (hf.image_derivedSet hinj ⟨x, hx1, rfl⟩), ih ⟨x, hx2, rfl⟩⟩
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha, iteratedDerivedSet_limit ha]
    rintro _ ⟨x, hx, rfl⟩
    exact mem_iInter.mpr fun b ↦ ih b.1 b.2 ⟨x, mem_iInter.mp hx b, rfl⟩

/-- An embedding commutes with the iterated derived sets. -/
theorem _root_.Topology.IsEmbedding.image_iteratedDerivedSet {f : X → Y} (hf : IsEmbedding f)
    (s : Set X) (a : Ordinal.{u}) : f '' sᵈ[a] = (f '' s)ᵈ[a] := by
  refine (image_iteratedDerivedSet_subset hf.continuous hf.injective s a).antisymm ?_
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ]
    rintro y ⟨hy1, hy2⟩
    obtain ⟨x, hx, rfl⟩ := ih hy2
    refine ⟨x, ⟨?_, hx⟩, rfl⟩
    rw [mem_derivedSet, accPt_iff_nhds] at hy1 ⊢
    intro U hU
    rw [hf.isInducing.nhds_eq_comap] at hU
    obtain ⟨V, hV, hVU⟩ := hU
    obtain ⟨y', ⟨hy'V, hy'⟩, hne⟩ := hy1 V hV
    obtain ⟨x', hx', rfl⟩ := ih hy'
    exact ⟨x', ⟨hVU hy'V, hx'⟩, fun h ↦ hne (h ▸ rfl)⟩
  | limit a ha ih =>
    rw [iteratedDerivedSet_limit ha, iteratedDerivedSet_limit ha]
    intro y hy
    have hpos : (0 : Ordinal.{u}) < a := ha.bot_lt
    obtain ⟨x, -, rfl⟩ := ih 0 hpos (mem_iInter.mp hy ⟨0, hpos⟩)
    refine ⟨x, mem_iInter.mpr fun b ↦ ?_, rfl⟩
    obtain ⟨x', hx', h⟩ := ih b.1 b.2 (mem_iInter.mp hy b)
    rwa [hf.injective h] at hx'

/-- The derivatives of the subspace `s` are the derivatives of the set `s`. -/
theorem image_val_iteratedDerivedSet_univ (s : Set X) (a : Ordinal.{u}) :
    Subtype.val '' (univ : Set s)ᵈ[a] = sᵈ[a] := by
  rw [IsEmbedding.subtypeVal.image_iteratedDerivedSet, image_univ, Subtype.range_coe]

/-- If some derivative of `s` is empty, then `s` is scattered: every nonempty subset of `s` has a
relatively isolated point. -/
theorem exists_isolated_of_iteratedDerivedSet_eq_empty (ha : sᵈ[a] = ∅) {t : Set X} (ht : t ⊆ s)
    (hne : t.Nonempty) : ∃ x ∈ t, ∃ U ∈ 𝓝 x, U ∩ t ⊆ {x} := by
  have hrank : ∀ y ∈ t, ∃ b, y ∈ sᵈ[b] ∧ y ∉ sᵈ[b + 1] := fun y hy ↦ by
    obtain ⟨b, -, h1, h2⟩ := exists_mem_notMem_add_one (ht hy) (a := a) (by simp [ha])
    exact ⟨b, h1, h2⟩
  obtain ⟨c, ⟨x, hxt, hx1, hx2⟩, hmin⟩ := WellFounded.has_min Ordinal.lt_wf
    {b | ∃ y ∈ t, y ∈ sᵈ[b] ∧ y ∉ sᵈ[b + 1]} (by
      obtain ⟨y, hy⟩ := hne
      obtain ⟨b, hb⟩ := hrank y hy
      exact ⟨b, y, hy, hb⟩)
  obtain ⟨U, hU, hUx⟩ := exists_nhds_inter_subset_singleton hx1 hx2
  refine ⟨x, hxt, U, hU, fun y hy ↦ hUx ⟨hy.1, ?_⟩⟩
  obtain ⟨b, hb1, hb2⟩ := hrank y hy.2
  have hcb : c ≤ b := le_of_not_gt fun h ↦ hmin b ⟨y, hy.2, hb1, hb2⟩ h
  exact iteratedDerivedSet_antitone s hcb hb1

/-- The derivatives of the trace of `s` on an open set are the traces of the derivatives. -/
theorem iteratedDerivedSet_inter_of_isOpen {U : Set X} (hU : IsOpen U) (s : Set X)
    (a : Ordinal.{u}) : (s ∩ U)ᵈ[a] = sᵈ[a] ∩ U := by
  induction a using Ordinal.limitRecOn with
  | zero => simp
  | add_one a ih =>
    rw [iteratedDerivedSet_succ, iteratedDerivedSet_succ, ih, relDerivedSet_inter_of_isOpen hU]
  | limit a ha ih =>
    have : Nonempty (Iio a) := ⟨⟨0, ha.bot_lt⟩⟩
    rw [iteratedDerivedSet_limit ha, iteratedDerivedSet_limit ha, iInter_inter]
    exact iInter_congr fun b ↦ ih b.1 b.2

/-- An open embedding pulls the derivatives of the target back to the derivatives of the
source. -/
theorem _root_.Topology.IsOpenEmbedding.preimage_iteratedDerivedSet_univ {f : X → Y}
    (hf : IsOpenEmbedding f) (a : Ordinal.{u}) :
    f ⁻¹' (univ : Set Y)ᵈ[a] = (univ : Set X)ᵈ[a] := by
  have h1 := hf.isEmbedding.image_iteratedDerivedSet univ a
  rw [image_univ] at h1
  have h2 := iteratedDerivedSet_inter_of_isOpen hf.isOpen_range univ a
  rw [univ_inter] at h2
  ext x
  constructor
  · intro hx
    have h3 : f x ∈ (range f)ᵈ[a] := by
      rw [h2]
      exact ⟨hx, mem_range_self x⟩
    rw [← h1] at h3
    obtain ⟨x', hx', h⟩ := h3
    rwa [hf.injective h] at hx'
  · intro hx
    have h3 : f x ∈ (range f)ᵈ[a] := by
      rw [← h1]
      exact ⟨x, hx, rfl⟩
    rw [h2] at h3
    exact h3.1

/-- In a second-countable space, a set with an empty iterated derived set is countable. -/
theorem countable_of_iteratedDerivedSet_eq_empty [SecondCountableTopology X] (h : sᵈ[a] = ∅) :
    s.Countable := by
  have hloc : ∀ x, x ∈ s → ∃ (b : Ordinal.{u}) (U : Set X),
      U ∈ TopologicalSpace.countableBasis X ∧ x ∈ U ∧ x ∈ sᵈ[b] ∧ U ∩ sᵈ[b] ⊆ {x} := by
    intro x hx
    obtain ⟨b, -, h1, h2⟩ := exists_mem_notMem_add_one hx (a := a) (by simp [h])
    obtain ⟨V, hV, hVx⟩ := exists_nhds_inter_subset_singleton h1 h2
    obtain ⟨U, hU, hxU, hUV⟩ := (TopologicalSpace.isBasis_countableBasis X).mem_nhds_iff.mp hV
    exact ⟨b, U, hU, hxU, h1, fun y hy ↦ hVx ⟨hUV hy.1, hy.2⟩⟩
  choose! b U hU hxU hxb hUb using hloc
  refine Set.MapsTo.countable_of_injOn (f := U) (fun x hx ↦ hU x hx) ?_
    (TopologicalSpace.countable_countableBasis X)
  intro x hx y hy hxy
  rcases le_total (b x) (b y) with hle | hle
  · have h1 : y ∈ U x ∩ sᵈ[b x] :=
      ⟨hxy ▸ hxU y hy, iteratedDerivedSet_antitone s hle (hxb y hy)⟩
    exact (hUb x hx h1).symm
  · have h1 : x ∈ U y ∩ sᵈ[b y] :=
      ⟨hxy ▸ hxU x hx, iteratedDerivedSet_antitone s hle (hxb x hx)⟩
    exact hUb y hy h1

/-- If a derivative of the space has at most one point, the next derivative is empty. -/
theorem iteratedDerivedSet_add_one_eq_empty_of_subset_singleton {p : X}
    (h : sᵈ[a] ⊆ {p}) : sᵈ[a + 1] = ∅ := by
  rw [eq_empty_iff_forall_notMem]
  intro x hx
  obtain ⟨hx1, hx2⟩ := mem_iteratedDerivedSet_add_one.mp hx
  obtain ⟨y, ⟨-, hy⟩, hne⟩ := accPt_iff_nhds.mp hx2 univ univ_mem
  exact hne ((h hy).trans (h hx1).symm)

end CantorBendixson
