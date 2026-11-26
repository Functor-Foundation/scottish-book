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

public import Mathlib.Topology.MetricSpace.Thickening
public import Mathlib.Order.Filter.Finite

/-!
# Disjoint open covers of finite families of compact sets

If in a finite family of compact sets of diameter at most `δ` the relation "meets" is transitive,
then on the nonempty members it is an equivalence relation, its classes have disjoint compact
unions, and small thickenings of these unions give a cover of the union of the family by open
sets, any two points of each at distance less than `4 δ`, any two of the open sets equal or
disjoint (an empty member gets the empty set).

## Main results

* `Metric.eventually_disjoint_thickening_of_isCompact`: in a finite family of compact sets, all
  small enough thickenings of disjoint members are disjoint.
* `Metric.dist_lt_of_mem_thickening_of_meets`: a bound on distances between points of the
  thickenings of two sets of bounded diameter which both meet a third one.
* `Set.iUnion_eq_or_disjoint_of_trans`: unions of a family over the classes of a symmetric and
  transitive relation are equal or disjoint, if unrelated members are disjoint.
* `Metric.exists_open_cover_of_inter_trans`.

Used in the proof of the square case of Scottish Book Problem 137 (`Funktor/P137/Grid.lean`).
-/

@[expose] public section

open Set Metric Filter Topology

/-- In a finite family of compact sets, all small enough thickenings of disjoint members are
disjoint. -/
theorem Metric.eventually_disjoint_thickening_of_isCompact {X : Type*} [EMetricSpace X]
    {ι : Type*} [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ i j, Disjoint (K i) (K j) →
      Disjoint (thickening r (K i)) (thickening r (K j)) := by
  refine eventually_all.2 fun i ↦ eventually_all.2 fun j ↦ ?_
  by_cases hij : Disjoint (K i) (K j)
  · obtain ⟨r₀, hr₀, h⟩ := hij.exists_thickenings (hK i) (hK j).isClosed
    filter_upwards [Ioo_mem_nhdsGT hr₀] with r hr _
    exact h.mono (thickening_mono hr.2.le _) (thickening_mono hr.2.le _)
  · exact Eventually.of_forall fun _ h ↦ absurd h hij

/-- If two sets `A` and `B` both meet a set `C`, and all three have diameter at most `δ`, then
points of the `r`-thickenings of `A` and `B` are at distance less than `2 r + 3 δ`. -/
theorem Metric.dist_lt_of_mem_thickening_of_meets {X : Type*} [PseudoMetricSpace X]
    {A B C : Set X} {δ r : ℝ} (hA : ∀ x ∈ A, ∀ y ∈ A, dist x y ≤ δ)
    (hB : ∀ x ∈ B, ∀ y ∈ B, dist x y ≤ δ) (hC : ∀ x ∈ C, ∀ y ∈ C, dist x y ≤ δ)
    (hCA : (C ∩ A).Nonempty) (hCB : (C ∩ B).Nonempty) {x y : X} (hx : x ∈ thickening r A)
    (hy : y ∈ thickening r B) : dist x y < 2 * r + 3 * δ := by
  obtain ⟨x', hx', hxx'⟩ := mem_thickening_iff.1 hx
  obtain ⟨y', hy', hyy'⟩ := mem_thickening_iff.1 hy
  obtain ⟨p, hpC, hpA⟩ := hCA
  obtain ⟨q, hqC, hqB⟩ := hCB
  have h1 := hA _ hx' _ hpA
  have h2 := hC _ hpC _ hqC
  have h3 := hB _ hqB _ hy'
  have h4 : dist y' y < r := by rw [dist_comm]; exact hyy'
  linarith [dist_triangle x x' y, dist_triangle x' p y, dist_triangle p q y,
    dist_triangle q y' y]

/-- If `R` is symmetric and transitive and members `V k`, `V l` with `¬ R k l` are disjoint, then
the unions of `V` over the `R`-classes of any two indices are equal or disjoint. -/
theorem Set.iUnion_eq_or_disjoint_of_trans {α ι : Type*} {R : ι → ι → Prop} {V : ι → Set α}
    (hsymm : ∀ i j, R i j → R j i) (htrans : ∀ i j l, R i j → R j l → R i l)
    (hV : ∀ k l, ¬ R k l → Disjoint (V k) (V l)) (i j : ι) :
    (⋃ k, ⋃ (_ : R i k), V k) = (⋃ k, ⋃ (_ : R j k), V k) ∨
      Disjoint (⋃ k, ⋃ (_ : R i k), V k) (⋃ k, ⋃ (_ : R j k), V k) := by
  by_cases hij : R i j
  · left
    have key : ∀ k, R i k ↔ R j k := fun k ↦
      ⟨fun h ↦ htrans _ _ _ (hsymm _ _ hij) h, fun h ↦ htrans _ _ _ hij h⟩
    simp_rw [key]
  · right
    simp only [disjoint_iUnion_left, disjoint_iUnion_right]
    exact fun k hjk l hil ↦ hV l k fun hlk ↦
      hij (htrans _ _ _ hil (htrans _ _ _ hlk (hsymm _ _ hjk)))

/-- A finite family of compact sets of diameter at most `δ`, in which "meets" is transitive, is
covered by open sets of diameter less than `4 δ`, any two of which are equal or disjoint. -/
theorem Metric.exists_open_cover_of_inter_trans {X : Type*} [MetricSpace X] {ι : Type*}
    [Finite ι] {K : ι → Set X} (hK : ∀ i, IsCompact (K i)) {δ : ℝ} (hδ : 0 < δ)
    (hdiam : ∀ i, ∀ x ∈ K i, ∀ y ∈ K i, dist x y ≤ δ)
    (htrans : ∀ i j l, (K i ∩ K j).Nonempty → (K j ∩ K l).Nonempty → (K i ∩ K l).Nonempty) :
    ∃ U : ι → Set X, (∀ i, IsOpen (U i)) ∧ (∀ i, K i ⊆ U i) ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 4 * δ) ∧ ∀ i j, U i = U j ∨ Disjoint (U i) (U j) := by
  obtain ⟨r, ⟨hdisj, hrδ⟩, hr⟩ := (((eventually_disjoint_thickening_of_isCompact hK).and
    (Ioo_mem_nhdsGT (half_pos hδ))).and self_mem_nhdsWithin).exists
  replace hrδ : r < δ / 2 := hrδ.2
  refine ⟨fun i ↦ ⋃ j, ⋃ (_ : (K i ∩ K j).Nonempty), thickening r (K j), fun i ↦
    isOpen_iUnion fun j ↦ isOpen_iUnion fun _ ↦ isOpen_thickening, fun i x hx ↦
    mem_iUnion₂.2 ⟨i, ⟨x, hx, hx⟩, self_subset_thickening hr _ hx⟩, fun i x hx y hy ↦ ?_,
    Set.iUnion_eq_or_disjoint_of_trans (fun i j h ↦ by rwa [inter_comm]) htrans
      fun k l h ↦ hdisj k l (disjoint_iff_inter_eq_empty.2 (not_nonempty_iff_eq_empty.1 h))⟩
  obtain ⟨j, hij, hxj⟩ := mem_iUnion₂.1 hx
  obtain ⟨l, hil, hyl⟩ := mem_iUnion₂.1 hy
  linarith [dist_lt_of_mem_thickening_of_meets (hdiam j) (hdiam l) (hdiam i) hij hil hxj hyl]
