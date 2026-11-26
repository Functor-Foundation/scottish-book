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

public import Mathlib.Topology.MetricSpace.Closeds
public import Mathlib.Topology.Sets.VietorisTopology
public import Mathlib.Topology.Baire.Lemmas
public import Mathlib.Topology.Baire.LocallyCompactRegular

/-!
# Closed totally disconnected sets mapping onto the image (Kelley's category argument)

Let `f : X → Y` be continuous on a compact metric space. In the hyperspace of nonempty
compact subsets of `X` (Vietoris topology, equal to the Hausdorff metric topology), the sets `K`
with `f '' K = range f` form a closed, hence compact and Baire, subspace `𝒜`. For each `n`, the
members of `𝒜` covered by finitely many open sets in each of which any two points are at distance
less than `1 / (n + 1)`, any two of the open sets equal or disjoint, form an open subset of `𝒜`.
If these open sets are dense, their intersection is nonempty, and its members are closed totally
disconnected sets mapping onto `range f`.

This is the argument of J. L. Kelley, *Hyperspaces of a continuum*, Trans. Amer. Math. Soc. 52
(1942), 22–36, Theorem 7.2 (attributed there to S. Eilenberg and L. Zippin). Kelley's dense open
sets are those of compact sets with all components of diameter less than `ε`; we use disjoint
open covers instead, which makes openness immediate.

## Main results

* `TopologicalSpace.NonemptyCompacts.isClosed_setOf_image_eq_range`: the compact sets mapped onto
  `range f` form a closed subset of the hyperspace.
* `IsPreconnected.subset_of_forall_eq_or_disjoint`, `isTotallyDisconnected_of_forall_cover`:
  fine covers by open sets that are pairwise equal or disjoint force total disconnectedness.
* `TopologicalSpace.NonemptyCompacts.isOpen_setOf_exists_isOpen_cover`: the compact sets covered
  by a family of open sets with a fixed property form an open subset of the hyperspace.
* `TopologicalSpace.NonemptyCompacts.dense_setOf_of_forall_exists_hausdorffDist_lt`: members of
  a set `𝒜` of compact sets with a property `p` are dense in `𝒜` if they approximate every member
  of `𝒜` in the Hausdorff distance.
* `TopologicalSpace.NonemptyCompacts.exists_mem_forall_of_forall_exists_hausdorffDist_lt`: the
  Baire category step in a closed set of compact sets.
* `exists_isTotallyDisconnected_image_eq_range`.

Used in the proof of the square case of Scottish Book Problem 137 (`Funktor/ScottishBook137.lean`).
-/

@[expose] public section

open Set Metric TopologicalSpace

/-- The nonempty compact sets that a continuous map into a `T₁` space sends onto its range form a
closed set of the hyperspace. -/
theorem TopologicalSpace.NonemptyCompacts.isClosed_setOf_image_eq_range {X Y : Type*}
    [MetricSpace X] [TopologicalSpace Y] [T1Space Y] {f : X → Y} (hf : Continuous f) :
    IsClosed {K : NonemptyCompacts X | f '' K = range f} := by
  have : {K : NonemptyCompacts X | f '' K = range f} =
      ⋂ t ∈ range f, {K : NonemptyCompacts X | (↑K ∩ f ⁻¹' {t}).Nonempty} := by
    ext K
    simp [← (image_subset_range f K).ge_iff_eq, range_subset_iff, Set.Nonempty]
  rw [this]
  exact isClosed_biInter fun t _ ↦
    NonemptyCompacts.isClosed_inter_nonempty_of_isClosed (isClosed_singleton.preimage hf)

/-- A preconnected set covered by open sets `U j`, any two of them equal or disjoint, lies in
every `U i` that it meets. -/
theorem IsPreconnected.subset_of_forall_eq_or_disjoint {X ι : Type*} [TopologicalSpace X]
    {U : ι → Set X} (hU : ∀ i, IsOpen (U i)) (hij : ∀ i j, U i = U j ∨ Disjoint (U i) (U j))
    {t : Set X} (ht : IsPreconnected t) (htU : t ⊆ ⋃ i, U i) {i : ι} (hti : (t ∩ U i).Nonempty) :
    t ⊆ U i := by
  refine ht.subset_left_of_subset_union (hU i)
    (isOpen_iUnion fun j ↦ isOpen_iUnion fun (_ : Disjoint (U j) (U i)) ↦ hU j) ?_ ?_ hti
  · rw [Set.disjoint_right]
    intro z hz hzi
    obtain ⟨j, hj, hzj⟩ := mem_iUnion₂.1 hz
    exact Set.disjoint_left.1 hj hzj hzi
  · intro z hz
    obtain ⟨j, hzj⟩ := mem_iUnion.1 (htU hz)
    rcases hij j i with h | h
    · exact Or.inl (h ▸ hzj)
    · exact Or.inr (mem_iUnion₂.2 ⟨j, h, hzj⟩)

/-- A set of a metric space which, for every `n`, is covered by open sets of diameter less than
`1 / (n + 1)`, any two of them equal or disjoint, is totally disconnected. -/
theorem isTotallyDisconnected_of_forall_cover {X : Type*} [MetricSpace X] {K : Set X}
    (h : ∀ n : ℕ, ∃ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) ∧ K ⊆ ⋃ i, U i ∧
      (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / (n + 1)) ∧
        ∀ i j, U i = U j ∨ Disjoint (U i) (U j)) :
    IsTotallyDisconnected K := by
  intro t htK ht x hx y hy
  by_contra hxy
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt (dist_pos.2 hxy)
  obtain ⟨ι, U, hU, hKU, hd, hij⟩ := h n
  obtain ⟨i, hxi⟩ := mem_iUnion.1 (hKU (htK hx))
  exact (hd i x hxi y (ht.subset_of_forall_eq_or_disjoint hU hij (htK.trans hKU)
    ⟨x, hx, hxi⟩ hy)).not_ge hn.le

/- ### Open and dense sets of compact sets -/

/-- In the hyperspace of nonempty compact sets, the sets covered by a family of open sets `U`
satisfying a fixed property `P` form an open set. -/
theorem TopologicalSpace.NonemptyCompacts.isOpen_setOf_exists_isOpen_cover {X : Type*}
    [TopologicalSpace X] (P : ∀ ι : Type, (ι → Set X) → Prop) :
    IsOpen {K : NonemptyCompacts X | ∃ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) ∧
      (K : Set X) ⊆ ⋃ i, U i ∧ P ι U} := by
  rw [isOpen_iff_forall_mem_open]
  rintro K ⟨ι, U, hU, hKU, hP⟩
  exact ⟨{K' | (K' : Set X) ⊆ ⋃ i, U i}, fun K' hK' ↦ ⟨ι, U, hU, hK', hP⟩,
    NonemptyCompacts.isOpen_subsets_of_isOpen (isOpen_iUnion hU), hKU⟩

/-- Let `𝒜` be a set of nonempty compact subsets of a metric space. If every member of `𝒜` is
approximated in the Hausdorff distance by members of `𝒜` satisfying `p`, then the members
satisfying `p` are dense in `𝒜`. -/
theorem TopologicalSpace.NonemptyCompacts.dense_setOf_of_forall_exists_hausdorffDist_lt
    {X : Type*} [MetricSpace X] {𝒜 : Set (NonemptyCompacts X)} {p : NonemptyCompacts X → Prop}
    (h : ∀ K ∈ 𝒜, ∀ ε > 0, ∃ B ∈ 𝒜, p B ∧ hausdorffDist (K : Set X) B < ε) :
    Dense {K : 𝒜 | p K} := by
  rw [Metric.dense_iff]
  intro K r hr
  obtain ⟨B, hB𝒜, hpB, hKB⟩ := h K K.2 r hr
  refine ⟨⟨B, hB𝒜⟩, ?_, hpB⟩
  rw [mem_ball, dist_comm, Subtype.dist_eq, NonemptyCompacts.dist_eq]
  exact hKB

/-- **Baire category in the hyperspace.** Let `𝒜` be a nonempty closed set of nonempty compact
subsets of a compact metric space, and let `p n` be open properties such that every member of `𝒜`
is approximated in the Hausdorff distance by members of `𝒜` satisfying `p n`. Then some member of
`𝒜` satisfies every `p n`. -/
theorem TopologicalSpace.NonemptyCompacts.exists_mem_forall_of_forall_exists_hausdorffDist_lt
    {X : Type*} [MetricSpace X] [CompactSpace X] {𝒜 : Set (NonemptyCompacts X)}
    (h𝒜 : IsClosed 𝒜) (hne : 𝒜.Nonempty) {p : ℕ → NonemptyCompacts X → Prop}
    (hp : ∀ n, IsOpen {K | p n K})
    (h : ∀ n, ∀ K ∈ 𝒜, ∀ ε > 0, ∃ B ∈ 𝒜, p n B ∧ hausdorffDist (K : Set X) B < ε) :
    ∃ K ∈ 𝒜, ∀ n, p n K := by
  have : CompactSpace 𝒜 := isCompact_iff_compactSpace.1 h𝒜.isCompact
  have : Nonempty 𝒜 := hne.to_subtype
  obtain ⟨K, hK⟩ := (dense_iInter_of_isOpen_nat (fun n ↦ (hp n).preimage continuous_subtype_val)
    fun n ↦ dense_setOf_of_forall_exists_hausdorffDist_lt (h n)).nonempty
  exact ⟨K, K.2, fun n ↦ mem_iInter.1 hK n⟩

/- ### Kelley's category argument -/

/-- **Kelley's category argument.** Let `f` be a continuous map from a compact metric space `X`
to a `T₁` space. Suppose that every compact set `A` with `f '' A = range f` can be
approximated in the Hausdorff distance by nonempty compact sets `B` with `f '' B = range f` covered
by finitely many open sets, any two points of each at distance less than `ε`, and any two of the
open sets equal or disjoint. Then
some closed totally disconnected set `K` satisfies `f '' K = range f`. -/
theorem exists_isTotallyDisconnected_image_eq_range {X Y : Type*} [MetricSpace X] [CompactSpace X]
    [TopologicalSpace Y] [T1Space Y] {f : X → Y} (hf : Continuous f)
    (hdense : ∀ A : Set X, IsCompact A → A.Nonempty → f '' A = range f → ∀ ε > 0,
      ∃ B : Set X, IsCompact B ∧ B.Nonempty ∧ f '' B = range f ∧ hausdorffDist A B < ε ∧
        ∃ (ι : Type) (_ : Finite ι) (U : ι → Set X), (∀ i, IsOpen (U i)) ∧ B ⊆ ⋃ i, U i ∧
          (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < ε) ∧ ∀ i j, U i = U j ∨ Disjoint (U i) (U j)) :
    ∃ K : Set X, IsClosed K ∧ IsTotallyDisconnected K ∧ f '' K = range f := by
  cases isEmpty_or_nonempty X
  · exact ⟨∅, isClosed_empty, isTotallyDisconnected_empty, by simp [range_eq_empty]⟩
  -- Baire category in the closed set of compact sets mapped onto `range f`
  refine (NonemptyCompacts.exists_mem_forall_of_forall_exists_hausdorffDist_lt
    (NonemptyCompacts.isClosed_setOf_image_eq_range hf) ⟨⊤, by simp⟩
    (p := fun n K ↦ ∃ (ι : Type) (U : ι → Set X), (∀ i, IsOpen (U i)) ∧ (K : Set X) ⊆ ⋃ i, U i ∧
      Finite ι ∧ (∀ i, ∀ x ∈ U i, ∀ y ∈ U i, dist x y < 1 / (n + 1)) ∧
        ∀ i j, U i = U j ∨ Disjoint (U i) (U j))
    (fun _ ↦ NonemptyCompacts.isOpen_setOf_exists_isOpen_cover _) fun n K hK ε hε ↦ ?_).elim
      fun K ⟨hK, hKp⟩ ↦
        ⟨K, K.isCompact.isClosed, isTotallyDisconnected_of_forall_cover fun n ↦ ?_, hK⟩
  · obtain ⟨B, hBc, hBne, hBf, hAB, ι, hι, U, hU, hBU, hd, hij⟩ :=
      hdense K K.isCompact K.nonempty hK (min ε (1 / (n + 1))) (by positivity)
    exact ⟨⟨⟨B, hBc⟩, hBne⟩, hBf, ⟨ι, U, hU, hBU, hι,
      fun i x hx y hy ↦ (hd i x hx y hy).trans_le (min_le_right _ _), hij⟩,
      hAB.trans_le (min_le_left _ _)⟩
  · obtain ⟨ι, U, hU, hKU, -, hd, hij⟩ := hKp n
    exact ⟨ι, U, hU, hKU, hd, hij⟩
