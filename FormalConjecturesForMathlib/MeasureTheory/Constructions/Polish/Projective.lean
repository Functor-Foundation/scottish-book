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

public import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Projective sets

The projective hierarchy of Lusin and Sierpiński (1925), in the form of Kechris, *Classical
descriptive set theory*, §25.A and §37.A. For a topological space `X`, with `𝒩 = ℕ → ℕ` the Baire
space:

* `Σ¹₁(X)` consists of the projections to `X` of closed subsets of `X × 𝒩`;
* `Π¹ₙ(X)` consists of the complements of the sets in `Σ¹ₙ(X)`;
* `Σ¹ₙ₊₁(X)` consists of the projections to `X` of the subsets of `X × 𝒩` that are in `Π¹ₙ(X × 𝒩)`.

A set is projective if it is in some `Σ¹ₙ(X)`. In a Polish space `Σ¹₁` is the class of analytic
sets (`MeasureTheory.AnalyticSet`), so every Borel set is projective; projective sets are closed
under complements and continuous preimages, and the classes increase with `n` in metrizable spaces.

## Main declarations

* `MeasureTheory.projectiveSigma n X`: the class `Σ¹ₙ₊₁(X)` (the index is shifted by one, so that
  the recursion starts at `0`).
* `MeasureTheory.IsProjective s`: `s` is in `Σ¹ₙ₊₁` for some `n`.
* `MeasureTheory.mem_projectiveSigma_zero_iff_analyticSet`: in a Polish space, `Σ¹₁` is the class of
  analytic sets.
* `MeasureTheory.IsProjective.compl`, `MeasureTheory.IsProjective.preimage`,
  `MeasurableSet.isProjective`: closure properties.
* `MeasureTheory.projectiveSigma_mono`: in a pseudo-metrizable space, `Σ¹ₙ₊₁ ⊆ Σ¹ₘ₊₁` for `n ≤ m`.

The classes are not closed under countable unions across levels, so the projective sets form a
Boolean algebra (closure under finite unions and intersections: `MeasureTheory.IsProjective.union`
and `MeasureTheory.IsProjective.inter` in `ProjectiveClosure.lean`) but not a σ-algebra.
-/

@[expose] public section

open Set

universe u

namespace MeasureTheory

/-- `projectiveSigma n X` is the class `Σ¹ₙ₊₁(X)` of the projective hierarchy on a topological
space `X`: `Σ¹₁(X)` consists of the projections to `X` of closed subsets of `X × (ℕ → ℕ)`, and
`Σ¹ₙ₊₂(X)` of the projections of subsets of `X × (ℕ → ℕ)` whose complement is in `Σ¹ₙ₊₁`. -/
def projectiveSigma : ℕ → (X : Type u) → [TopologicalSpace X] → Set (Set X)
  | 0, X, _ => {s | ∃ t : Set (X × (ℕ → ℕ)), IsClosed t ∧ Prod.fst '' t = s}
  | n + 1, X, _ =>
    {s | ∃ t : Set (X × (ℕ → ℕ)), tᶜ ∈ projectiveSigma n (X × (ℕ → ℕ)) ∧ Prod.fst '' t = s}

/-- A subset of a topological space is projective if it is in `Σ¹ₙ` for some `n`. -/
def IsProjective {X : Type u} [TopologicalSpace X] (s : Set X) : Prop :=
  ∃ n, s ∈ projectiveSigma n X

variable {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y]

theorem mem_projectiveSigma_zero {s : Set X} :
    s ∈ projectiveSigma 0 X ↔ ∃ t : Set (X × (ℕ → ℕ)), IsClosed t ∧ Prod.fst '' t = s :=
  Iff.rfl

theorem mem_projectiveSigma_succ {n : ℕ} {s : Set X} :
    s ∈ projectiveSigma (n + 1) X ↔
      ∃ t : Set (X × (ℕ → ℕ)), tᶜ ∈ projectiveSigma n (X × (ℕ → ℕ)) ∧ Prod.fst '' t = s :=
  Iff.rfl

omit [TopologicalSpace X] [TopologicalSpace Y] in
/-- The preimage of a projection under `f × id` is the projection of the preimage. -/
private theorem preimage_fst_image (f : Y → X) (t : Set (X × (ℕ → ℕ))) :
    f ⁻¹' (Prod.fst '' t) = Prod.fst '' (Prod.map f id ⁻¹' t) := by
  ext y
  constructor
  · rintro ⟨p, hp, hpy⟩
    exact ⟨(y, p.2), by simpa [Prod.map, ← hpy] using hp, rfl⟩
  · rintro ⟨q, hq, rfl⟩
    exact ⟨Prod.map f id q, hq, rfl⟩

/-- Each class `Σ¹ₙ` is closed under continuous preimages. -/
theorem preimage_mem_projectiveSigma (n : ℕ) :
    ∀ {X Y : Type u} [TopologicalSpace X] [TopologicalSpace Y] {f : Y → X} (_ : Continuous f)
      {s : Set X}, s ∈ projectiveSigma n X → f ⁻¹' s ∈ projectiveSigma n Y := by
  induction n with
  | zero =>
    rintro X Y _ _ f hf s ⟨t, ht, rfl⟩
    exact ⟨_, ht.preimage (hf.prodMap continuous_id), (preimage_fst_image f t).symm⟩
  | succ n ih =>
    rintro X Y _ _ f hf s ⟨t, ht, rfl⟩
    refine ⟨Prod.map f id ⁻¹' t, ?_, (preimage_fst_image f t).symm⟩
    rw [← preimage_compl]
    exact ih (hf.prodMap continuous_id) ht

/-- The complement of a `Σ¹ₙ` set is `Σ¹ₙ₊₁`. -/
theorem compl_mem_projectiveSigma_succ {n : ℕ} {s : Set X} (hs : s ∈ projectiveSigma n X) :
    sᶜ ∈ projectiveSigma (n + 1) X := by
  refine ⟨Prod.fst ⁻¹' sᶜ, ?_, image_preimage_eq _ Prod.fst_surjective⟩
  rw [← preimage_compl, compl_compl]
  exact preimage_mem_projectiveSigma n continuous_fst hs

theorem _root_.IsClosed.mem_projectiveSigma_zero {s : Set X} (hs : IsClosed s) :
    s ∈ projectiveSigma 0 X :=
  ⟨Prod.fst ⁻¹' s, hs.preimage continuous_fst, image_preimage_eq _ Prod.fst_surjective⟩

/-- In a pseudo-metrizable space every open set is `Σ¹₁`: it is a countable union of closed sets
`F k`, the projection of the closed set `{(x, a) | x ∈ F (a 0)}`. -/
theorem _root_.IsOpen.mem_projectiveSigma_zero [TopologicalSpace.PseudoMetrizableSpace X]
    {s : Set X} (hs : IsOpen s) : s ∈ projectiveSigma 0 X := by
  obtain ⟨U, hU, hUs⟩ := isGδ_iff_eq_iInter_nat.mp hs.isClosed_compl.isGδ
  refine ⟨{p | p.1 ∈ (U (p.2 0))ᶜ}, ?_, ?_⟩
  · have : {p : X × (ℕ → ℕ) | p.1 ∈ (U (p.2 0))ᶜ}ᶜ =
        ⋃ k, (U k ×ˢ ((fun a : ℕ → ℕ => a 0) ⁻¹' {k})) := by
      ext ⟨x, a⟩
      simp
    rw [← isOpen_compl_iff, this]
    exact isOpen_iUnion fun k => (hU k).prod
      ((isOpen_discrete {k}).preimage (continuous_apply 0))
  · ext x
    have hx : x ∈ s ↔ ∃ k, x ∉ U k := by
      rw [← compl_compl s, hUs]
      simp
    rw [hx]
    constructor
    · rintro ⟨p, hp, rfl⟩
      exact ⟨p.2 0, hp⟩
    · rintro ⟨k, hk⟩
      exact ⟨(x, fun _ => k), hk, rfl⟩

/-- In a pseudo-metrizable space the classes `Σ¹ₙ` increase with `n`. -/
theorem projectiveSigma_subset_succ (n : ℕ) :
    ∀ {X : Type u} [TopologicalSpace X] [TopologicalSpace.PseudoMetrizableSpace X],
      projectiveSigma n X ⊆ projectiveSigma (n + 1) X := by
  induction n with
  | zero =>
    rintro X _ _ s ⟨t, ht, rfl⟩
    exact ⟨t, ht.isOpen_compl.mem_projectiveSigma_zero, rfl⟩
  | succ n ih =>
    rintro X _ _ s ⟨t, ht, rfl⟩
    exact ⟨t, ih ht, rfl⟩

theorem projectiveSigma_mono [TopologicalSpace.PseudoMetrizableSpace X] {n m : ℕ} (h : n ≤ m) :
    projectiveSigma n X ⊆ projectiveSigma m X := by
  induction h with
  | refl => exact subset_rfl
  | step _ ih => exact ih.trans (projectiveSigma_subset_succ _)

/-- In a Polish space `Σ¹₁` is the class of analytic sets. -/
theorem mem_projectiveSigma_zero_iff_analyticSet [PolishSpace X] {s : Set X} :
    s ∈ projectiveSigma 0 X ↔ AnalyticSet s := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    exact ht.analyticSet.image_of_continuous continuous_fst
  · intro hs
    rw [AnalyticSet] at hs
    rcases hs with rfl | ⟨f, hf, rfl⟩
    · exact ⟨∅, isClosed_empty, image_empty _⟩
    · refine ⟨{p | f p.2 = p.1}, isClosed_eq (hf.comp continuous_snd) continuous_fst, ?_⟩
      ext x
      constructor
      · rintro ⟨p, hp, rfl⟩
        exact ⟨p.2, hp⟩
      · rintro ⟨a, rfl⟩
        exact ⟨(f a, a), rfl, rfl⟩

theorem isProjective_of_mem {n : ℕ} {s : Set X} (hs : s ∈ projectiveSigma n X) :
    IsProjective s :=
  ⟨n, hs⟩

theorem IsProjective.compl {s : Set X} (hs : IsProjective s) : IsProjective sᶜ :=
  let ⟨n, hn⟩ := hs
  ⟨n + 1, compl_mem_projectiveSigma_succ hn⟩

@[simp]
theorem isProjective_compl {s : Set X} : IsProjective sᶜ ↔ IsProjective s :=
  ⟨fun h => compl_compl s ▸ h.compl, IsProjective.compl⟩

theorem IsProjective.preimage {f : Y → X} (hf : Continuous f) {s : Set X} (hs : IsProjective s) :
    IsProjective (f ⁻¹' s) :=
  let ⟨n, hn⟩ := hs
  ⟨n, preimage_mem_projectiveSigma n hf hn⟩

theorem _root_.IsClosed.isProjective {s : Set X} (hs : IsClosed s) : IsProjective s :=
  ⟨0, hs.mem_projectiveSigma_zero⟩

theorem _root_.IsOpen.isProjective {s : Set X} (hs : IsOpen s) : IsProjective s :=
  isProjective_compl.mp hs.isClosed_compl.isProjective

@[simp]
theorem isProjective_univ : IsProjective (univ : Set X) :=
  isClosed_univ.isProjective

@[simp]
theorem isProjective_empty : IsProjective (∅ : Set X) :=
  isClosed_empty.isProjective

/-- In a Polish space analytic sets are projective. -/
theorem AnalyticSet.isProjective [PolishSpace X] {s : Set X} (hs : AnalyticSet s) :
    IsProjective s :=
  ⟨0, mem_projectiveSigma_zero_iff_analyticSet.mpr hs⟩

/-- In a Polish space Borel sets are projective. -/
theorem _root_.MeasurableSet.isProjective [PolishSpace X] [MeasurableSpace X] [BorelSpace X]
    {s : Set X} (hs : MeasurableSet s) : IsProjective s :=
  hs.analyticSet.isProjective

/-- In a pseudo-metrizable space two projective sets lie in a common class `Σ¹ₙ`. -/
theorem IsProjective.exists_mem_projectiveSigma₂ [TopologicalSpace.PseudoMetrizableSpace X]
    {s t : Set X} (hs : IsProjective s) (ht : IsProjective t) :
    ∃ n, s ∈ projectiveSigma n X ∧ t ∈ projectiveSigma n X := by
  obtain ⟨n, hn⟩ := hs
  obtain ⟨m, hm⟩ := ht
  exact ⟨max n m, projectiveSigma_mono (le_max_left n m) hn,
    projectiveSigma_mono (le_max_right n m) hm⟩

end MeasureTheory
