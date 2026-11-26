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

public import Mathlib.Topology.Metrizable.Uniformity

/-!
# Frink's metrization theorem

Frink (*Distance functions and the metrization problem*, Bull. AMS 43 (1937), 133–142), the
sufficiency direction (Frink assumes T₁; T₀ suffices): a T₀ space is metrizable as soon as
every point `x` has a decreasing neighbourhood base `V x n` such that for every `x` and `k`
there is `m` with `V x m ∩ V y m ≠ ∅ → V y m ⊆ V x k` for all `y`.

The index `m` may depend on `x`, so the sets `⋃ x, V x m ×ˢ V x m` need not form a uniformity.
We choose instead indices `φ n x = frinkIndex g n x` depending on the point (`g x k` is an index
`m` given by the condition), increasing fast enough that the relations
`frinkRel V g n = ⋃ x, V x (φ n x) ×ˢ V x (φ n x)` satisfy
`frinkRel (n + 1) ○ frinkRel (n + 1) ⊆ frinkRel n`, and conclude with
`UniformSpace.metrizableSpace`.

## Main results

* `TopologicalSpace.metrizableSpace_of_frink`: Frink's metrization theorem. The uniform
  structure is checked by `TopologicalSpace.swap_mem_frinkRel` (symmetry) and
  `TopologicalSpace.nhds_eq_comap_frinkRel` (it induces the topology).
-/

@[expose] public section

open Set Filter Topology SetRel Uniformity

namespace TopologicalSpace

variable {X : Type*}

/-- The point-dependent indices in the proof of Frink's theorem: `frinkIndex g (n + 1) x` is at
least `n + 1`, at least `frinkIndex g n x`, and at least `g x (frinkIndex g n x)`. -/
def frinkIndex (g : X → ℕ → ℕ) : ℕ → X → ℕ
  | 0, _ => 0
  | n + 1, x => max (n + 1) (max (frinkIndex g n x) (g x (frinkIndex g n x)))

/-- The relations generating the uniformity in the proof of Frink's theorem. -/
def frinkRel (V : X → ℕ → Set X) (g : X → ℕ → ℕ) (n : ℕ) : Set (X × X) :=
  {p | ∃ z, p.1 ∈ V z (frinkIndex g n z) ∧ p.2 ∈ V z (frinkIndex g n z)}

section

variable {g : X → ℕ → ℕ}

theorem le_frinkIndex (n : ℕ) (x : X) : n ≤ frinkIndex g n x := by
  cases n with
  | zero => exact Nat.zero_le _
  | succ n => exact le_max_left _ _

theorem frinkIndex_le_succ (n : ℕ) (x : X) : frinkIndex g n x ≤ frinkIndex g (n + 1) x :=
  (le_max_left _ _).trans (le_max_right _ _)

theorem frinkIndex_mono (x : X) : Monotone fun n ↦ frinkIndex g n x :=
  monotone_nat_of_le_succ fun n ↦ frinkIndex_le_succ n x

theorem g_le_frinkIndex_succ (n : ℕ) (x : X) : g x (frinkIndex g n x) ≤ frinkIndex g (n + 1) x :=
  (le_max_right _ _).trans (le_max_right _ _)

end

variable {V : X → ℕ → Set X} {g : X → ℕ → ℕ}

/-- Frink's condition passes to larger indices. -/
theorem frink_of_le (hanti : ∀ x, Antitone (V x))
    (hg : ∀ x k y, (V x (g x k) ∩ V y (g x k)).Nonempty → V y (g x k) ⊆ V x k)
    {x y : X} {k m : ℕ} (hm : g x k ≤ m) (h : (V x m ∩ V y m).Nonempty) : V y m ⊆ V x k :=
  (hanti y hm).trans (hg x k y (h.mono (inter_subset_inter (hanti x hm) (hanti y hm))))

theorem frinkRel_succ_subset (hanti : ∀ x, Antitone (V x)) (n : ℕ) :
    frinkRel V g (n + 1) ⊆ frinkRel V g n := fun _ ⟨z, h1, h2⟩ ↦
  ⟨z, hanti z (frinkIndex_le_succ n z) h1, hanti z (frinkIndex_le_succ n z) h2⟩

theorem frinkRel_antitone (hanti : ∀ x, Antitone (V x)) : Antitone (frinkRel V g) :=
  antitone_nat_of_succ_le (frinkRel_succ_subset hanti)

/-- The key step: two overlapping sets of level `n + 1` lie in one set of level `n`. -/
theorem subset_of_frinkIndex_le (hanti : ∀ x, Antitone (V x))
    (hg : ∀ x k y, (V x (g x k) ∩ V y (g x k)).Nonempty → V y (g x k) ⊆ V x k)
    {n : ℕ} {z w : X} (hzw : frinkIndex g (n + 1) z ≤ frinkIndex g (n + 1) w)
    (h : (V z (frinkIndex g (n + 1) z) ∩ V w (frinkIndex g (n + 1) w)).Nonempty) :
    V z (frinkIndex g (n + 1) z) ∪ V w (frinkIndex g (n + 1) w) ⊆ V z (frinkIndex g n z) := by
  refine union_subset (hanti z (frinkIndex_le_succ n z)) ?_
  refine (hanti w hzw).trans (frink_of_le hanti hg (g_le_frinkIndex_succ n z) ?_)
  exact h.mono (inter_subset_inter subset_rfl (hanti w hzw))

theorem frinkRel_comp_subset (hanti : ∀ x, Antitone (V x))
    (hg : ∀ x k y, (V x (g x k) ∩ V y (g x k)).Nonempty → V y (g x k) ⊆ V x k) (n : ℕ) :
    frinkRel V g (n + 1) ○ frinkRel V g (n + 1) ⊆ frinkRel V g n := by
  rintro ⟨a, c⟩ ⟨b, ⟨z, haz, hbz⟩, ⟨w, hbw, hcw⟩⟩
  rcases le_total (frinkIndex g (n + 1) z) (frinkIndex g (n + 1) w) with h | h
  · have := subset_of_frinkIndex_le hanti hg h ⟨b, hbz, hbw⟩
    exact ⟨z, this (Or.inl haz), this (Or.inr hcw)⟩
  · have := subset_of_frinkIndex_le hanti hg h ⟨b, hbw, hbz⟩
    exact ⟨w, this (Or.inr haz), this (Or.inl hcw)⟩

/-- The relations `frinkRel V g n` are symmetric. -/
theorem swap_mem_frinkRel {n : ℕ} {p : X × X} (h : p ∈ frinkRel V g n) :
    p.swap ∈ frinkRel V g n :=
  let ⟨z, h1, h2⟩ := h; ⟨z, h2, h1⟩

/-- The neighbourhoods of `x` are the sections at `x` of the filter generated by the relations
`frinkRel V g n`, provided `g` witnesses Frink's condition for the neighbourhood bases `V x`. -/
theorem nhds_eq_comap_frinkRel [TopologicalSpace X] (hV : ∀ x, (𝓝 x).HasBasis (fun _ ↦ True) (V x))
    (hanti : ∀ x, Antitone (V x))
    (hg : ∀ x k y, (V x (g x k) ∩ V y (g x k)).Nonempty → V y (g x k) ⊆ V x k) (x : X) :
    𝓝 x = comap (Prod.mk x) (⨅ n, 𝓟 (frinkRel V g n)) := by
  have hmem : ∀ x n, x ∈ V x n := fun x n ↦ mem_of_mem_nhds ((hV x).mem_of_mem trivial)
  refine (hV x).ext ((HasAntitoneBasis.iInf_principal (frinkRel_antitone hanti)).1.comap
    (Prod.mk x)) (fun k _ ↦ ⟨g x k, trivial, ?_⟩) fun n _ ↦
    ⟨frinkIndex g n x, trivial, fun y hy ↦ ⟨x, hmem x _, hy⟩⟩
  rintro y ⟨z, hxz, hyz⟩
  have hle := le_frinkIndex (g := g) (g x k) z
  exact hg x k z ⟨x, hmem x _, hanti z hle hxz⟩ (hanti z hle hyz)

/-- **Frink's metrization theorem.** A T₀ space in which every point `x` has a decreasing
neighbourhood base `V x n` such that for all `x`, `k` there is `m` with
`V x m ∩ V y m ≠ ∅ → V y m ⊆ V x k` for every `y` is metrizable. -/
theorem metrizableSpace_of_frink [t : TopologicalSpace X] [T0Space X] (V : X → ℕ → Set X)
    (hV : ∀ x, (𝓝 x).HasBasis (fun _ ↦ True) (V x)) (hanti : ∀ x, Antitone (V x))
    (hfrink : ∀ x k, ∃ m, ∀ y, (V x m ∩ V y m).Nonempty → V y m ⊆ V x k) :
    MetrizableSpace X := by
  choose g hg using hfrink
  set W := frinkRel V g
  have hb : (⨅ n, 𝓟 (W n)).HasAntitoneBasis W := .iInf_principal (frinkRel_antitone hanti)
  let u : UniformSpace X :=
    { toTopologicalSpace := t
      uniformity := ⨅ n, 𝓟 (W n)
      symm := hb.1.tendsto_right_iff.2 fun n _ ↦
        mem_of_superset (hb.1.mem_of_mem (i := n) trivial) fun _ ↦ swap_mem_frinkRel
      comp := by
        intro s hs
        obtain ⟨n, -, hn⟩ := hb.1.mem_iff.1 hs
        exact mem_of_superset (mem_lift' (hb.1.mem_of_mem (i := n + 1) trivial))
          ((frinkRel_comp_subset hanti hg n).trans hn)
      nhds_eq_comap_uniformity := nhds_eq_comap_frinkRel hV hanti hg }
  have : IsCountablyGenerated (𝓤[u]) := isCountablyGenerated_seq _
  exact @UniformSpace.metrizableSpace X u _ _

end TopologicalSpace
