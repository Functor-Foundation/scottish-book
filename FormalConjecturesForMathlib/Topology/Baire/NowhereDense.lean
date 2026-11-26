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

public import Mathlib.Topology.GDelta.Basic
public import Mathlib.Topology.Order.Real
public import Mathlib.Topology.MetricSpace.Pseudo.Lemmas

/-!
# Closed nowhere dense covers of meagre sets

* `IsMeagre.exists_isClosed_isNowhereDense_subset_iUnion`: a meagre set lies in the union of a
  sequence of closed nowhere dense sets;
* `IsNowhereDense.exists_Icc_disjoint`: every nondegenerate interval `[c, d]` contains an
  arbitrarily short nondegenerate interval `[a, b]` missing a given nowhere dense set of reals.

These are the moves of the easy halves of the Banach–Mazur game on the line: a player avoiding the
`k`-th closed nowhere dense set at the `k`-th move keeps the outcome out of a meagre set.
-/

@[expose] public section

open Set

/-- A meagre set lies in the union of a sequence of closed nowhere dense sets. -/
theorem IsMeagre.exists_isClosed_isNowhereDense_subset_iUnion {X : Type*} [TopologicalSpace X]
    {s : Set X} (hs : IsMeagre s) :
    ∃ F : ℕ → Set X, (∀ k, IsClosed (F k) ∧ IsNowhereDense (F k)) ∧ s ⊆ ⋃ k, F k := by
  obtain ⟨S, hS, hSc, hsS⟩ := isMeagre_iff_countable_union_isNowhereDense.1 hs
  rcases S.eq_empty_or_nonempty with rfl | hne
  · refine ⟨fun _ ↦ ∅, fun _ ↦ ⟨isClosed_empty, ?_⟩, by simpa using hsS⟩
    rw [isClosed_empty.isNowhereDense_iff, interior_empty]
  obtain ⟨f, hf⟩ := hSc.exists_eq_range hne
  refine ⟨fun k ↦ closure (f k),
    fun k ↦ ⟨isClosed_closure, (hS _ (hf ▸ mem_range_self k)).closure⟩, ?_⟩
  intro x hx
  obtain ⟨t, htS, hxt⟩ := mem_sUnion.1 (hsS hx)
  rw [hf] at htS
  obtain ⟨k, rfl⟩ := htS
  exact mem_iUnion.2 ⟨k, subset_closure hxt⟩

/-- Every nondegenerate interval `[c, d]` contains a nondegenerate interval `[a, b]` of length at
most `ε` missing a given nowhere dense set of reals. -/
theorem IsNowhereDense.exists_Icc_disjoint {F : Set ℝ} (hF : IsNowhereDense F) {c d : ℝ}
    (hcd : c < d) {ε : ℝ} (hε : 0 < ε) :
    ∃ a b, c ≤ a ∧ a < b ∧ b ≤ d ∧ b - a ≤ ε ∧ Disjoint (Icc a b) F := by
  have hint : interior (closure F) = ∅ := hF
  obtain ⟨x, hx, hxF⟩ : ∃ x ∈ Ioo c d, x ∉ closure F := by
    by_contra h
    push Not at h
    have : Ioo c d ⊆ interior (closure F) := interior_maximal h isOpen_Ioo
    rw [hint] at this
    exact (nonempty_Ioo.2 hcd).ne_empty (subset_empty_iff.1 this)
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 isClosed_closure.isOpen_compl x hxF
  set e := min (min (r / 2) (ε / 2)) (min ((x - c) / 2) ((d - x) / 2)) with he
  have he0 : 0 < e := by
    simp only [he, lt_min_iff]
    exact ⟨⟨by linarith, by linarith⟩, by linarith [hx.1], by linarith [hx.2]⟩
  have he1 : e ≤ r / 2 := (min_le_left _ _).trans (min_le_left _ _)
  have he2 : e ≤ ε / 2 := (min_le_left _ _).trans (min_le_right _ _)
  have he3 : e ≤ (x - c) / 2 := (min_le_right _ _).trans (min_le_left _ _)
  have he4 : e ≤ (d - x) / 2 := (min_le_right _ _).trans (min_le_right _ _)
  refine ⟨x - e, x + e, by linarith, by linarith, by linarith, by linarith, ?_⟩
  refine disjoint_left.2 fun y hy hyF ↦ hball ?_ (subset_closure hyF)
  rw [Metric.mem_ball, Real.dist_eq, abs_lt]
  constructor <;> linarith [hy.1, hy.2]
