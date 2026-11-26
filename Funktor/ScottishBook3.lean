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
import FormalConjectures.ScottishBook.«3»

/-!
# Scottish Book entry 3: a compact set is not congruent to a proper subset

Proof of `ScottishBook3.scottish_book_3`. An isometry `f` of a compact metric space into itself is
onto: if `x` is not in the (closed) image, at distance `ε > 0` from it, then the iterates
`fⁿ(x)` are pairwise at distance `≥ ε` (`dist (fᵐ x) (fⁿ x) = dist x (fⁿ⁻ᵐ x)` and `fⁿ⁻ᵐ x` lies in
the image), which contradicts compactness.
-/

namespace Funktor.ScottishBook3

open Metric Set Filter Topology

/-- Iterates of an isometry are isometries. -/
lemma isometry_iterate {X : Type*} [PseudoEMetricSpace X] {f : X → X} (hf : Isometry f) :
    ∀ n, Isometry f^[n]
  | 0 => isometry_id
  | n + 1 => (isometry_iterate hf n).comp hf

/-- An isometry of a compact metric space into itself is surjective. -/
theorem surjective_of_isometry {X : Type*} [MetricSpace X] [CompactSpace X] {f : X → X}
    (hf : Isometry f) : Function.Surjective f := by
  intro x
  by_contra hx
  push Not at hx
  have hclosed : IsClosed (range f) :=
    (isCompact_range hf.continuous).isClosed
  have hxr : x ∈ (range f)ᶜ := fun ⟨y, hy⟩ ↦ hx y hy
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hclosed.isOpen_compl x hxr
  have hsep : ∀ m n : ℕ, m < n → ε ≤ dist (f^[m] x) (f^[n] x) := by
    intro m n hmn
    obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_lt hmn
    have : f^[m + k + 1] x = f^[m] (f (f^[k] x)) := by
      rw [show m + k + 1 = m + (k + 1) by ring, Function.iterate_add_apply,
        Function.iterate_succ_apply']
    rw [this, (isometry_iterate hf m).dist_eq]
    by_contra hlt
    push Not at hlt
    exact hball (mem_ball.2 (by rw [dist_comm]; exact hlt)) ⟨_, rfl⟩
  obtain ⟨a, -, φ, hφ, hlim⟩ := (isCompact_univ (X := X)).tendsto_subseq
    (x := fun n ↦ f^[n] x) (fun _ ↦ mem_univ _)
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.1 hlim (ε / 2) (by positivity)
  have h1 := hN N le_rfl
  have h2 := hN (N + 1) (Nat.le_succ N)
  have h3 := hsep (φ N) (φ (N + 1)) (hφ (Nat.lt_succ_self N))
  have := dist_triangle_right (f^[φ N] x) (f^[φ (N + 1)] x) a
  simp only [Function.comp_apply] at h1 h2
  linarith

/-- Scottish Book entry 3 (Banach, Ulam). -/
theorem scottish_book_3 (E : Type) [MetricSpace E] (K A : Set E) (hK : IsCompact K)
    (hA : A ⊂ K) : IsEmpty (K ≃ᵢ A) := by
  refine ⟨fun e ↦ hA.2 fun k hk ↦ ?_⟩
  have : CompactSpace K := isCompact_iff_compactSpace.1 hK
  have hf : Isometry (Set.inclusion hA.1 ∘ e) := Isometry.comp (fun _ _ ↦ rfl) e.isometry
  obtain ⟨k', hk'⟩ := surjective_of_isometry hf ⟨k, hk⟩
  have h : (e k' : E) = k := congrArg Subtype.val hk'
  exact h ▸ (e k').2

end Funktor.ScottishBook3
