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

public import Mathlib.Analysis.Normed.Operator.Basic

/-!
# Weak nullness from small convex combinations

If `0` lies in the closure of the convex hull of every subsequence of a sequence `f` in a real
topological vector space, then `ℓ (f n) → 0` for every continuous linear functional `ℓ`
(`ContinuousLinearMap.tendsto_zero_of_forall_zero_mem_closure_convexHull`). In a normed space the
hypothesis says that every subsequence has elements of its convex hull of arbitrarily small norm
(`ContinuousLinearMap.tendsto_zero_of_convexHull`). This is one direction of the characterization of
weakly null sequences by convex combinations (the other direction is Mazur's lemma), and it avoids
any representation of the dual space.

Used in the proof of Scottish Book Problem 48 (`Funktor/ScottishBook48.lean`).
-/

@[expose] public section

open Filter Topology

/-- If `0` lies in the closure of the convex hull of every subsequence of `f`, then `f` is weakly
null: `ℓ (f n) → 0` for every continuous linear functional `ℓ`. -/
theorem ContinuousLinearMap.tendsto_zero_of_forall_zero_mem_closure_convexHull
    {V : Type*} [AddCommGroup V] [Module ℝ V] [TopologicalSpace V] {f : ℕ → V}
    (h : ∀ ψ : ℕ → ℕ, StrictMono ψ → (0 : V) ∈ closure (convexHull ℝ (Set.range (f ∘ ψ))))
    (ℓ : V →L[ℝ] ℝ) : Tendsto (fun n ↦ ℓ (f n)) atTop (𝓝 0) := by
  -- `f` is eventually outside every closed convex set `H` not containing `0`
  have key : ∀ H : Set V, Convex ℝ H → IsClosed H → (0 : V) ∉ H →
      ∀ᶠ n in atTop, f n ∉ H := fun H hc hcl h0 ↦ by
    by_contra hfr
    obtain ⟨ψ, hψ, hψH⟩ := extraction_of_frequently_atTop (not_eventually.1 hfr |>.mono
      fun _ ↦ not_not.1)
    exact h0 <| closure_minimal (convexHull_min (Set.range_subset_iff.2 hψH) hc) hcl (h ψ hψ)
  refine tendsto_order.2 ⟨fun a ha ↦ ?_, fun a ha ↦ ?_⟩
  · filter_upwards [key {v | ℓ v ≤ a} (convex_halfSpace_le ℓ.isLinear a)
      (isClosed_le ℓ.continuous continuous_const) (by simpa using ha)] with n hn
    simpa using hn
  · filter_upwards [key {v | a ≤ ℓ v} (convex_halfSpace_ge ℓ.isLinear a)
      (isClosed_le continuous_const ℓ.continuous) (by simpa using ha)] with n hn
    simpa using hn

/-- If every subsequence of `f` has elements of its convex hull of arbitrarily small norm, then `f`
is weakly null. -/
theorem ContinuousLinearMap.tendsto_zero_of_convexHull {V : Type*} [NormedAddCommGroup V]
    [NormedSpace ℝ V] (f : ℕ → V)
    (hconv : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ε > 0,
      ∃ G ∈ convexHull ℝ (Set.range (f ∘ ψ)), ‖G‖ ≤ ε)
    (ℓ : V →L[ℝ] ℝ) : Tendsto (fun n ↦ ℓ (f n)) atTop (𝓝 0) := by
  refine tendsto_zero_of_forall_zero_mem_closure_convexHull (fun ψ hψ ↦ ?_) ℓ
  refine Metric.mem_closure_iff.2 fun ε hε ↦ ?_
  obtain ⟨G, hG, hGε⟩ := hconv ψ hψ (ε / 2) (by positivity)
  exact ⟨G, hG, by rw [dist_zero_left]; linarith⟩
