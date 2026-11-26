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
import FormalConjectures.ScottishBook.«127»
import FormalConjecturesForMathlib.Topology.ClopenSeparation

/-!
# Scottish Book Problem 127: the separable case

Proof of `ScottishBook127.scottish_book_127.variants.separable`. In a separable metric space with a
base of clopen sets, two disjoint closed sets `F`, `G` are separated by a clopen set (the space is
Lindelöf; library lemma `exists_isClopen_of_lindelofSpace`: a countable clopen cover by sets each
missing `F` or missing `G`, and the first-index function is locally constant). Then a closed `F`
is the intersection of clopen sets `Uₙ ⊇ F` missing `{x | dist(x, F) ≥ 1/(n+1)}`.
-/

open ScottishBook127

namespace Funktor.ScottishBook127

open Set TopologicalSpace Metric

/-- Scottish Book Problem 127, separable case. -/
theorem scottish_book_127_separable (X : Type) [MetricSpace X] [SeparableSpace X]
    (h : IsTopologicalBasis {s : Set X | IsClopen s}) (F : Set X)
    (hF : IsClosed F) : ∃ U : ℕ → Set X, (∀ n, IsClopen (U n)) ∧ F = ⋂ n, U n := by
  rcases F.eq_empty_or_nonempty with rfl | hne
  · exact ⟨fun _ ↦ ∅, fun _ ↦ isClopen_empty, (iInter_const _).symm⟩
  have hsep : ∀ n : ℕ, ∃ U, IsClopen U ∧ F ⊆ U ∧
      Disjoint U {x | 1 / ((n : ℝ) + 1) ≤ infDist x F} := fun n ↦
    exists_isClopen_of_lindelofSpace h hF
      (isClosed_le continuous_const (continuous_infDist_pt F))
      (disjoint_left.2 fun x hx hx' ↦ by
        simp only [mem_ofPred_eq, infDist_zero_of_mem hx] at hx'
        have : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
        linarith)
  choose U hU hFU hUG using hsep
  refine ⟨U, hU, Subset.antisymm (subset_iInter hFU) fun x hx ↦ ?_⟩
  by_contra hxF
  have hpos : 0 < infDist x F := (hF.notMem_iff_infDist_pos hne).1 hxF
  obtain ⟨n, hn⟩ := exists_nat_one_div_lt hpos
  exact (hUG n).ne_of_mem (mem_iInter.1 hx n) (show 1 / ((n : ℝ) + 1) ≤ infDist x F from hn.le) rfl

end Funktor.ScottishBook127
