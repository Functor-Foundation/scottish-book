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
import FormalConjectures.ScottishBook.«106»
import FormalConjecturesForMathlib.Analysis.Normed.LevySteinitz

/-!
# Scottish Book Problem 106 in finite dimensions (Lévy–Steinitz)

Proof of `ScottishBook106.scottish_book_106.variants.finite_dimensional`: if a series in a
finite-dimensional space has sums `y₀` and `y₁` under two rearrangements, every point
`t y₀ + (1 - t) y₁` is the sum of a rearrangement. Write the point as `y₀ + c (y₁ - y₀)` or `y₁ + c (y₀ - y₁)`
with `c ≥ 0` (`c = 1 - t` or `c = t`); by `LevySteinitz.exists_approx` it is approximated by sums
over finite supersets of any finite set, and `LevySteinitz.exists_perm_of_approx` assembles a
rearrangement converging to it (blocks ordered by the Steinitz lemma).
-/

open ScottishBook106 LevySteinitz Filter Topology

namespace Funktor.ScottishBook106FiniteDim

theorem scottish_book_106.variants.finite_dimensional :
    type_of% ScottishBook106.scottish_book_106.variants.finite_dimensional := by
  intro E _ _ _ x σ τ y₀ y₁ h₀ h₁ t
  refine exists_perm_of_approx (tendsto_terms h₀) fun F ε hε ↦ ?_
  by_cases ht : 0 ≤ 1 - t
  · obtain ⟨B, hFB, hB⟩ := exists_approx h₀ h₁ ht F hε
    refine ⟨B, hFB, ?_⟩
    have : y₀ + (1 - t) • (y₁ - y₀) = t • y₀ + (1 - t) • y₁ := by module
    rwa [this] at hB
  · obtain ⟨B, hFB, hB⟩ := exists_approx h₁ h₀ (c := t) (by linarith) F hε
    refine ⟨B, hFB, ?_⟩
    have : y₁ + t • (y₀ - y₁) = t • y₀ + (1 - t) • y₁ := by module
    rwa [this] at hB

end Funktor.ScottishBook106FiniteDim
