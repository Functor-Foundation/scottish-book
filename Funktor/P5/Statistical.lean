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
import FormalConjectures.ScottishBook.«5»
import FormalConjecturesForMathlib.Data.Set.DensityConvergence

/-!
# Scottish Book Problem 5: asymptotic convergence and strong Cesàro means

For a real sequence `x` and `L : ℝ` let `cesaroDev x L n = (1/n) ∑_{k<n} |x k - L|`.
The analysis is in the library (`FormalConjecturesForMathlib.Data.Set.DensityConvergence`); here it
is restated with the definitions of the statement file.

* `asymp_of_cesaroDev`: if `cesaroDev x L n → 0`, then `x` is asymptotically convergent to `L`.
* `cesaroDev_of_asymp`: conversely, for bounded `x`, asymptotic convergence to `L` gives
  `cesaroDev x L n → 0`.
-/

open ScottishBook5 Filter Topology Finset

namespace Funktor.SB5

/-- The mean deviation `(1/n) ∑_{k<n} |x k - L|`. -/
noncomputable def cesaroDev (x : ℕ → ℝ) (L : ℝ) (n : ℕ) : ℝ :=
  (∑ k ∈ range n, |x k - L|) / n

/-- The local `HasDensityOne` of the statement is natural density `1` of the library. -/
lemma hasDensityOne_iff (S : Set ℕ) : HasDensityOne S ↔ S.HasDensity 1 := by
  simp [HasDensityOne, Set.HasDensity]

lemma cesaroDev_eq (x : ℕ → ℝ) (L : ℝ) :
    cesaroDev x L = fun n : ℕ ↦ (∑ k ∈ range n, dist (x k) L) / n := by
  funext n
  simp [cesaroDev, Real.dist_eq]

/-- If `(1/n) ∑_{k<n} |x k - L| → 0`, then `x` is asymptotically convergent to `L`. -/
theorem asymp_of_cesaroDev {x : ℕ → ℝ} {L : ℝ} (h : Tendsto (cesaroDev x L) atTop (𝓝 0)) :
    AsymptoticallyConverges x L := by
  rw [cesaroDev_eq] at h
  obtain ⟨S, hS, hx⟩ := Nat.exists_hasDensity_one_tendsto_of_tendsto_cesaro h
  exact ⟨S, (hasDensityOne_iff S).2 hS, hx⟩

/-- For bounded `x`, asymptotic convergence to `L` gives `(1/n) ∑_{k<n} |x k - L| → 0`. -/
theorem cesaroDev_of_asymp {x : ℕ → ℝ} {L C : ℝ} (hC : ∀ k, |x k - L| ≤ C)
    (h : AsymptoticallyConverges x L) : Tendsto (cesaroDev x L) atTop (𝓝 0) := by
  obtain ⟨S, hS, hx⟩ := h
  rw [cesaroDev_eq]
  exact Nat.tendsto_cesaro_of_hasDensity_one_tendsto (fun k ↦ by rw [Real.dist_eq]; exact hC k)
    ((hasDensityOne_iff S).1 hS) hx

end Funktor.SB5
