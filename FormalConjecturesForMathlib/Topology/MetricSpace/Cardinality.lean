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

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.SetTheory.Cardinal.Continuum

/-!
# A separable metric space has at most continuum many points

## Main statements

* `Cardinal.mk_le_continuum_of_separableSpace`
-/

@[expose] public section

universe u

namespace Cardinal

/-- A separable metric space has at most `𝔠` points: a point is determined by the indices of a
sequence of a fixed countable dense set converging to it. -/
theorem mk_le_continuum_of_separableSpace (E : Type u) [MetricSpace E]
    [TopologicalSpace.SeparableSpace E] : #E ≤ 𝔠 := by
  cases isEmpty_or_nonempty E
  · simp
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  choose s hs using fun (x : E) (k : ℕ) ↦
    Metric.denseRange_iff.1 hu x (1 / (k + 1)) Nat.one_div_pos_of_nat
  have hlim : ∀ x, Filter.Tendsto (fun k ↦ u (s x k)) Filter.atTop (nhds x) := by
    intro x
    rw [tendsto_iff_dist_tendsto_zero]
    refine squeeze_zero (fun _ ↦ dist_nonneg) (fun k ↦ ?_) tendsto_one_div_add_atTop_nhds_zero_nat
    rw [dist_comm]
    exact (hs x k).le
  have hinj : Function.Injective fun x ↦ ULift.up.{u} (s x) := fun x y hxy ↦
    tendsto_nhds_unique (hlim x) (by rw [show s x = s y from congrArg ULift.down hxy]; exact hlim y)
  refine (mk_le_of_injective hinj).trans ?_
  simp only [mk_uLift, mk_arrow, lift_id, mk_nat, aleph0_power_aleph0, lift_continuum, le_refl]

end Cardinal
