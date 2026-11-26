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

public import Mathlib.Topology.Instances.AddCircle.Real
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# The circle has no isolated points

`AddCircle.nhdsNE_neBot`: the punctured neighbourhoods of every point of `AddCircle T` form a
nontrivial filter. With it, Mathlib's instance for Haar measures gives
`NullSingletonClass AddCircle.haarAddCircle` (and the same for `volume`), so countable subsets of
the circle are null. Used for Problem 152 of the Scottish Book.
-/

@[expose] public section

open Filter Topology

namespace AddCircle

variable {T : ℝ} [hT : Fact (0 < T)]

/-- The circle has no isolated points. -/
instance nhdsNE_neBot (x : AddCircle T) : (𝓝[≠] x).NeBot := by
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective x
  rw [← mem_closure_iff_nhdsWithin_neBot]
  have hT0 := hT.out
  have hlim : Tendsto (fun n : ℕ ↦ ((s + T / (n + 2) : ℝ) : AddCircle T)) atTop
      (𝓝 ((s : ℝ) : AddCircle T)) := by
    have : Tendsto (fun n : ℕ ↦ s + T / ((n : ℝ) + 2)) atTop (𝓝 (s + 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.div_atTop
        (tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop))
    rw [add_zero] at this
    exact (continuous_quotient_mk'.tendsto s).comp this
  refine mem_closure_of_tendsto hlim (Eventually.of_forall fun n ↦ ?_)
  intro h
  rw [Set.mem_singleton_iff] at h
  have hpos : 0 < T / ((n : ℝ) + 2) := by positivity
  have hlt : T / ((n : ℝ) + 2) < T := by
    rw [div_lt_iff₀ (by positivity)]
    nlinarith [(n.cast_nonneg : (0 : ℝ) ≤ n)]
  have := (AddCircle.coe_eq_coe_iff_of_mem_Ico (a := s)
    ⟨by linarith, by linarith⟩ ⟨le_rfl, by linarith⟩).1 h
  linarith

end AddCircle
