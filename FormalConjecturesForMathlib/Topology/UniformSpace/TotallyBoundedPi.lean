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

public import Mathlib.Topology.UniformSpace.Pi

/-!
# Products of totally bounded sets

A product of totally bounded sets in a product of uniform spaces is totally bounded, for an
arbitrary index type (the uniform analogue of Tychonoff's theorem, proved with ultrafilters).

## Main results

* `TotallyBounded.univ_pi`: if every `t i` is totally bounded, so is `Set.univ.pi t`.
-/

@[expose] public section

open Filter Set

variable {ι : Type*} {α : ι → Type*} [∀ i, UniformSpace (α i)]

/-- A product of totally bounded sets is totally bounded. -/
theorem TotallyBounded.univ_pi {t : ∀ i, Set (α i)} (ht : ∀ i, TotallyBounded (t i)) :
    TotallyBounded (univ.pi t) := by
  rw [totallyBounded_iff_ultrafilter]
  intro f hf
  rw [cauchy_pi_iff']
  intro i
  refine totallyBounded_iff_ultrafilter.1 (ht i) (f.map (Function.eval i)) ?_
  rw [Ultrafilter.coe_map, le_principal_iff, mem_map]
  exact mem_of_superset (le_principal_iff.1 hf) fun x hx ↦ hx i (mem_univ i)
