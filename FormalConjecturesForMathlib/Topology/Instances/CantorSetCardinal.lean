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

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Instances.CantorSet

/-!
# The Cantor set has the cardinality of the continuum

The Cantor set is in bijection with `ℕ → Bool` (`cantorSetEquivNatToBool`), so it has
cardinality `𝔠` and in particular is uncountable.

## Main statements

* `Cardinal.mk_cantorSet`
* `not_countable_cantorSet`
-/

@[expose] public section

open Cardinal

/-- The Cantor set has the cardinality of the continuum. -/
theorem Cardinal.mk_cantorSet : #cantorSet = 𝔠 := by
  rw [Cardinal.mk_congr cantorSetEquivNatToBool, ← two_power_aleph0]
  simp

/-- The Cantor set is uncountable. -/
theorem not_countable_cantorSet : ¬ cantorSet.Countable := by
  rw [← Set.countable_coe_iff, ← Cardinal.mk_le_aleph0_iff, Cardinal.mk_cantorSet, not_le]
  exact Cardinal.aleph0_lt_continuum
