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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.Topology.Instances.CantorSet

/-!
# The Cantor set has Lebesgue measure zero

The `n`-th pre-Cantor set is the union of two copies of the previous one scaled by `1 / 3`, so its
measure is at most `(2 / 3) ^ n`; the Cantor set lies in all of them.

## Main statements

* `Real.volume_preCantorSet_le`
* `Real.volume_cantorSet`
-/

@[expose] public section

open MeasureTheory

namespace Real

/-- The `n`-th pre-Cantor set has measure at most `(2 / 3) ^ n` (as `(2 * ofReal (1 / 3)) ^ n`). -/
theorem volume_preCantorSet_le (n : ℕ) :
    volume (preCantorSet n) ≤ (2 * ENNReal.ofReal (1 / 3)) ^ n := by
  induction n with
  | zero => simp [Real.volume_Icc]
  | succ n ih =>
    have e1 : (fun x : ℝ ↦ x / 3) = ⇑(AffineMap.homothety (0 : ℝ) (1 / 3 : ℝ)) := by
      funext x
      rw [AffineMap.homothety_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    have e2 : (fun x : ℝ ↦ (2 + x) / 3) = ⇑(AffineMap.homothety (1 : ℝ) (1 / 3 : ℝ)) := by
      funext x
      rw [AffineMap.homothety_apply]
      simp only [vsub_eq_sub, vadd_eq_add, smul_eq_mul]
      ring
    rw [preCantorSet_succ, pow_succ]
    calc volume ((fun x : ℝ ↦ x / 3) '' preCantorSet n ∪ (fun x ↦ (2 + x) / 3) '' preCantorSet n)
        ≤ volume ((fun x : ℝ ↦ x / 3) '' preCantorSet n) +
          volume ((fun x : ℝ ↦ (2 + x) / 3) '' preCantorSet n) := measure_union_le _ _
      _ = 2 * ENNReal.ofReal (1 / 3) * volume (preCantorSet n) := by
          rw [e1, e2, Measure.addHaar_image_homothety, Measure.addHaar_image_homothety,
            Module.finrank_self, pow_one, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 3)]
          ring
      _ ≤ 2 * ENNReal.ofReal (1 / 3) * (2 * ENNReal.ofReal (1 / 3)) ^ n := by gcongr
      _ = (2 * ENNReal.ofReal (1 / 3)) ^ n * (2 * ENNReal.ofReal (1 / 3)) := mul_comm _ _

/-- The Cantor set has Lebesgue measure zero. -/
theorem volume_cantorSet : volume cantorSet = 0 := by
  have hr : 2 * ENNReal.ofReal (1 / 3) < 1 := by
    rw [show (2 : ENNReal) = ENNReal.ofReal 2 by simp, ← ENNReal.ofReal_mul (by norm_num),
      ENNReal.ofReal_lt_one]
    norm_num
  refine le_antisymm (ge_of_tendsto' (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one hr)
    fun n ↦ ?_) (by simp)
  exact (measure_mono fun x hx ↦ Set.mem_iInter.mp hx n).trans (volume_preCantorSet_le n)

end Real
