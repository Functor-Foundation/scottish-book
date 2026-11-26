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

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.Algebra.Order.Floor.Semifield
public import Mathlib.Analysis.SpecificLimits.Basic

/-!
# Functions with zero integral over all dyadic cells

For `b > 0`, the dyadic cells of level `k` of `[0, b]` are the intervals
`[j b / 2 ^ k, (j + 1) b / 2 ^ k]` with `j < 2 ^ k`. An integrable function whose integral over
every dyadic cell vanishes is zero almost everywhere on `(0, b)`
(`intervalIntegral.ae_eq_zero_of_integral_dyadic_eq_zero`): its primitive vanishes at the dyadic
points, hence (by continuity) on `[0, b]`, and Lebesgue's differentiation theorem recovers the
function from its primitive.
-/

@[expose] public section

open MeasureTheory Set Finset Filter Topology
open scoped Interval

/-- A dyadic cell of `[0, b]` lies in `[0, b]`. -/
theorem Set.uIcc_dyadic_subset {b : ℝ} (hb : 0 < b) {k j : ℕ} (hj : j < 2 ^ k) :
    [[(j : ℝ) * b / 2 ^ k, ((j : ℝ) + 1) * b / 2 ^ k]] ⊆ [[(0 : ℝ), b]] := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have hj' : (j : ℝ) + 1 ≤ 2 ^ k := by exact_mod_cast hj
  rw [Set.uIcc_of_le (by gcongr; linarith), Set.uIcc_of_le hb.le]
  refine Icc_subset_Icc (by positivity) ?_
  rw [div_le_iff₀ hk]
  nlinarith

namespace Real

/-- The dyadic point `⌊2 ^ k t / b⌋ b / 2 ^ k` lies in `[t - b / 2 ^ k, t]`. -/
theorem natFloor_mul_div_mem_Icc {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) (k : ℕ) :
    (⌊2 ^ k * t / b⌋₊ : ℝ) * b / 2 ^ k ∈ Icc (t - b / 2 ^ k) t := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h0 : 0 ≤ 2 ^ k * t / b := by positivity
  have f1 := Nat.floor_le h0
  have f2 := Nat.lt_floor_add_one (2 ^ k * t / b)
  constructor
  · rw [sub_le_iff_le_add, ← add_div, le_div_iff₀ hk]
    rw [div_lt_iff₀ hb] at f2
    nlinarith
  · rw [div_le_iff₀ hk]
    rw [le_div_iff₀ hb] at f1
    nlinarith

/-- The dyadic points `⌊2 ^ k t / b⌋ b / 2 ^ k` tend to `t`. -/
theorem tendsto_natFloor_mul_div {b t : ℝ} (hb : 0 < b) (ht : 0 ≤ t) :
    Tendsto (fun k : ℕ ↦ (⌊2 ^ k * t / b⌋₊ : ℝ) * b / 2 ^ k) atTop (𝓝 t) := by
  have h1 : Tendsto (fun k : ℕ ↦ t - b / 2 ^ k) atTop (𝓝 t) := by
    have : Tendsto (fun k : ℕ ↦ b * (1 / 2) ^ k) atTop (𝓝 (b * 0)) :=
      (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)).const_mul b
    rw [mul_zero] at this
    have := this.const_sub t
    rw [sub_zero] at this
    refine this.congr fun k ↦ ?_
    rw [one_div, inv_pow, div_eq_mul_inv]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le h1 tendsto_const_nhds
    (fun k ↦ (natFloor_mul_div_mem_Icc hb ht k).1) (fun k ↦ (natFloor_mul_div_mem_Icc hb ht k).2)

theorem natFloor_mul_div_le_two_pow {b t : ℝ} (hb : 0 < b) (ht : t ≤ b) (k : ℕ) :
    ⌊2 ^ k * t / b⌋₊ ≤ 2 ^ k := by
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  refine Nat.floor_le_of_le ?_
  push_cast
  rw [div_le_iff₀ hb]
  nlinarith

/-- A function continuous on `[0, b]` which vanishes at all dyadic points `j b / 2 ^ k` of
`[0, b]` vanishes on `[0, b]`. -/
theorem eq_zero_of_continuousOn_of_dyadic {b : ℝ} (hb : 0 < b) {F : ℝ → ℝ}
    (hF : ContinuousOn F (Icc 0 b)) (h : ∀ k, ∀ j : ℕ, j ≤ 2 ^ k → F ((j : ℝ) * b / 2 ^ k) = 0) :
    ∀ t ∈ Icc 0 b, F t = 0 := by
  intro t ht
  have hmem : ∀ k : ℕ, (⌊2 ^ k * t / b⌋₊ : ℝ) * b / 2 ^ k ∈ Icc 0 b := fun k ↦
    ⟨by positivity, (natFloor_mul_div_mem_Icc hb ht.1 k).2.trans ht.2⟩
  have hT := (hF t ht).tendsto.comp
    (tendsto_nhdsWithin_iff.2 ⟨tendsto_natFloor_mul_div hb ht.1, Eventually.of_forall hmem⟩)
  exact tendsto_nhds_unique hT
    (tendsto_const_nhds.congr fun k ↦ (h k _ (natFloor_mul_div_le_two_pow hb ht.2 k)).symm)

end Real

namespace intervalIntegral

/-- A function whose primitive `t ↦ ∫ x in a..t, g x` vanishes on `(a, b)` is zero almost
everywhere on `(a, b)`. -/
theorem ae_eq_zero_of_integral_eq_zero {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [CompleteSpace E] {a b : ℝ} {g : ℝ → E} (hg : IntervalIntegrable g volume a b)
    (h : ∀ t ∈ Ioo a b, ∫ x in a..t, g x = 0) : ∀ᵐ x, x ∈ Ioo a b → g x = 0 := by
  filter_upwards [hg.ae_hasDerivAt_integral] with x hx hxI
  have hev : (fun y ↦ ∫ t in a..y, g t) =ᶠ[𝓝 x] fun _ ↦ (0 : E) := by
    filter_upwards [Ioo_mem_nhds hxI.1 hxI.2] with y hy using h y hy
  exact (hx (Icc_subset_uIcc (Ioo_subset_Icc_self hxI)) a left_mem_uIcc).unique
    ((hasDerivAt_const x (0 : E)).congr_of_eventuallyEq hev)

/-- If the integral of `g` over every dyadic cell of `[0, b]` vanishes, so does its primitive at
every dyadic point `j b / 2 ^ k`, `j ≤ 2 ^ k`. -/
theorem integral_dyadic_eq_zero_of_cells {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 b)
    (h : ∀ k, ∀ j : ℕ, j < 2 ^ k →
      ∫ x in ((j : ℝ) * b / 2 ^ k)..(((j : ℝ) + 1) * b / 2 ^ k), g x = 0)
    (k j : ℕ) (hj : j ≤ 2 ^ k) : ∫ x in (0 : ℝ)..((j : ℝ) * b / 2 ^ k), g x = 0 := by
  have hint : ∀ i < j,
      IntervalIntegrable g volume ((i : ℕ) * b / 2 ^ k) (((i + 1 : ℕ) : ℝ) * b / 2 ^ k) := by
    intro i hi
    have := hg.mono_set (uIcc_dyadic_subset hb (k := k) (j := i) (by omega))
    push_cast
    exact this
  have key := sum_integral_adjacent_intervals (a := fun i : ℕ ↦ (i : ℝ) * b / 2 ^ k) hint
  simp only [Nat.cast_zero, zero_mul, zero_div] at key
  rw [← key]
  refine sum_eq_zero fun i hi ↦ ?_
  push_cast
  exact h k i (by rw [Finset.mem_range] at hi; omega)

/-- A function integrable on `[0, b]` whose integral over every dyadic cell of `[0, b]` vanishes
is zero almost everywhere on `(0, b)`. -/
theorem ae_eq_zero_of_integral_dyadic_eq_zero {b : ℝ} (hb : 0 < b) {g : ℝ → ℝ}
    (hg : IntervalIntegrable g volume 0 b)
    (h : ∀ k, ∀ j : ℕ, j < 2 ^ k →
      ∫ x in ((j : ℝ) * b / 2 ^ k)..(((j : ℝ) + 1) * b / 2 ^ k), g x = 0) :
    ∀ᵐ x, x ∈ Ioo 0 b → g x = 0 :=
  ae_eq_zero_of_integral_eq_zero hg fun t ht ↦ Real.eq_zero_of_continuousOn_of_dyadic hb
    ((continuousOn_primitive_interval' hg left_mem_uIcc).mono Icc_subset_uIcc)
    (integral_dyadic_eq_zero_of_cells hb hg h) t (Ioo_subset_Icc_self ht)

end intervalIntegral
