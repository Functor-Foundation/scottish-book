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
import FormalConjectures.ScottishBook.«188_1»

/-!
# Scottish Book Problem 188.1: the first question has a negative answer

`z x y = 2 x y / (x² + y²)` is `C¹` (hence absolutely continuous) on every line parallel to an
axis, while `t ↦ z t t` is `1` for `t ≠ 0` and `0` at `0`, so it is not even continuous.
-/

namespace Funktor.Open.P188_1

open ScottishBook188_1

theorem line_ac (c : ℝ) :
    AbsolutelyContinuousOnInterval (fun y : ℝ ↦ 2 * c * y / (c ^ 2 + y ^ 2)) 0 1 := by
  by_cases hc : c = 0
  · have : (fun y : ℝ ↦ 2 * c * y / (c ^ 2 + y ^ 2)) = fun _ ↦ (0 : ℝ) := by
      funext y
      simp [hc]
    rw [this]
    exact contDiffOn_const.absolutelyContinuousOnInterval
  · have hpos : ∀ y : ℝ, c ^ 2 + y ^ 2 ≠ 0 := fun y ↦ by
      have : 0 < c ^ 2 := by positivity
      positivity
    have hcd : ContDiff ℝ 1 (fun y : ℝ ↦ 2 * c * y / (c ^ 2 + y ^ 2)) :=
      ContDiff.div (by fun_prop) (by fun_prop) hpos
    exact hcd.contDiffOn.absolutelyContinuousOnInterval

theorem main : type_of% scottish_book_188_1 := by
  intro h
  have hid : AbsolutelyContinuousOnInterval (fun t : ℝ ↦ t) 0 1 :=
    contDiffOn_id.absolutelyContinuousOnInterval
  have hac := h (fun x y ↦ 2 * x * y / (x ^ 2 + y ^ 2)) (fun c _ ↦ line_ac c)
    (fun c _ ↦ by
      have e : (fun x : ℝ ↦ 2 * x * c / (x ^ 2 + c ^ 2)) =
          fun x : ℝ ↦ 2 * c * x / (c ^ 2 + x ^ 2) := by
        funext x
        ring
      rw [e]
      exact line_ac c)
    (fun t ↦ t) (fun t ↦ t) hid hid (fun t ht ↦ ⟨ht, ht⟩)
  have hcont := hac.continuousOn 0 Set.left_mem_uIcc
  rw [Metric.continuousWithinAt_iff] at hcont
  obtain ⟨δ, hδ, hd⟩ := hcont (1 / 2) (by norm_num)
  have hx0 : 0 < min δ 1 / 2 := by positivity
  have hx1 : min δ 1 / 2 ≤ 1 := by
    have := min_le_right δ 1
    linarith
  have hxδ : min δ 1 / 2 < δ := by
    have := min_le_left δ 1
    linarith
  have hmem : min δ 1 / 2 ∈ Set.uIcc (0 : ℝ) 1 := by
    rw [Set.uIcc_of_le zero_le_one]
    exact ⟨hx0.le, hx1⟩
  have h1 := hd hmem (by rw [Real.dist_eq, sub_zero, abs_of_pos hx0]; exact hxδ)
  have hval : 2 * (min δ 1 / 2) * (min δ 1 / 2) / ((min δ 1 / 2) ^ 2 + (min δ 1 / 2) ^ 2) = 1 := by
    field_simp
    ring
  simp only [hval] at h1
  norm_num at h1

end Funktor.Open.P188_1

#print axioms Funktor.Open.P188_1.main
