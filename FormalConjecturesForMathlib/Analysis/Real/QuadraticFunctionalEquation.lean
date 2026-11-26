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

public import Mathlib.Topology.Algebra.Order.Archimedean
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Continuous solutions of the quadratic functional equation on `ℝ`

A continuous `f : ℝ → ℝ` with `f (x + y) + f (x - y) = 2 f x + 2 f y` (the parallelogram law) is
`f x = f 1 * x ^ 2`: the equation gives `f (n x) = n² f x` by a two-step induction, hence
`f q = f 1 q²` for rational `q`, and continuity extends this to `ℝ`.

## Main results

* `Real.eq_mul_sq_of_add_add_sub`, from `Real.map_zero_of_add_add_sub`,
  `Real.map_neg_of_add_add_sub`, `Real.map_natCast_mul_of_add_add_sub` (`f (n y) = n² f y`) and
  `Real.map_ratCast_of_add_add_sub` (`f q = f 1 q²` for rational `q`).
-/

@[expose] public section

namespace Real

variable {f : ℝ → ℝ}

/- ### Consequences of the quadratic functional equation -/

/-- A solution of the quadratic functional equation vanishes at `0`. -/
theorem map_zero_of_add_add_sub (h : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) :
    f 0 = 0 := by
  have := h 0 0
  simp at this
  linarith

/-- A solution of the quadratic functional equation is even. -/
theorem map_neg_of_add_add_sub (h : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (y : ℝ) :
    f (-y) = f y := by
  have := h 0 y
  simp [map_zero_of_add_add_sub h] at this
  linarith

/-- A solution of the quadratic functional equation satisfies `f (n y) = n² f y` for `n : ℕ`. -/
theorem map_natCast_mul_of_add_add_sub
    (h : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (n : ℕ) (y : ℝ) :
    f (n * y) = n ^ 2 * f y := by
  have key : ∀ n : ℕ, f (n * y) = n ^ 2 * f y ∧ f ((n + 1 : ℕ) * y) = (n + 1 : ℕ) ^ 2 * f y := by
    intro n
    induction n with
    | zero => simp [map_zero_of_add_add_sub h]
    | succ n ih =>
      refine ⟨ih.2, ?_⟩
      have e := h ((n + 1 : ℕ) * y) y
      have e1 : ((n + 1 : ℕ) : ℝ) * y + y = ((n + 1 + 1 : ℕ) : ℝ) * y := by push_cast; ring
      have e2 : ((n + 1 : ℕ) : ℝ) * y - y = (n : ℝ) * y := by push_cast; ring
      rw [e1, e2, ih.1, ih.2] at e
      push_cast at e ⊢
      linarith
  exact (key n).1

/-- A solution of the quadratic functional equation satisfies `f q = f 1 * q²` for rational
`q`. -/
theorem map_ratCast_of_add_add_sub (h : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y)
    (q : ℚ) : f q = f 1 * (q : ℝ) ^ 2 := by
  have hint : ∀ m : ℤ, f m = m ^ 2 * f 1 := by
    intro m
    rcases Int.eq_nat_or_neg m with ⟨n, rfl | rfl⟩
    · simpa using map_natCast_mul_of_add_add_sub h n 1
    · simpa [map_neg_of_add_add_sub h] using map_natCast_mul_of_add_add_sub h n 1
  have hd : (q.den : ℝ) ≠ 0 := by exact_mod_cast q.den_ne_zero
  have e := map_natCast_mul_of_add_add_sub h q.den q
  have hq : (q.den : ℝ) * q = q.num := by
    rw [mul_comm]; exact_mod_cast Rat.mul_den_eq_num q
  rw [hq, hint] at e
  refine mul_right_cancel₀ (pow_ne_zero 2 hd) ?_
  calc f q * (q.den : ℝ) ^ 2 = (q.num : ℝ) ^ 2 * f 1 := by rw [e]; ring
    _ = f 1 * (q : ℝ) ^ 2 * (q.den : ℝ) ^ 2 := by rw [← hq]; ring

end Real

/- ### Continuous solutions -/

/-- A continuous solution `f : ℝ → ℝ` of the quadratic functional equation
`f (x + y) + f (x - y) = 2 f x + 2 f y` is `f x = f 1 * x ^ 2`. -/
theorem Real.eq_mul_sq_of_add_add_sub {f : ℝ → ℝ} (hf : Continuous f)
    (h : ∀ x y, f (x + y) + f (x - y) = 2 * f x + 2 * f y) (x : ℝ) : f x = f 1 * x ^ 2 :=
  congrFun ((Rat.denseRange_cast (𝕜 := ℝ)).equalizer hf
    (by fun_prop : Continuous fun x : ℝ ↦ f 1 * x ^ 2) (funext (map_ratCast_of_add_add_sub h))) x
