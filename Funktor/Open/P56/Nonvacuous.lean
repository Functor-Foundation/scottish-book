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
import FormalConjectures.ScottishBook.«56»

/-!
# Scottish Book Problem 56: the hypotheses are satisfiable

There is a `ℚ`-linear functional `f : ℝ → ℚ` with `f 1 = 1`. Viewed as a function `ℝ → ℝ` it is a
functional of degree one; it is not continuous, because a continuous additive function is
`ℝ`-linear, which would give `f √2 = √2`.
-/

namespace Funktor.Open.P56

open ScottishBook56

theorem exists_discontinuous : type_of% scottish_book_56.variants.exists_discontinuous := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_eq_one ℚ (x := (1 : ℝ)) one_ne_zero
  refine ⟨fun x ↦ ((f x : ℚ) : ℝ), fun x h ↦ ⟨![((f x : ℚ) : ℝ), ((f h : ℚ) : ℝ)], fun t ↦ ?_⟩, ?_⟩
  · have e : x + (t : ℝ) • h = x + t • h := by
      rw [Rat.smul_def, smul_eq_mul]
    change ((f (x + (t : ℝ) • h) : ℚ) : ℝ) = _
    rw [e, map_add, map_smul, Fin.sum_univ_two]
    simp
    ring
  · intro hc
    let G : ℝ →+ ℝ :=
      AddMonoidHom.mk' (fun x ↦ ((f x : ℚ) : ℝ)) fun x y ↦ by rw [map_add]; push_cast; ring
    have h1 := map_real_smul G hc (√2) 1
    have h2 : G (√2 • 1) = ((f √2 : ℚ) : ℝ) := by simp [G]
    have h3 : G 1 = 1 := by simp [G, hf]
    rw [h2, h3, smul_eq_mul, mul_one] at h1
    exact irrational_sqrt_two ⟨f √2, h1⟩

end Funktor.Open.P56

#print axioms Funktor.Open.P56.exists_discontinuous
