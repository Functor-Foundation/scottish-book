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

public import Mathlib.Data.Nat.Find

/-!
# Counters that grow by at most one

A sequence of natural numbers that starts at `0`, grows by at most one per step and is unbounded
takes every value, and it takes it at a step where it grows (a discrete intermediate value
theorem).

## Main statements

* `Nat.exists_eq_and_succ_eq_of_unbounded`
-/

@[expose] public section

namespace Nat

/-- A counter starting at `0`, growing by at most one per step and unbounded, takes every value
`j` at a step where it grows. -/
theorem exists_eq_and_succ_eq_of_unbounded {f : ℕ → ℕ} (h0 : f 0 = 0)
    (hs : ∀ k, f (k + 1) ≤ f k + 1) (hu : ∀ j, ∃ k, j < f k) (j : ℕ) :
    ∃ k, f k = j ∧ f (k + 1) = j + 1 := by
  classical
  have hm := Nat.find_spec (hu j)
  have hpos : Nat.find (hu j) ≠ 0 := by
    intro h; rw [h, h0] at hm; omega
  obtain ⟨m, hm'⟩ : ∃ m, Nat.find (hu j) = m + 1 := ⟨_, (Nat.succ_pred_eq_of_ne_zero hpos).symm⟩
  have hlt : ¬ j < f m := Nat.find_min (hu j) (by omega)
  rw [hm'] at hm
  have := hs m
  exact ⟨m, by omega, by omega⟩

end Nat
