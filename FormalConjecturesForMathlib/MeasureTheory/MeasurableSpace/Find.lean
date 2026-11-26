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

public import Mathlib.MeasureTheory.MeasurableSpace.Constructions

/-!
# Evaluation at the first index satisfying a measurable condition

If `p n` are measurable conditions and `g n`, `k` measurable functions, then
`x ↦ g (Nat.find h) x` (where `h : ∃ n, p n x`), with the default `k x` when no index works, is
measurable. This extends `Measurable.find`, which assumes that some index always works.

## Main statements

* `measurable_dite_find`.
-/

@[expose] public section

open Set

open Classical in
/-- If `p n` are measurable conditions and `g n`, `k` measurable functions, then evaluating
`g` at the first index `n` with `p n x` (and `k` when there is none) is measurable. -/
theorem measurable_dite_find {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {p : ℕ → α → Prop} (hp : ∀ n, MeasurableSet {x | p n x}) {g : ℕ → α → β}
    (hg : ∀ n, Measurable (g n)) {k : α → β} (hk : Measurable k) :
    Measurable fun x ↦ if h : ∃ n, p n x then g (Nat.find h) x else k x := by
  have hA : MeasurableSet {x | ∃ n, p n x} := by rw [ofPred_exists]; exact .iUnion hp
  have htot : ∀ x, ∃ n, p n x ∨ ¬ ∃ m, p m x := fun x ↦ by
    by_cases h : ∃ m, p m x
    exacts [h.imp fun _ ↦ .inl, ⟨0, .inr h⟩]
  have hF := Measurable.find (p := fun n x ↦ p n x ∨ ¬ ∃ m, p m x) hg
    (fun n ↦ (hp n).union hA.compl) htot
  have heq : (fun x ↦ if h : ∃ n, p n x then g (Nat.find h) x else k x) =
      {x | ∃ n, p n x}.piecewise (fun x ↦ g (Nat.find (htot x)) x) k := by
    funext x
    by_cases h : ∃ n, p n x
    · simp only [piecewise, mem_ofPred_eq, dif_pos h, if_pos h]
      congr 1
      exact (Nat.find_congr' fun {n} ↦ by simp [h]).symm
    · simp [piecewise, h]
  exact heq ▸ hF.piecewise hA hk
