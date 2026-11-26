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

public import Mathlib.Data.Fintype.EquivFin
public import Mathlib.Data.Fintype.Lattice
public import Mathlib.Order.Max

/-!
# A uniform strict lower bound for finitely many values

If finitely many values `f i` (those with `P i`) are all strictly above `a`, then a single `c > a`
lies below all of them. In a field this is the familiar "a positive lower bound for finitely many
positive numbers", used to fix constants by a finiteness argument instead of a computation.

* `Finite.exists_gt_forall_le`: the statement for a predicate `P` on a finite type, in a linear
  order without a maximal element (needed when no `i` satisfies `P`);
* `Finite.exists_pos_forall_le`: the special case `a = 0`.
-/

@[expose] public section

variable {ι α : Type*} [LinearOrder α]

/-- Finitely many values strictly above `a` admit a common strict lower bound above `a`. -/
theorem Finite.exists_gt_forall_le [Finite ι] [NoMaxOrder α] (f : ι → α) (P : ι → Prop) {a : α}
    (hf : ∀ i, P i → a < f i) : ∃ c > a, ∀ i, P i → c ≤ f i := by
  rcases isEmpty_or_nonempty {i // P i} with h | h
  · obtain ⟨c, hc⟩ := exists_gt a
    exact ⟨c, hc, fun i hi => (h.false ⟨i, hi⟩).elim⟩
  · obtain ⟨⟨i₀, hi₀⟩, h₀⟩ := Finite.exists_min (fun x : {i // P i} => f x)
    exact ⟨f i₀, hf i₀ hi₀, fun i hi => h₀ ⟨i, hi⟩⟩

/-- Finitely many positive values admit a common positive lower bound. -/
theorem Finite.exists_pos_forall_le [Finite ι] [Zero α] [NoMaxOrder α] (f : ι → α) (P : ι → Prop)
    (hf : ∀ i, P i → 0 < f i) : ∃ c > 0, ∀ i, P i → c ≤ f i :=
  Finite.exists_gt_forall_le f P hf

end
