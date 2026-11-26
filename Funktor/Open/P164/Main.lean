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
import FormalConjectures.ScottishBook.«164»

/-!
# Scottish Book Problem 164: the literal statement fails

For the points `0, 1/10, 2/10, 8/10, 9/10, 1` and the map `T` with `T 0 = 1/10`, `T (1/10) = 0`,
`T (2/10) = 1/10`, `T (8/10) = 9/10`, `T (9/10) = 1`, `T 1 = 9/10`, permissible steps never leave
the clusters `{0, 1/10, 2/10}` and `{8/10, 9/10, 1}`, whose diameters are smaller than `1/3`.
-/

namespace Funktor.Open.P164

open ScottishBook164

/-- The six points. -/
noncomputable def P : Finset ℝ := {0, 1 / 10, 2 / 10, 8 / 10, 9 / 10, 1}

/-- The transformation. -/
noncomputable def T (x : ℝ) : ℝ :=
  if x = 0 then 1 / 10 else if x = 1 / 10 then 0 else if x = 2 / 10 then 1 / 10
  else if x = 8 / 10 then 9 / 10 else if x = 9 / 10 then 1 else 9 / 10

/-- The left cluster. -/
def A (x : ℝ) : Prop := x = 0 ∨ x = 1 / 10 ∨ x = 2 / 10

/-- The right cluster. -/
def B (x : ℝ) : Prop := x = 8 / 10 ∨ x = 9 / 10 ∨ x = 1

theorem mem_P {x : ℝ} : x ∈ P ↔ A x ∨ B x := by
  simp only [P, Finset.mem_insert, Finset.mem_singleton, A, B]
  tauto

theorem T_A {x : ℝ} (h : A x) : T x = 1 / 10 ∨ T x = 0 := by
  rcases h with rfl | rfl | rfl <;> norm_num [T]

theorem T_B {x : ℝ} (h : B x) : T x = 9 / 10 ∨ T x = 1 := by
  rcases h with rfl | rfl | rfl <;> norm_num [T]

theorem neighbor_A {a r : ℝ} (ha : a = 1 / 10 ∨ a = 0) (h : IsNeighbor P a r) : A r := by
  obtain ⟨-, hr, hne, hb⟩ := h
  have h1 := hb (1 / 10) (mem_P.mpr (Or.inl (Or.inr (Or.inl rfl))))
  have h2 := hb (2 / 10) (mem_P.mpr (Or.inl (Or.inr (Or.inr rfl))))
  rcases mem_P.mp hr with hr | hr
  · exact hr
  · exfalso
    rcases ha with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      first | (norm_num at h1; done) | norm_num at h2

theorem neighbor_B {a r : ℝ} (ha : a = 9 / 10 ∨ a = 1) (h : IsNeighbor P a r) : B r := by
  obtain ⟨-, hr, hne, hb⟩ := h
  have h1 := hb (9 / 10) (mem_P.mpr (Or.inr (Or.inr (Or.inl rfl))))
  have h2 := hb (8 / 10) (mem_P.mpr (Or.inr (Or.inl rfl)))
  rcases mem_P.mp hr with hr | hr
  · exfalso
    rcases ha with rfl | rfl <;> rcases hr with rfl | rfl | rfl <;>
      first | (norm_num at h1; done) | norm_num at h2
  · exact hr

theorem step_A {q r : ℝ} (hq : A q) (h : Step P T q r) : A r := by
  rcases h with rfl | h
  · rcases T_A hq with h | h <;> rw [h] <;> simp [A]
  · exact neighbor_A (T_A hq) h

theorem step_B {q r : ℝ} (hq : B q) (h : Step P T q r) : B r := by
  rcases h with rfl | h
  · rcases T_B hq with h | h <;> rw [h] <;> simp [B]
  · exact neighbor_B (T_B hq) h

theorem reach_A {n : ℕ} {p q : ℝ} (h : ReachIn P T n p q) (hp : A p) : A q := by
  induction h with
  | refl => exact hp
  | step _ hs ih => exact step_A (ih hp) hs

theorem reach_B {n : ℕ} {p q : ℝ} (h : ReachIn P T n p q) (hp : B p) : B q := by
  induction h with
  | refl => exact hp
  | step _ hs ih => exact step_B (ih hp) hs

/-- Scottish Book Problem 164, as stated in `FormalConjectures/ScottishBook/164.lean`. -/
theorem main : type_of% scottish_book_164 := by
  rintro ⟨k, hk⟩
  obtain ⟨p₀, hp₀, q, -, hdist, m, -, hreach⟩ := hk P T (1 / 20) (by norm_num)
    (mem_P.mpr (Or.inl (Or.inl rfl))) (mem_P.mpr (Or.inr (Or.inr (Or.inr rfl))))
    (fun p hp ↦ by
      rcases mem_P.mp hp with h | h <;> rcases h with rfl | rfl | rfl <;> norm_num)
    (fun p hp ↦ by
      rcases mem_P.mp hp with h | h <;> rcases h with rfl | rfl | rfl <;>
        refine ⟨mem_P.mpr ?_, ?_⟩ <;> norm_num [T, A, B, abs_of_pos, abs_of_neg])
  rcases mem_P.mp hp₀ with h | h
  · have hq := reach_A hreach h
    rcases h with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      norm_num [abs_of_pos, abs_of_neg] at hdist
  · have hq := reach_B hreach h
    rcases h with rfl | rfl | rfl <;> rcases hq with rfl | rfl | rfl <;>
      norm_num [abs_of_pos, abs_of_neg] at hdist

end Funktor.Open.P164

#print axioms Funktor.Open.P164.main
