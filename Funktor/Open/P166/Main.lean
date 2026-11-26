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
import FormalConjectures.ScottishBook.«166»

/-!
# Scottish Book Problem 166 for the circle and the line

The case `M` = circle, `N` = line of Ulam's question: the group of all homeomorphisms of the circle
(the group `G^M_f` for a constant `f`) is not isomorphic to any group of homeomorphisms of the line
preserving a function, because it has an element of order three.

* `coe_pow`: the `n`-th power of a homeomorphism is its `n`-th iterate.
* `eq_one_of_strictMono`: a strictly increasing homeomorphism of the line of finite order is the
  identity.
* `sq_eq_one`: a homeomorphism of the line of finite order has square one.
* `rot`: the rotation of the circle by one third of a turn; `rot_pow_three`, `rot_ne_one`.
* `circle_line`: the statement `scottish_book_166.variants.circle_line`.
-/

namespace Funktor.Open.P166

open ScottishBook166

/-- The `n`-th power of a homeomorphism is its `n`-th iterate. -/
theorem coe_pow {X : Type*} [TopologicalSpace X] (T : X ≃ₜ X) (n : ℕ) : ⇑(T ^ n) = (⇑T)^[n] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    funext x
    rw [pow_succ', Homeomorph.mul_apply, ih, Function.iterate_succ_apply']

/-- A strictly increasing homeomorphism of the line of finite order is the identity. -/
theorem eq_one_of_strictMono (S : ℝ ≃ₜ ℝ) (hS : StrictMono S) {n : ℕ} (hn : 0 < n)
    (h : S ^ n = 1) : S = 1 := by
  have hit : ∀ x, (⇑S)^[n] x = x := fun x ↦ by
    rw [← coe_pow, h, Homeomorph.one_apply]
  ext x
  rw [Homeomorph.one_apply]
  rcases lt_trichotomy (S x) x with hx | hx | hx
  · have := hS.strictAnti_iterate_of_map_lt hx hn
    simp only [Function.iterate_zero, id_eq, hit] at this
    exact absurd this (lt_irrefl _)
  · exact hx
  · have := hS.strictMono_iterate_of_lt_map hx hn
    simp only [Function.iterate_zero, id_eq, hit] at this
    exact absurd this (lt_irrefl _)

/-- A homeomorphism of the line of finite order has square one. -/
theorem sq_eq_one (T : ℝ ≃ₜ ℝ) {n : ℕ} (hn : 0 < n) (h : T ^ n = 1) : T ^ 2 = 1 := by
  have hmono : StrictMono ⇑(T ^ 2) := by
    have hc : ⇑(T ^ 2) = ⇑T ∘ ⇑T := by
      funext x
      rw [pow_two, Homeomorph.mul_apply, Function.comp_apply]
    rw [hc]
    rcases T.continuous.strictMono_of_inj T.injective with hT | hT
    · exact hT.comp hT
    · exact hT.comp hT
  refine eq_one_of_strictMono (T ^ 2) hmono hn ?_
  rw [← pow_mul, mul_comm, pow_mul, h, one_pow]

/-- The rotation of the circle by one third of a turn. -/
noncomputable def rot : UnitAddCircle ≃ₜ UnitAddCircle :=
  Homeomorph.addLeft (((1 / 3 : ℝ) : UnitAddCircle))

theorem rot_pow_three : rot ^ 3 = 1 := by
  ext x
  have h3 : (((1 / 3 : ℝ) : UnitAddCircle)) + ((1 / 3 : ℝ) : UnitAddCircle)
      + ((1 / 3 : ℝ) : UnitAddCircle) = 0 := by
    rw [← AddCircle.coe_add, ← AddCircle.coe_add]
    have : (1 / 3 + 1 / 3 + 1 / 3 : ℝ) = 1 := by norm_num
    rw [this]
    exact AddCircle.coe_period 1
  simp only [pow_succ, pow_zero, one_mul, Homeomorph.mul_apply, Homeomorph.one_apply, rot,
    Homeomorph.coe_addLeft]
  rw [← add_assoc, ← add_assoc, h3, zero_add]

theorem rot_ne_one : rot ≠ 1 := by
  intro h
  have h0 : rot 0 = 0 := by rw [h, Homeomorph.one_apply]
  simp only [rot, Homeomorph.coe_addLeft, add_zero] at h0
  obtain ⟨k, hk⟩ := (AddCircle.coe_eq_zero_iff (1 : ℝ)).1 h0
  have h1 : (3 * k : ℝ) = 1 := by
    simp only [zsmul_eq_mul, mul_one] at hk
    linarith
  have h2 : (3 * k : ℤ) = 1 := by exact_mod_cast h1
  omega

/-- Scottish Book Problem 166 for `M` = circle, `N` = line:
`scottish_book_166.variants.circle_line`. -/
theorem circle_line : type_of% @scottish_book_166.variants.circle_line := by
  refine ⟨0, fun f ↦ ⟨fun e ↦ ?_⟩⟩
  let g : levelGroup ⇑(0 : C(UnitAddCircle, ℝ)) := ⟨rot, fun _ ↦ rfl⟩
  have hg3 : g ^ 3 = 1 := Subtype.ext rot_pow_three
  have hg : g ≠ 1 := fun h ↦ rot_ne_one (congrArg Subtype.val h)
  have he3 : (e g) ^ 3 = 1 := by rw [← map_pow, hg3, map_one]
  have hT3 : ((e g : levelGroup ⇑f) : ℝ ≃ₜ ℝ) ^ 3 = 1 := by
    have := congrArg Subtype.val he3
    simpa using this
  have hT2 : ((e g : levelGroup ⇑f) : ℝ ≃ₜ ℝ) ^ 2 = 1 := sq_eq_one _ (by norm_num) hT3
  have hT : ((e g : levelGroup ⇑f) : ℝ ≃ₜ ℝ) = 1 := by
    have h : ((e g : levelGroup ⇑f) : ℝ ≃ₜ ℝ) ^ 3 = ((e g : levelGroup ⇑f) : ℝ ≃ₜ ℝ) ^ 2 *
        ((e g : levelGroup ⇑f) : ℝ ≃ₜ ℝ) := pow_succ _ 2
    rw [hT3, hT2, one_mul] at h
    exact h.symm
  have : e g = 1 := Subtype.ext hT
  exact hg (e.injective (by rw [this, map_one]))

end Funktor.Open.P166

#print axioms Funktor.Open.P166.circle_line
