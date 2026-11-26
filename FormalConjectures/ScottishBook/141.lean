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

public import FormalConjecturesUtil

/-!
# Scottish Book entry 141 (Ulam; theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 141, p. 241 (no
  commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 141.
- P. R. Halmos, J. von Neumann, *Operator methods in classical mechanics. II*, Ann. of Math. 43
  (1942), 332–350 (eigenvalue invariants of measure-preserving maps with discrete spectrum; the
  conjugacy here need not preserve measure, and the intended statement follows from the same
  eigenvalue computation, see `variants.not_neg`).

*Reading.* "Equivalent" is taken in the sense of the preceding entry 140 (also Ulam's): `f` and `g`
are equivalent if `f = h g h⁻¹` for some `h` in the group. Since the entry speaks of a group, its
elements are bijections; a measurable bijection of the circle has a measurable inverse
(Lusin–Souslin), so `MeasurableEquiv` is no restriction. The Book gives no proof, and we know of no
published proof by Ulam. Angles are measured in full turns, so "irrational" means an irrational
fraction of a full turn (in radians, `2π/3` is irrational but gives a rotation of finite order). The
analogous statement for spheres is not recorded: in higher dimensions (rotations of `ℝᵏ`, `k ≥ 4`)
"rotation through an angle" is ambiguous.
-/

@[expose] public section

namespace ScottishBook141

local notation "𝕋" => AddCircle (1 : ℝ)

/-- The rotations by `α` and `β` are conjugate in the group of measurable bijections of the
circle. -/
def RotationsConjugate (α β : ℝ) : Prop :=
  ∃ h : 𝕋 ≃ᵐ 𝕋, ∀ x : 𝕋, h (x + α) = h x + β

/--
Theorem (Ulam): in the group of one-to-one measurable transformations of the circle, two rotations
through different irrational angles are not equivalent (conjugate).

Read literally, the statement is false: the rotations by `α` and `-α` are different, and the
reflection `x ↦ -x` conjugates one into the other. The intended statement excludes `β = ±α`, see
`variants.not_neg`. Angles are measured in full turns (`AddCircle 1`).
-/
@[category research solved, AMS 28 37]
theorem scottish_book_141 :
    ¬ ∀ α β : ℝ, Irrational α → Irrational β → (α : 𝕋) ≠ β → ¬ RotationsConjugate α β := by
  sorry

/-- The intended statement: the rotation by an irrational angle `α` is not conjugate by a
measurable bijection to the rotation by `β` unless `β = ±α` (in particular `β` must be irrational,
so it need not be assumed). The function `x ↦ e(h x)` is an eigenfunction of the rotation by `α`
with eigenvalue `e(β)`, so `β` is an integer multiple of `α`, and symmetrically. -/
@[category research solved, AMS 28 37]
theorem scottish_book_141.variants.not_neg (α β : ℝ) (hα : Irrational α)
    (h₁ : (α : 𝕋) ≠ β) (h₂ : (α : 𝕋) ≠ -β) : ¬ RotationsConjugate α β := by
  sorry

/-- The complete answer: for irrational `α`, the rotations by `α` and `β` are conjugate by a
measurable bijection exactly when `β = ±α` on the circle. -/
@[category research solved, AMS 28 37]
theorem scottish_book_141.variants.iff (α β : ℝ) (hα : Irrational α) :
    RotationsConjugate α β ↔ (α : 𝕋) = β ∨ (α : 𝕋) = -β := by
  sorry

/-- Semiconjugacy: if a measurable map `h` of the circle, not necessarily injective, satisfies
`h (x + α) = h x + β`, then `β` is an integer multiple of `α` on the circle. -/
@[category research solved, AMS 28 37]
theorem scottish_book_141.variants.semiconj (α β : ℝ) (h : 𝕋 → 𝕋) (hm : Measurable h)
    (hh : ∀ x : 𝕋, h (x + α) = h x + β) : ∃ k : ℤ, k • (α : 𝕋) = β := by
  sorry

end ScottishBook141
