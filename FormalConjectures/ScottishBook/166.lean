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
# Scottish Book Problem 166 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 166 (p. 262, no
  commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 166.
-/

@[expose] public section

namespace ScottishBook166

/-- The group `G^M_f` of all homeomorphisms `T` of `M` onto itself such that `f (T p) = f p` for
all `p`. -/
def levelGroup {M : Type*} [TopologicalSpace M] (f : M → ℝ) : Subgroup (M ≃ₜ M) where
  carrier := {T | ∀ p, f (T p) = f p}
  mul_mem' {S T} hS hT p := by
    rw [Homeomorph.mul_apply, hS, hT]
  one_mem' _ := rfl
  inv_mem' {T} hT p := by
    have h := hT (T⁻¹ p)
    rw [Homeomorph.inv_apply, Homeomorph.apply_symm_apply] at h
    rw [Homeomorph.inv_apply, h]

/--
Let `M` be a topological manifold and `f` a real-valued continuous function on `M`. Denote by
`G^M_f` the group of all homeomorphisms `T` of `M` onto itself such that `f (T p) = f p` for all
`p`. If `N` is a manifold not homeomorphic to `M`, does there exist `f₀` such that `G^M_{f₀}` is not
isomorphic to any `G^N_f`?

We read "manifold" as a connected, Hausdorff, second countable, locally Euclidean space, and
"isomorphic" as isomorphic as abstract groups. Connectedness matters: for `M` the circle and `N`
the disjoint union of a circle and a line the answer is negative for a trivial reason (extend `f₀`
by an injective function on the line, with values outside the range of `f₀`; the group does not
change). No commentary in the 1981 and 2015 editions and no literature known to us; for the two
connected one-dimensional manifolds see the variants below. We state the positive answer; whether
it holds is open.
-/
@[category research open, question, AMS 54 57]
theorem scottish_book_166 :
    ∀ (m n : ℕ) (M N : Type) [TopologicalSpace M] [TopologicalSpace N] [T2Space M] [T2Space N]
      [SecondCountableTopology M] [SecondCountableTopology N] [ConnectedSpace M] [ConnectedSpace N]
      [ChartedSpace (EuclideanSpace ℝ (Fin m)) M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N],
      IsEmpty (M ≃ₜ N) →
        ∃ f₀ : C(M, ℝ), ∀ f : C(N, ℝ), IsEmpty (levelGroup ⇑f₀ ≃* levelGroup ⇑f) := by
  sorry

/--
The case `M` = circle, `N` = line: the answer is positive, with `f₀` constant. Then `G^M_{f₀}` is
the group of all homeomorphisms of the circle, which contains an element of order three (a
rotation), while a homeomorphism of the line of finite order has order at most two (an increasing
one of finite order is the identity). Proved in `Funktor/Open/P166/Main.lean`; not reviewed by a
human.
-/
@[category research solved, AMS 54 57]
theorem scottish_book_166.variants.circle_line :
    ∃ f₀ : C(UnitAddCircle, ℝ), ∀ f : C(ℝ, ℝ), IsEmpty (levelGroup ⇑f₀ ≃* levelGroup ⇑f) := by
  sorry

/--
The case `M` = line, `N` = circle: the answer is positive, with `f₀ x` = the distance from `x` to
the nearest integer. Then `G^M_{f₀}` is countable (it is the infinite dihedral group) and contains
an element of infinite order (the translation by one). On the circle, a group `G^N_f` is
uncountable if `f` is constant on some nonempty open set, and consists of elements of finite order
otherwise. Proved in `Funktor/Open/P166/Bump.lean` (`Funktor.Open.P166.line_circle`); not reviewed
by a human.
-/
@[category research solved, AMS 54 57]
theorem scottish_book_166.variants.line_circle :
    ∃ f₀ : C(ℝ, ℝ), ∀ f : C(UnitAddCircle, ℝ), IsEmpty (levelGroup ⇑f₀ ≃* levelGroup ⇑f) := by
  sorry

end ScottishBook166
