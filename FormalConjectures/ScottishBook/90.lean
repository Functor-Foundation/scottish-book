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
# Scottish Book Problem 90 (Ulam, Auerbach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 90, p. 175, and the
  commentary by J. Mycielski.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 90.
- M. Kuranishi, *On everywhere dense imbedding of free groups in Lie groups*, Nagoya Math. J. 2
  (1951), 63–71.
- J. Mycielski, *Almost every function is independent*, Fund. Math. 81 (1973), 43–48.

The entry recalls that every semisimple Lie group contains four elements generating a dense
subgroup and asks whether the number `4` can be lowered. According to the commentary, every
connected semisimple Lie group contains a dense free subgroup on two generators (Kuranishi), so
the answer is yes, down to `2`. One generator does not suffice for a non-commutative group: the
closure of a cyclic subgroup is commutative (variant `one_generator`).

*Formalization.* A Lie group is a smooth (`C^∞`) real Lie group in the sense of Mathlib, modelled on
a finite-dimensional real normed space `E`, Hausdorff and connected (connectedness is the
hypothesis of Kuranishi's theorem; without it the statement fails, e.g. for the discrete group
`(ℤ/2ℤ)³`, whose Lie algebra is zero and hence semisimple in Mathlib's sense, or for
`SO(3) × (ℤ/2ℤ)³`, since a dense subgroup must meet every component). The entry's own example, the
projective group `PGL(n, ℝ)`, is disconnected for even `n`; the statement covers its identity
component. Mathlib's convention also
makes the trivial group semisimple; the main statement holds for it trivially, while the variant
`free` needs `Nontrivial G`. A Lie group is *semisimple* if its
Lie algebra `GroupLieAlgebra` (the tangent space at `1` with the bracket of left-invariant vector
fields) is a semisimple real Lie algebra. Mathlib builds this bracket for groups of smoothness
`minSmoothness ℝ 3 = 3`, so we pass from `C^∞` to that class.
-/

@[expose] public section

namespace ScottishBook90

open scoped Manifold ContDiff

/-- Over `ℝ`, the smoothness class used by Mathlib for the Lie algebra of a Lie group is at most
`C^∞`. -/
@[category API, AMS 22]
theorem minSmoothness_three_le_infty : minSmoothness ℝ 3 ≤ (∞ : ℕ∞ω) := by
  rw [minSmoothness_of_isRCLikeNormedField]
  exact ENat.LEInfty.out

/-- A smooth real Lie group `G` modelled on `E` is *semisimple* if its Lie algebra (the tangent
space at the identity with the bracket of left-invariant vector fields) is a semisimple real Lie
algebra. -/
def IsSemisimpleLieGroup (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (G : Type*) [TopologicalSpace G] [ChartedSpace E G] [Group G] [LieGroup 𝓘(ℝ, E) ∞ G] :
    Prop :=
  letI : LieGroup 𝓘(ℝ, E) (minSmoothness ℝ 3) G := LieGroup.of_le minSmoothness_three_le_infty
  LieAlgebra.IsSemisimple ℝ (GroupLieAlgebra 𝓘(ℝ, E) G)

/--
It is known that every semisimple Lie group contains four elements generating a dense subgroup.
Can one lower the number `4`?

Yes: every connected semisimple Lie group contains two elements generating a dense subgroup
(M. Kuranishi 1951, according to the commentary in Mauldin 2015, p. 175).
-/
@[category research solved, AMS 22]
theorem scottish_book_90 {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [ConnectedSpace G] (hG : IsSemisimpleLieGroup E G) :
    ∃ a b : G, Dense ((Subgroup.closure {a, b} : Subgroup G) : Set G) := by
  sorry

/--
The stronger form given in the commentary: in a non-trivial connected semisimple Lie group the two
generators can be chosen to be free generators, i.e. the homomorphism from the free group on two
letters sending the letters to `a` and `b` is injective (Kuranishi 1951). Non-triviality is needed
because the trivial group has zero, hence (in Mathlib) semisimple, Lie algebra.
-/
@[category research solved, AMS 20 22]
theorem scottish_book_90.variants.free {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {G : Type*} [TopologicalSpace G] [ChartedSpace E G] [Group G]
    [LieGroup 𝓘(ℝ, E) ∞ G] [T2Space G] [ConnectedSpace G] [Nontrivial G]
    (hG : IsSemisimpleLieGroup E G) :
    ∃ a b : G, Dense ((Subgroup.closure {a, b} : Subgroup G) : Set G) ∧
      Function.Injective (FreeGroup.lift ![a, b]) := by
  sorry

/--
The number `2` cannot be lowered to `1` for a non-commutative group: in a Hausdorff topological
group the closure of a cyclic subgroup is commutative, so a single element generates a dense
subgroup only if the group is commutative. (Connecting this with semisimplicity, i.e. that a
non-trivial connected semisimple Lie group is not commutative, is not stated here.)
-/
@[category textbook, AMS 22]
theorem scottish_book_90.variants.one_generator {G : Type*} [TopologicalSpace G] [Group G]
    [IsTopologicalGroup G] [T2Space G] (hG : ∃ x y : G, x * y ≠ y * x) (a : G) :
    ¬ Dense ((Subgroup.zpowers a : Subgroup G) : Set G) := by
  sorry

/-- Sanity check: the hypotheses of `scottish_book_90` are satisfiable; the trivial group (modelled
on `PUnit`) is a semisimple Lie group in this sense, since a zero Lie algebra has no atoms among its
ideals. (A non-trivial example, e.g. `SO(3)`, is not available as a Lie group in Mathlib.) -/
@[category test, AMS 22]
theorem scottish_book_90.test_trivial : IsSemisimpleLieGroup PUnit (PUnit : Type)ˣ := by
  unfold IsSemisimpleLieGroup
  have : Subsingleton (GroupLieAlgebra 𝓘(ℝ, PUnit) (PUnit : Type)ˣ) :=
    show Subsingleton PUnit from inferInstance
  have hs : ∀ I J : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, PUnit) (PUnit : Type)ˣ), I = J := fun I J ↦ by
    ext x
    simp [Subsingleton.elim x 0]
  have hna : ∀ I : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, PUnit) (PUnit : Type)ˣ), ¬ IsAtom I :=
    fun I h ↦ h.1 (hs I ⊥)
  refine ⟨hs _ _, ?_, fun I h ↦ (hna I h).elim⟩
  have he : {I : LieIdeal ℝ (GroupLieAlgebra 𝓘(ℝ, PUnit) (PUnit : Type)ˣ) | IsAtom I} = ∅ :=
    Set.eq_empty_iff_forall_notMem.2 hna
  rw [he]
  exact sSupIndep_empty

end ScottishBook90
