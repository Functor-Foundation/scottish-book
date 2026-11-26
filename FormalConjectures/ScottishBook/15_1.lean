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
# Scottish Book Problem 15.1 (Mazur, Orlicz)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 15.1, pp. 81–82.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 15.1 and its
  addendum (Mazur, May 1, 1937).
- [Ko34] A. Kolmogoroff, *Zur Normierbarkeit eines allgemeinen topologischen linearen Raumes*,
  Studia Math. 5 (1934), 29–33.
- [Da40] M. M. Day, *The spaces `Lᵖ` with `0 < p < 1`*, Bull. Amer. Math. Soc. 46 (1940),
  816–823.
-/

@[expose] public section

open Topology

namespace ScottishBook15_1

/--
Is a space of type `(F)` (a complete metrizable topological vector space) in which some ball is
bounded necessarily of type `(B)` (normable)?

Answered negatively by Mazur in an addendum dated May 1, 1937 (Mauldin 2015, p. 82): the
sequence spaces `ℓᵖ` and the function spaces `Lᵖ` with `0 < p < 1`. We state the answer as "not
locally convex": a normable space is locally convex, so this answers the question. Conversely, by
Kolmogorov's normability criterion [Ko34] (a space is normable if and only if `0` has a bounded
convex neighbourhood), a space with a bounded neighbourhood of `0` is normable if and only if it is
locally convex, so the two forms are equivalent here. The literal form is
`scottish_book_15_1.variants.not_normable`. "Some ball is bounded" means that `0` has a bounded
neighbourhood (in the sense of topological vector spaces); in a metrizable space this agrees with
the sequential definition in the problem.
-/
@[category research solved, question, AMS 46]
theorem scottish_book_15_1 :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : UniformSpace E)
      (_ : IsUniformAddGroup E) (_ : ContinuousSMul ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.MetrizableSpace E),
      (∃ U ∈ 𝓝 (0 : E), Bornology.IsVonNBounded ℝ U) ∧ ¬ LocallyConvexSpace ℝ E := by
  sorry

/--
The literal form: "type `(B)`" read as "normable", i.e. the topology is given by a single
(semi)norm. It follows from `scottish_book_15_1`, since a space whose topology is given by a
seminorm is locally convex.
-/
@[category research solved, AMS 46]
theorem scottish_book_15_1.variants.not_normable :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : UniformSpace E)
      (_ : IsUniformAddGroup E) (_ : ContinuousSMul ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.MetrizableSpace E),
      (∃ U ∈ 𝓝 (0 : E), Bornology.IsVonNBounded ℝ U) ∧
        ¬ ∃ p : Seminorm ℝ E, WithSeminorms (fun _ : Fin 1 ↦ p) := by
  sorry

/--
Mazur's second example in the addendum, the function space `Lᵖ[0, 1]` with `0 < p < 1`, is far
from normable: its only continuous linear functional is `0` [Da40]. We state only the existence
of such a space (with `Lᵖ` as the intended witness): a complete metrizable space with a bounded
neighbourhood of `0`, not reduced to `0`, whose continuous dual is trivial. By the Hahn–Banach
theorem (the space is Hausdorff, being metrizable) such a space is not locally convex, so this
variant implies `scottish_book_15_1`.
-/
@[category research solved, AMS 46]
theorem scottish_book_15_1.variants.trivial_dual :
    ∃ (E : Type) (_ : AddCommGroup E) (_ : Module ℝ E) (_ : UniformSpace E)
      (_ : IsUniformAddGroup E) (_ : ContinuousSMul ℝ E) (_ : CompleteSpace E)
      (_ : TopologicalSpace.MetrizableSpace E),
      (∃ U ∈ 𝓝 (0 : E), Bornology.IsVonNBounded ℝ U) ∧ Nontrivial E ∧
        ∀ φ : E →L[ℝ] ℝ, φ = 0 := by
  sorry

end ScottishBook15_1
