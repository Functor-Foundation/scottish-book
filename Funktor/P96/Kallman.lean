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
import FormalConjectures.ScottishBook.«96»
import FormalConjecturesForMathlib.Topology.Algebra.Group.PermNat

/-!
# Scottish Book Problem 96, Kallman's uniqueness theorem

Proof of `ScottishBook96.scottish_book_96.variants.kallman`: the topology of pointwise
convergence is the only Polish group topology on `Perm ℕ`. The proof is in the library,
`Equiv.Perm.eq_induced_coeFn_of_polishSpace` (`FormalConjecturesForMathlib/Topology/Algebra/Group/
PermNat.lean`):

1. Let `t` be a Hausdorff group topology on `Perm ℕ` which is a Baire space. For a transposition
   `τ = (a c)` the sets `{g | g τ = (p q) g}` are closed and cover the group (`g τ g⁻¹` is the
   transposition `(g a, g c)`), so one of them has nonempty interior, and the centralizer of `τ` is
   an open subgroup (the argument used for the main statement in `Funktor/ScottishBook96.lean`).
   A permutation commuting with `(a c)` and with `(a d)`, for pairwise distinct `a, c, d`, fixes
   `a`, so point stabilizers are open, and the pointwise topology is coarser than `t`. This is a
   Baire-category form of Gaughan's theorem that the pointwise topology is the coarsest Hausdorff
   group topology on `Perm ℕ` [Ga67], which needs no Baire hypothesis.
2. The pointwise topology makes `Perm ℕ` a Polish group: `g ↦ (g, g⁻¹)` is an embedding onto a
   closed subset of `(ℕ → ℕ) × (ℕ → ℕ)`.
3. A continuous bijective homomorphism between Polish groups is a homeomorphism (the open mapping
   theorem for Polish groups, `MulEquiv.continuous_symm_of_polishSpace`): its inverse is Borel
   (Lusin–Souslin), hence continuous by Pettis' automatic continuity theorem.

The route (minimality plus the open mapping theorem) is the standard one; no novelty is claimed.
Kallman's paper [Ka79] was not consulted.

[Ga67] E. D. Gaughan, *Topological group structures of infinite symmetric groups*, Proc. Nat.
Acad. Sci. U.S.A. 58 (1967), 907–910.
[Ka79] R. R. Kallman, *A uniqueness result for the infinite symmetric group*, cited in the
commentary to Problem 96 (Mauldin 2015, p. 182).
-/

namespace Funktor.ScottishBook96.Kallman

/-- The hypotheses of `variants.kallman` are satisfiable: the pointwise topology is a group
topology. -/
theorem isTopologicalGroup_pointwise :
    @IsTopologicalGroup (Equiv.Perm ℕ) (TopologicalSpace.induced
      (fun g : Equiv.Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance) _ :=
  Equiv.Perm.isTopologicalGroup_induced_coeFn

/-- The hypotheses of `variants.kallman` are satisfiable: the pointwise topology is Polish. -/
theorem polishSpace_pointwise :
    @PolishSpace (Equiv.Perm ℕ) (TopologicalSpace.induced
      (fun g : Equiv.Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance) :=
  Equiv.Perm.polishSpace_induced_coeFn

end Funktor.ScottishBook96.Kallman

theorem Funktor.ScottishBook96.scottish_book_96_variants_kallman :
    type_of% ScottishBook96.scottish_book_96.variants.kallman := by
  intro t hgrp hpol
  exact Equiv.Perm.eq_induced_coeFn_of_polishSpace t
