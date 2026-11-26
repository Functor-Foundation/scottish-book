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
# Scottish Book Problem 96, locally compact variant

Proof of `ScottishBook96.scottish_book_96.variants.locally_compact`: a metrizable, locally compact
topology on `Perm ℕ` with continuous multiplication is discrete. Continuity of the inverse is not
assumed, and the proof uses neither Ellis's theorem [El57] nor van Dantzig's theorem.
Metrizability is used only for the Hausdorff property.

The proof is the library theorem `Equiv.Perm.discreteTopology_of_locallyCompactSpace`
(`FormalConjecturesForMathlib/Topology/Algebra/Group/PermNat.lean`):

1. A locally compact Hausdorff space is a Baire space, so by the library
   (`Equiv.Perm.continuous_coeFn_of_baireSpace`, a Baire-category variant of Gaughan's minimality
   theorem [Ga67], proved there directly) the topology is finer than pointwise convergence: every
   evaluation `m ↦ m i` and `m ↦ m⁻¹ i` is continuous into discrete `ℕ`.
2. For a compact neighbourhood `K` of `1`, the sets `{m i | m ∈ K}` and `{m⁻¹ i | m ∈ K}` are
   finite. So the relation `R z y :↔ y ≠ z ∧ ∃ m ∈ K, m z = y` is irreflexive and every point has
   finitely many `R`-successors and `R`-predecessors.
3. Greedy lemma (`Equiv.Perm.exists_involutive_forall_not_rel_nat`, in
   `FormalConjecturesForMathlib/Combinatorics/GreedyInvolution.lean`): such a relation admits an
   involutive permutation `g` mapping no `R`-related pair to an `R`-related pair. Each point `n`
   in turn (if still unpaired) is paired with a point unrelated to `n` and to everything paired so
   far; being an involution, the limit is a bijection without a back-and-forth argument.
4. If `m ∈ K` and `g⁻¹ m g ∈ K`, then `m = 1`: otherwise `m x ≠ x` for some `x`, the pair
   `(g⁻¹ x, g⁻¹ (m x))` is `R`-related via `g⁻¹ m g`, and its image `(x, m x)` is `R`-related via
   `m`. Hence `K ∩ g K g⁻¹ = {1}` is a neighbourhood of `1`, and by translation every singleton is
   open.

The route is our own; no novelty is claimed. Gaughan's paper [Ga67] was not consulted.

[El57] R. Ellis, *A note on the continuity of the inverse*, Proc. Amer. Math. Soc. 8 (1957),
372–373.
[Ga67] E. D. Gaughan, *Topological group structures of infinite symmetric groups*, Proc. Nat.
Acad. Sci. U.S.A. 58 (1967), 907–910.
-/

open Equiv

/-- The hypotheses of `variants.locally_compact` are satisfiable: the discrete topology. -/
theorem Funktor.ScottishBook96.LocallyCompact.hypotheses_bot :
    @TopologicalSpace.MetrizableSpace (Perm ℕ) ⊥ ∧ @ContinuousMul (Perm ℕ) ⊥ _ ∧
      @LocallyCompactSpace (Perm ℕ) ⊥ := by
  let _ : TopologicalSpace (Perm ℕ) := ⊥
  have : DiscreteTopology (Perm ℕ) := ⟨rfl⟩
  exact ⟨inferInstance, inferInstance, inferInstance⟩

theorem Funktor.ScottishBook96.scottish_book_96_variants_locally_compact :
    type_of% ScottishBook96.scottish_book_96.variants.locally_compact := by
  intro t hmet hmul hlc
  let _ := t
  have := Equiv.Perm.discreteTopology_of_locallyCompactSpace
  exact DiscreteTopology.eq_bot
