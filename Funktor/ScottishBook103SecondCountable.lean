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
import FormalConjectures.ScottishBook.«103»
import FormalConjecturesForMathlib.MeasureTheory.Group.RegularRepresentation
import FormalConjecturesForMathlib.Analysis.InnerProductSpace.IsometryTransfer
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.MeasureTheory.Measure.SeparableMeasure

/-!
# Scottish Book Problem 103: a universal group for second countable locally compact groups

Proof of `ScottishBook103.scottish_book_103.variants.second_countable` (`blueprint/103sc.md` in the
Funktor notes). The universal group is `S = StrongIso ℝ ℓ²(ℕ, ℝ)`, the linear isometric
automorphisms of `ℓ²(ℕ, ℝ)` with the strong operator topology: a topological group with a countable
base. For a Hausdorff, locally compact, second countable group `G`, the left regular representation
on `L²(G, μ)` (`μ` a Haar measure for the Borel σ-algebra) is a topological embedding
(`MeasureTheory.isEmbedding_regRep`); `L²(G, μ)` is separable, so it embeds isometrically into
`ℓ²(ℕ, ℝ)`, and `T ↦ J T J* + (1 - J J*)` carries its isometry group into `S`, again as a topological
embedding (`IsometryTransfer.isInducing_transfer`).

This `S` is not the group of Uspenskij cited in the docstring of the statement (the homeomorphism
group of the Hilbert cube, universal for all second countable groups); the statement only asks for
some second countable group, and the classical regular representation suffices for locally compact
groups.
-/

open ScottishBook103 MeasureTheory Topology IsometryTransfer

namespace Funktor.ScottishBook103SecondCountable

/-- Every Hausdorff, locally compact, second countable group embeds into `StrongIso ℝ ℓ²(ℕ, ℝ)`. -/
theorem exists_embedding (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G] :
    ∃ f : G →* StrongIso ℝ Ell2, IsEmbedding f := by
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  let μ : Measure G := Measure.haarMeasure (Classical.arbitrary _)
  have : Fact ((2 : ENNReal) ≠ ⊤) := ⟨ENNReal.ofNat_ne_top⟩
  obtain ⟨J⟩ := exists_linearIsometry_ell2 (K := Lp ℝ 2 μ)
  exact ⟨(transfer J).comp (regRep μ),
    ((isInducing_transfer J).comp (isInducing_regRep μ)).isEmbedding⟩

/-- The variant `second_countable` of Problem 103. -/
theorem scottish_book_103_variants_second_countable :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S)
      (_ : SecondCountableTopology S),
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [LocallyCompactSpace G] [SecondCountableTopology G],
        ∃ f : G →* S, Topology.IsEmbedding f :=
  ⟨StrongIso ℝ Ell2, inferInstance, inferInstance, inferInstance, inferInstance,
    fun G _ _ _ _ _ _ ↦ exists_embedding G⟩

example : type_of% scottish_book_103_variants_second_countable =
    type_of% ScottishBook103.scottish_book_103.variants.second_countable := rfl

end Funktor.ScottishBook103SecondCountable
