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
import FormalConjectures.ScottishBook.«45»
import Mathlib
import FormalConjecturesForMathlib.Topology.Algebra.Group.AutomaticContinuity

/-!
# Scottish Book Problem 45 (Banach): the answer is "yes" for every `n`

Let `G` be a separable complete metric group and `U₁, …, Uₙ : G → G` homomorphisms (not assumed
continuous or measurable). If `x ↦ U₁(x) ⋯ Uₙ(x)` is Borel, it is continuous.

Proof: `T = (U₁, …, Uₙ) : G → Gⁿ` is a homomorphism; let `H` be the closure of its range and
`μ : H → G` the multiplication map. Then `μ (T g * T x * T g') = U (g * x * g')` is Borel in `x`,
and `AutomaticContinuity.continuous_comp` applies.
-/

namespace Funktor.Open.P45

open AutomaticContinuity

open ScottishBook45 Filter Topology Set MeasureTheory

variable {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G] [MeasurableSpace G] [BorelSpace G]

omit [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G] [TopologicalSpace.SeparableSpace G]
  [MeasurableSpace G] [BorelSpace G] in
theorem continuous_prod_ofFn [TopologicalSpace G] [ContinuousMul G] (n : ℕ) :
    Continuous fun f : Fin n → G => (List.ofFn f).prod := by
  simp only [List.ofFn_eq_map]
  exact continuous_list_prod _ fun i _ => continuous_apply i

omit [MeasurableSpace G] [BorelSpace G] in
/-- Problem 45 for an arbitrary σ-algebra `m` on `G` consisting of sets with the Baire property:
if the pointwise product of homomorphisms is measurable from `m` to the Borel σ-algebra, it is
continuous. -/
theorem prod_continuous_aux (m : MeasurableSpace G)
    (hBP : ∀ s : Set G, MeasurableSet[m] s → BaireMeasurableSet s)
    (hm : ∀ (s : Set G) (g g' : G), MeasurableSet[m] s →
      MeasurableSet[m] ((fun x => g * x * g') ⁻¹' s))
    (n : ℕ) (U : Fin n → G →* G) (hU : @Measurable G G m (borel G) (prodMap U)) :
    Continuous (prodMap U) := by
  have : SecondCountableTopology G := UniformSpace.secondCountable_of_separable G
  let T : G →* (Fin n → G) := MonoidHom.pi U
  let H : Subgroup (Fin n → G) := T.range.topologicalClosure
  have hHc : IsClosed (H : Set (Fin n → G)) := T.range.isClosed_topologicalClosure
  have : PolishSpace H := hHc.polishSpace
  let T' : G →* H := T.codRestrict H fun x => T.range.le_topologicalClosure ⟨x, rfl⟩
  let μ : H → G := fun h => (List.ofFn (h : Fin n → G)).prod
  have hμ : Continuous μ := (continuous_prod_ofFn n).comp continuous_subtype_val
  have hT' : DenseRange T' := by
    rw [DenseRange, Subtype.dense_iff]
    intro f hf
    have hf' : f ∈ closure (Set.range T) := by
      simpa [H, Subgroup.topologicalClosure_coe] using hf
    refine closure_mono ?_ hf'
    rintro _ ⟨x, rfl⟩
    exact ⟨T' x, ⟨x, rfl⟩, rfl⟩
  have hμT : ∀ x, μ (T' x) = prodMap U x := fun x => rfl
  let _ : MeasurableSpace G := borel G
  have : BorelSpace G := ⟨rfl⟩
  have hB : ∀ g g', @Measurable G G m (borel G) fun x => μ (T' g * T' x * T' g') := by
    intro g g'
    have e : ∀ x, μ (T' g * T' x * T' g') = prodMap U (g * x * g') := fun x => by
      rw [← map_mul, ← map_mul, hμT]
    simp only [e]
    intro s hs
    exact hm _ g g' (hU hs)
  have := continuous_comp (mG := m) T' hT' hμ hBP hB
  simpa only [hμT] using this

/-- Problem 45: a Borel pointwise product of homomorphisms of a Polish group is continuous. -/
theorem prod_continuous (n : ℕ) (U : Fin n → G →* G) (hU : Measurable (prodMap U)) :
    Continuous (prodMap U) := by
  refine prod_continuous_aux ‹MeasurableSpace G› (fun s hs => hs.baireMeasurableSet) ?_ n U ?_
  · intro s g g' hs
    have hc : Continuous fun x : G => g * x * g' := by fun_prop
    exact hc.measurable hs
  · rw [← BorelSpace.measurable_eq (α := G)]
    exact hU

omit [MeasurableSpace G] [BorelSpace G] in
/-- Problem 45 with the Baire property: if preimages of open sets under the pointwise product of
homomorphisms have the Baire property, the product is continuous. -/
theorem prod_continuous_baire (n : ℕ) (U : Fin n → G →* G)
    (hU : ∀ V : Set G, IsOpen V → BaireMeasurableSet (prodMap U ⁻¹' V)) :
    Continuous (prodMap U) := by
  refine prod_continuous_aux (eventuallyMeasurableSpace (borel G) (residual G))
    (fun s hs => hs) ?_ n U ?_
  · intro s g g' hs
    have hs' : BaireMeasurableSet s := hs
    have hc : Continuous fun x : G => g * x * g' := by fun_prop
    have ho : IsOpenMap fun x : G => g * x * g' :=
      ((Homeomorph.mulLeft g).trans (Homeomorph.mulRight g')).isOpenMap
    exact hs'.preimage hc ho
  · exact @measurable_generateFrom G G (eventuallyMeasurableSpace (borel G) (residual G))
      {s | IsOpen s} _ (fun s hs => hU s hs)

/-- Problem 45, with the type of the statement file. -/
theorem main : type_of% @scottish_book_45 := @prod_continuous

/-- The case `n = 1`: a Borel homomorphism of a Polish group into itself is continuous. -/
theorem hom_continuous (U : G →* G) (hU : Measurable U) : Continuous U := by
  have h : prodMap (fun _ : Fin 1 => U) = U := by
    funext x
    simp [prodMap]
  have := prod_continuous 1 (fun _ => U) (by rw [h]; exact hU)
  rwa [h] at this

/-- The case `n = 1`, with the type of the statement file. -/
theorem n_eq_one : type_of% @scottish_book_45.variants.n_eq_one := @hom_continuous

/-- The Baire-property variant, with the type of the statement file. -/
theorem baire_property : type_of% @scottish_book_45.variants.baire_property :=
  fun n U hU => prod_continuous_baire n U hU

end Funktor.Open.P45
