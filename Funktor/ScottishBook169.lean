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
import FormalConjectures.ScottishBook.«169»
import FormalConjecturesForMathlib.MeasureTheory.OuterMeasure.InvariantExtension
import FormalConjecturesForMathlib.Analysis.InnerProductSpace.PlaneIsometryMean

/-!
# Scottish Book Problem 169: proof

There is a finitely additive `μ : Set ℝ² → [0, ∞]`, invariant under all isometries of the plane,
which agrees with the linear (one-dimensional Hausdorff) measure on its Carathéodory-measurable
sets. Our own proof, along Banach's method (1923) in von Neumann's form (1929):

* the isometry group of the plane is amenable as a discrete group: translations and rotations are
  commutative, so the group is solvable
  (`IsometryEquiv.nonempty_leftInvariantMean_of_finrank_eq_two`);
* for any group with an invariant mean acting by permutations preserving an outer measure, the
  Hahn–Banach theorem and averaging give an invariant finitely additive extension, with the value
  `∞` on sets not contained in a measurable set of finite measure
  (`MeasureTheory.OuterMeasure.exists_invariant_additive_extension`). No σ-finiteness is needed,
  which matters here: `μH[1]` on the plane is not σ-finite.
-/

namespace Funktor.ScottishBook169

open MeasureTheory

theorem scottish_book_169 :
    ∃ μ : Set (EuclideanSpace ℝ (Fin 2)) → ENNReal,
      μ ∅ = 0 ∧
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
      (∀ (e : EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) A, μ (e '' A) = μ A) ∧
      ∀ A,
        MeasurableSet[(μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).toOuterMeasure.caratheodory] A →
          μ A = μH[1] A := by
  have : Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2) := ⟨finrank_euclideanSpace_fin⟩
  let ρ : (EuclideanSpace ℝ (Fin 2) ≃ᵢ EuclideanSpace ℝ (Fin 2)) →*
      Equiv.Perm (EuclideanSpace ℝ (Fin 2)) :=
    { toFun := fun e ↦ e.toEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  obtain ⟨ν, h0, hadd, hinv, hext⟩ := OuterMeasure.exists_invariant_additive_extension
    IsometryEquiv.nonempty_leftInvariantMean_of_finrank_eq_two ρ
    (μH[1] : Measure (EuclideanSpace ℝ (Fin 2))).toOuterMeasure
    (fun e s ↦ e.hausdorffMeasure_image 1 s)
  exact ⟨ν, h0, hadd, hinv, hext⟩

/-- The same for every Hausdorff dimension `d` on every two-dimensional real inner product
space; for `d = 2` this is Banach's invariant extension of area. -/
theorem scottish_book_169.variants.hausdorff {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V] [Fact (Module.finrank ℝ V = 2)]
    (d : ℝ) :
    ∃ μ : Set V → ENNReal,
      μ ∅ = 0 ∧
      (∀ A B, Disjoint A B → μ (A ∪ B) = μ A + μ B) ∧
      (∀ (e : V ≃ᵢ V) A, μ (e '' A) = μ A) ∧
      ∀ A, MeasurableSet[(μH[d] : Measure V).toOuterMeasure.caratheodory] A → μ A = μH[d] A := by
  let ρ : (V ≃ᵢ V) →* Equiv.Perm V :=
    { toFun := fun e ↦ e.toEquiv, map_one' := rfl, map_mul' := fun _ _ ↦ rfl }
  obtain ⟨ν, h0, hadd, hinv, hext⟩ := OuterMeasure.exists_invariant_additive_extension
    IsometryEquiv.nonempty_leftInvariantMean_of_finrank_eq_two ρ
    (μH[d] : Measure V).toOuterMeasure (fun e s ↦ e.hausdorffMeasure_image d s)
  exact ⟨ν, h0, hadd, hinv, hext⟩

end Funktor.ScottishBook169
