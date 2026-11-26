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
import Funktor.ScottishBook10

/-!
# Scottish Book entry 10 for arbitrary `H`

Proofs of `ScottishBook10.scottish_book_10.variants.iff_ulam_nonmeasurable` and
`ScottishBook10.scottish_book_10.variants.card_le_continuum`, from the library file
`FormalConjecturesForMathlib/Topology/Algebra/Module/SeqContinuousPi`:

* if every countably complete ultrafilter on `H` is principal, every sequentially continuous linear
  functional is a finite combination of evaluations (Mazur's theorem,
  `LinearMap.exists_finset_eq_sum_of_seqContinuous`);
* conversely the limit along a nonprincipal countably complete ultrafilter is sequentially
  continuous and not such a combination (`exists_singleton_mem_of_forall_seqContinuous`);
* for `#H ≤ 𝔠` every countably complete ultrafilter is principal
  (`Ultrafilter.exists_singleton_mem_of_mk_le_continuum`).
-/

open ScottishBook10

namespace Funktor.ScottishBook10General

variable {H : Type}

/-- If entry 10 holds for `H`, every countably complete ultrafilter on `H` is principal. -/
theorem ulam_of_property
    (hP : ∀ f : (H → ℝ) →ₗ[ℝ] ℝ, PointwiseSeqContinuous f →
      ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t) :
    UlamNonmeasurable H := fun U hU ↦
  have := hU
  exists_singleton_mem_of_forall_seqContinuous
    (fun f hf ↦ hP f ((Funktor.ScottishBook10.pointwiseSeqContinuous_iff f).2 hf)) U

/-- Sets of cardinality at most `𝔠` carry no nonprincipal countably complete ultrafilter. -/
theorem ulam_of_card_le (hH : Cardinal.mk H ≤ Cardinal.continuum) : UlamNonmeasurable H :=
  fun U hU ↦
  have := hU
  U.exists_singleton_mem_of_mk_le_continuum hH

/-- Entry 10 for Ulam-nonmeasurable `H`. -/
theorem property_of_ulam (hH : UlamNonmeasurable H) (f : (H → ℝ) →ₗ[ℝ] ℝ)
    (hf : PointwiseSeqContinuous f) :
    ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t :=
  LinearMap.exists_finset_eq_sum_of_seqContinuous hH f
    ((Funktor.ScottishBook10.pointwiseSeqContinuous_iff f).1 hf)

/-- Scottish Book entry 10, variant: the theorem holds for `H` iff `H` is Ulam-nonmeasurable. -/
theorem scottish_book_10.variants.iff_ulam_nonmeasurable (H : Type) :
    (∀ f : (H → ℝ) →ₗ[ℝ] ℝ, PointwiseSeqContinuous f →
      ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t) ↔ UlamNonmeasurable H :=
  ⟨ulam_of_property, fun h f hf ↦ property_of_ulam h f hf⟩

/-- Scottish Book entry 10, variant: the theorem for `#H ≤ 𝔠`. -/
theorem scottish_book_10.variants.card_le_continuum (H : Type)
    (hH : Cardinal.mk H ≤ Cardinal.continuum) (f : (H → ℝ) →ₗ[ℝ] ℝ)
    (hf : PointwiseSeqContinuous f) :
    ∃ (s : Finset H) (a : H → ℝ), ∀ x, f x = ∑ t ∈ s, a t * x t :=
  property_of_ulam (ulam_of_card_le hH) f hf

example : type_of% @scottish_book_10.variants.iff_ulam_nonmeasurable =
    type_of% @ScottishBook10.scottish_book_10.variants.iff_ulam_nonmeasurable := rfl

example : type_of% @scottish_book_10.variants.card_le_continuum =
    type_of% @ScottishBook10.scottish_book_10.variants.card_le_continuum := rfl

end Funktor.ScottishBook10General
