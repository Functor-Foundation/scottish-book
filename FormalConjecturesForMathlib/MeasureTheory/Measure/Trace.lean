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

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.MeasureTheory.Measure.Restrict
public import Mathlib.MeasureTheory.Measure.Typeclasses.Probability

/-!
# The trace of a measure on an arbitrary subset

For a measure `μ` on `α` and a set `s ⊆ α`, not necessarily measurable, `Measure.trace μ s` is the
measure on the subtype `s` (with the subspace σ-algebra) given by the outer measure of the image:
`μ.trace s A = μ (↑A)`. The traces of measurable sets are Carathéodory measurable for this outer
measure, so `μ.trace s (↑⁻¹' t) = μ (t ∩ s)` for measurable `t`, and `μ.trace s` pushes forward to
`μ.restrict s`. (`Measure.comap Subtype.val μ` agrees with it for null-measurable `s` and is `0`
otherwise.)

The construction is useful when `s` is *thick*: every measurable set disjoint from `s` is null. Then
`μ.restrict s = μ`, so `μ.trace s (↑⁻¹' t) = μ t`. The classical example is a set of functions in a
product `Π i, X i` from which every function on a countable set of coordinates can be obtained by
restriction: since a measurable set of the product σ-algebra depends on countably many coordinates,
such a set meets every nonempty measurable set, hence it is thick for every measure on the product.
This applies to the measurable functions `α → β` when `α` has measurable singletons, which gives a
product measure on the space of measurable functions (Mauldin and Mycielski's solution of Problem 16
of the Scottish Book).

## Main definitions

* `MeasureTheory.Measure.trace μ s`: the trace of `μ` on the subtype `s`.

## Main results

* `MeasureTheory.Measure.trace_apply_preimage`: `μ.trace s (↑⁻¹' t) = μ (t ∩ s)` for measurable `t`;
* `MeasureTheory.Measure.map_trace`: the trace pushes forward to `μ.restrict s`;
* `MeasureTheory.Measure.restrict_eq_self_of_forall_disjoint`: on a thick set, `μ.restrict s = μ`;
* `MeasurableSet.inter_nonempty_of_forall_countable_restrict`: a set of functions realizing every
  function on a countable set of coordinates meets every nonempty measurable set of the product;
* `MeasureTheory.Measure.restrict_setOf_measurable`: the measurable functions `α → β` are thick for
  every measure on `α → β`.

## References

* R. D. Mauldin, J. Mycielski, Solution of Problem 16, in R. D. Mauldin (ed.), *The Scottish Book*,
  Birkhäuser, 1981; 2nd ed. 2015, pp. 83–85.
-/

@[expose] public section

open Set

namespace MeasureTheory

namespace Measure

variable {α : Type*} [MeasurableSpace α]

/-- The trace of a measure `μ` on a set `s`, not necessarily measurable: the measure on the subtype
`s` with the subspace σ-algebra whose value on `A` is the outer measure `μ (↑A)` of the image. -/
noncomputable def trace (μ : Measure α) (s : Set α) : Measure s :=
  (μ.toOuterMeasure.comap Subtype.val).toMeasure (by
    rintro _ ⟨t, ht, rfl⟩
    refine (OuterMeasure.isCaratheodory_iff_le' _).2 fun A ↦ ?_
    simp only [OuterMeasure.comap_apply, image_inter_preimage, image_sdiff_preimage,
      Measure.coe_toOuterMeasure]
    exact (measure_inter_add_sdiff _ ht).le)

variable (μ : Measure α) (s : Set α)

theorem trace_apply {A : Set s} (hA : MeasurableSet A) : μ.trace s A = μ (Subtype.val '' A) := by
  rw [trace, toMeasure_apply _ _ hA, OuterMeasure.comap_apply, Measure.coe_toOuterMeasure]

theorem trace_apply_preimage {t : Set α} (ht : MeasurableSet t) :
    μ.trace s (Subtype.val ⁻¹' t) = μ (t ∩ s) := by
  rw [trace_apply _ _ (measurable_subtype_coe ht), image_preimage_eq_inter_range,
    Subtype.range_coe_subtype, ofPred_mem_eq]

@[simp]
theorem trace_univ : μ.trace s univ = μ s := by
  simpa using trace_apply_preimage μ s MeasurableSet.univ

theorem map_trace : (μ.trace s).map Subtype.val = μ.restrict s := by
  ext t ht
  rw [map_apply measurable_subtype_coe ht, trace_apply_preimage _ _ ht, restrict_apply ht]

instance [IsFiniteMeasure μ] : IsFiniteMeasure (μ.trace s) :=
  ⟨by rw [trace_univ]; exact measure_lt_top μ s⟩

variable {μ s}

/-- If every measurable set disjoint from `s` is null (`s` is *thick*), then restricting to `s`
does not change the measure. -/
theorem restrict_eq_self_of_forall_disjoint
    (h : ∀ t, MeasurableSet t → Disjoint t s → μ t = 0) : μ.restrict s = μ := by
  ext t ht
  rw [restrict_apply ht]
  refine le_antisymm (measure_mono inter_subset_left) ?_
  set M := toMeasurable μ (t ∩ s)
  have hM : MeasurableSet M := measurableSet_toMeasurable μ _
  have h0 : μ (t \ M) = 0 :=
    h _ (ht.diff hM) (disjoint_left.2 fun x hx hxs ↦ hx.2 (subset_toMeasurable μ _ ⟨hx.1, hxs⟩))
  calc μ t = μ (t ∩ M) + μ (t \ M) := (measure_inter_add_sdiff t hM).symm
    _ ≤ μ M := by rw [h0, add_zero]; exact measure_mono inter_subset_right
    _ = μ (t ∩ s) := measure_toMeasurable _

theorem trace_apply_preimage_of_forall_disjoint
    (h : ∀ t, MeasurableSet t → Disjoint t s → μ t = 0) {t : Set α} (ht : MeasurableSet t) :
    μ.trace s (Subtype.val ⁻¹' t) = μ t := by
  rw [trace_apply_preimage _ _ ht, ← restrict_apply ht, restrict_eq_self_of_forall_disjoint h]

theorem isProbabilityMeasure_trace [IsProbabilityMeasure μ]
    (h : ∀ t, MeasurableSet t → Disjoint t s → μ t = 0) : IsProbabilityMeasure (μ.trace s) :=
  ⟨by rw [← preimage_univ, trace_apply_preimage_of_forall_disjoint h MeasurableSet.univ,
    measure_univ]⟩

end Measure

end MeasureTheory

section Pi

variable {ι : Type*} {X : ι → Type*} [∀ i, MeasurableSpace (X i)]

/-- If every function on a countable set of coordinates is the restriction of an element of `S`,
then `S` meets every nonempty measurable set of the product σ-algebra. -/
theorem MeasurableSet.inter_nonempty_of_forall_countable_restrict {S : Set (∀ i, X i)}
    (hS : ∀ D : Set ι, D.Countable → ∀ g : ∀ i : D, X i, ∃ f ∈ S, D.domRestrict f = g)
    {t : Set (∀ i, X i)} (ht : MeasurableSet t) (hne : t.Nonempty) : (t ∩ S).Nonempty := by
  obtain ⟨D, B, hD, rfl⟩ := MeasureTheory.MeasurableSet.eq_preimage_restrict_countable ht
  obtain ⟨x, hx⟩ := hne
  obtain ⟨f, hfS, hf⟩ := hS D hD (D.domRestrict x)
  exact ⟨f, by rw [mem_preimage, hf]; exact hx, hfS⟩

/-- A set realizing every function on a countable set of coordinates is thick for every measure on
the product: restricting to it does not change the measure. -/
theorem MeasureTheory.Measure.restrict_eq_self_of_forall_countable_restrict
    (μ : MeasureTheory.Measure (∀ i, X i)) {S : Set (∀ i, X i)}
    (hS : ∀ D : Set ι, D.Countable → ∀ g : ∀ i : D, X i, ∃ f ∈ S, D.domRestrict f = g) :
    μ.restrict S = μ :=
  restrict_eq_self_of_forall_disjoint fun t ht hdisj ↦ by
    rw [not_nonempty_iff_eq_empty.1 fun hne ↦
      (ht.inter_nonempty_of_forall_countable_restrict hS hne).ne_empty hdisj.inter_eq,
      MeasureTheory.measure_empty]

end Pi

section MeasurableFunctions

variable {α β : Type*} [MeasurableSpace α] [MeasurableSingletonClass α] [MeasurableSpace β]

/-- If `α` has measurable singletons, every function from a countable set `D ⊆ α` to a nonempty
measurable space extends to a measurable function on `α`. -/
theorem exists_measurable_extend_of_countable [Nonempty β] {D : Set α} (hD : D.Countable)
    (g : D → β) : ∃ f : α → β, Measurable f ∧ D.domRestrict f = g := by
  classical
  obtain ⟨b⟩ := ‹Nonempty β›
  refine ⟨fun x ↦ if h : x ∈ D then g ⟨x, h⟩ else b, ?_, ?_⟩
  · refine measurable_of_measurable_on_compl_countable D hD ?_
    have : Dᶜ.domRestrict (fun x ↦ if h : x ∈ D then g ⟨x, h⟩ else b) = fun _ ↦ b := by
      funext x
      exact dif_neg x.2
    rw [this]
    exact measurable_const
  · funext x
    exact dif_pos x.2

/-- The measurable functions `α → β` are thick for every measure on `α → β` (with the product
σ-algebra): restricting to them does not change the measure. -/
theorem MeasureTheory.Measure.restrict_setOf_measurable [Nonempty β]
    (μ : MeasureTheory.Measure (α → β)) : μ.restrict {f | Measurable f} = μ :=
  restrict_eq_self_of_forall_countable_restrict μ fun _ hD g ↦
    exists_measurable_extend_of_countable hD g

end MeasurableFunctions
