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
import FormalConjectures.ScottishBook.«16»
import FormalConjecturesForMathlib.MeasureTheory.Measure.Trace

/-!
# Scottish Book Problem 16: a product measure on the measurable functions `ℝ → [0, 1]`

Proof of `ScottishBook16.scottish_book_16` (the positive answer of Banach's addendum), following
part (c) and the last paragraph of the Solution by Mauldin and Mycielski, details in our words.
Let `ν` be the product of Lebesgue measures on `I^ℝ`. A set measurable for the product σ-algebra
depends on countably many coordinates (Mathlib), and every function on a countable set extends to
a measurable function `ℝ → I`; hence a measurable set missing all measurable functions is empty, so
the measurable functions have full outer measure: `ν (t ∩ MeasFun) = ν t` for measurable `t`. On
`MeasFun` with the subspace σ-algebra take the trace measure `A ↦ ν (Subtype.val '' A)` (outer
measure of the image); the traces of measurable sets are Carathéodory measurable, and the trace of
a cylinder gets the product of the Lebesgue measures. The general facts (trace of a measure on a
non-measurable set, thickness of the measurable functions) are in the library module
`FormalConjecturesForMathlib.MeasureTheory.Measure.Trace`.
-/

open ScottishBook16

namespace Funktor.ScottishBook16

open MeasureTheory Set unitInterval

/-- The product of Lebesgue measures on `I^ℝ`. -/
noncomputable def ν : Measure (ℝ → I) := Measure.infinitePi fun _ : ℝ ↦ (volume : Measure I)

/-- The measure on the measurable functions: the trace of `ν` (outer measure of the image). -/
noncomputable def μ : Measure MeasFun := ν.trace {f | Measurable f}

/-- The measurable functions have full outer measure (library), so the trace of a measurable set
has the product measure. -/
lemma μ_preimage {t : Set (ℝ → I)} (ht : MeasurableSet t) : μ (Subtype.val ⁻¹' t) = ν t :=
  Measure.trace_apply_preimage_of_forall_disjoint
    (fun u hu hdisj ↦ by
      rw [← Measure.restrict_setOf_measurable ν, Measure.restrict_apply hu, hdisj.inter_eq,
        measure_empty]) ht

theorem scottish_book_16 : type_of% ScottishBook16.scottish_book_16 := by
  refine ⟨inferInstance, μ, fun s H hH ↦ ?_⟩
  have hT : MeasurableSet (Set.pi (↑s) H) :=
    MeasurableSet.pi s.countable_toSet fun x hx ↦ hH x hx
  have hcyl : {f : MeasFun | ∀ x ∈ s, f.1 x ∈ H x} = Subtype.val ⁻¹' Set.pi (↑s) H := by
    ext f
    simp
  rw [hcyl]
  refine ⟨measurable_subtype_coe hT, ?_⟩
  rw [μ_preimage hT, ν]
  exact Measure.infinitePi_pi (fun _ : ℝ ↦ (volume : Measure I)) hH

/-- The countable variant: the cylinder over a sequence of distinct points is the preimage of a
countable product set, whose product measure is the infinite product (Mathlib). -/
theorem scottish_book_16_variants_countable :
    type_of% ScottishBook16.scottish_book_16.variants.countable := by
  refine ⟨inferInstance, μ, fun x hx H hH ↦ ?_⟩
  classical
  let H' : ℝ → Set I := fun y ↦ H (Function.invFun x y)
  have hH' : ∀ y ∈ range x, MeasurableSet (H' y) := fun y _ ↦ hH _
  have hT : MeasurableSet (Set.pi (range x) H') := MeasurableSet.pi (countable_range x) hH'
  have hcyl : {f : MeasFun | ∀ n, f.1 (x n) ∈ H n} = Subtype.val ⁻¹' Set.pi (range x) H' := by
    ext f
    simp [H', Function.leftInverse_invFun hx _]
  rw [hcyl]
  refine ⟨measurable_subtype_coe hT, ?_⟩
  rw [μ_preimage hT, ν, Measure.infinitePi_pi_of_countable _ (countable_range x).to_subtype hH',
    ← (Equiv.ofInjective x hx).tprod_eq]
  simp [H', Function.leftInverse_invFun hx _]

/-- The real-valued variant: the cylinder `{f(1) ∈ [0, 1], f(2) ∈ [0, 2]}` would have measure `2`
inside the cylinder `{f(1) ∈ [0, 1]}` of measure `1`. -/
theorem scottish_book_16_variants_real_valued :
    type_of% ScottishBook16.scottish_book_16.variants.real_valued := by
  rintro ⟨m, μ', h⟩
  let H : ℝ → Set ℝ := fun x ↦ if x = 1 then Icc 0 1 else Icc 0 2
  have hH : ∀ x, MeasurableSet (H x) := fun x ↦ by
    dsimp only [H]; split_ifs <;> exact measurableSet_Icc
  have h1 := (h {1} H fun x _ ↦ hH x).2
  have h2 := (h {1, 2} H fun x _ ↦ hH x).2
  have hsub : {f : RealMeasFun | ∀ x ∈ ({1, 2} : Finset ℝ), f.1 x ∈ H x} ⊆
      {f : RealMeasFun | ∀ x ∈ ({1} : Finset ℝ), f.1 x ∈ H x} := fun f hf x hx ↦
    hf x (by simp only [Finset.mem_singleton] at hx; simp [hx])
  have hle : μ' _ ≤ μ' _ := measure_mono hsub
  rw [h1, h2, Finset.prod_pair (by norm_num), Finset.prod_singleton] at hle
  simp only [H, if_pos rfl, if_neg (by norm_num : (2 : ℝ) ≠ 1), Real.volume_Icc] at hle
  norm_num at hle

end Funktor.ScottishBook16
