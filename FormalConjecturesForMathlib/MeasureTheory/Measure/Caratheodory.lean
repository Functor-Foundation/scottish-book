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

public import Mathlib.Analysis.InnerProductSpace.Projection.Basic
public import Mathlib.MeasureTheory.Measure.Hausdorff
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-!
# Carathéodory's `m`-dimensional measure

Carathéodory (1914) measured `m`-dimensional sets in a Euclidean space by coverings with convex
sets of small diameter, each convex set `C` weighted by the largest `m`-dimensional Lebesgue
measure of an orthogonal projection of `C` onto an `m`-dimensional subspace. Hausdorff (1918)
replaced this weight by a multiple of `diam C ^ m`. The two measures are different, but their ratio
is bounded (H. Federer, *Measure and area*, Bull. Amer. Math. Soc. 58 (1952), 306–378); in
particular they have the same null sets (this comparison is not formalised here).

## Main declarations

* `MeasureTheory.OuterMeasure.caratheodoryWeight E m C`: the weight of a set `C ⊆ E`: the supremum
  over `m`-dimensional subspaces `P` of the volume of the orthogonal projection of `C` onto `P` when
  `C` is convex, and `∞` otherwise.
* `MeasureTheory.OuterMeasure.caratheodoryMeasure E m`: Carathéodory's construction
  (`OuterMeasure.mkMetric'`) applied to this weight.
* `MeasureTheory.OuterMeasure.volume_orthogonalProjection_image_le_caratheodoryMeasure`: the
  measure of a set dominates the volume of each of its orthogonal projections onto
  `m`-dimensional subspaces.
* `MeasureTheory.OuterMeasure.caratheodoryMeasure_submodule_pos`: an `m`-dimensional subspace has
  positive `m`-dimensional measure, so the measure is not trivial.
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory.OuterMeasure

variable (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Carathéodory's weight of a set `C`: for convex `C`, the supremum over `m`-dimensional
subspaces `P` of the volume of the orthogonal projection of `C` onto `P`; `∞` for nonconvex `C`,
so that only convex sets matter in coverings. -/
noncomputable def caratheodoryWeight (m : ℕ) (C : Set E) : ℝ≥0∞ :=
  open scoped Classical in
  if Convex ℝ C then
    ⨆ P : {P : Submodule ℝ E // Module.finrank ℝ P = m},
      volume (P.1.orthogonalProjectionOnto '' C)
  else ⊤

/-- Carathéodory's `m`-dimensional (outer) measure on a finite-dimensional real inner product
space: coverings by convex sets of diameter at most `r`, each weighted by the largest volume of
its orthogonal projections onto `m`-dimensional subspaces, and `r → 0`. -/
noncomputable def caratheodoryMeasure (m : ℕ) : OuterMeasure E :=
  mkMetric' (caratheodoryWeight E m)

variable {E}

/-- The `m`-dimensional Carathéodory measure of a set dominates the volume of its orthogonal
projection onto any `m`-dimensional subspace. -/
theorem volume_orthogonalProjection_image_le_caratheodoryMeasure {m : ℕ} (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = m) (s : Set E) :
    volume (P.orthogonalProjectionOnto '' s) ≤ caratheodoryMeasure E m s := by
  let ν : OuterMeasure E := comap P.orthogonalProjectionOnto (volume : Measure P).toOuterMeasure
  have hν : ν ≤ mkMetric'.pre (caratheodoryWeight E m) 1 := by
    refine mkMetric'.le_pre.2 fun C _ => ?_
    simp only [ν, comap_apply, Measure.coe_toOuterMeasure, caratheodoryWeight]
    split_ifs
    · exact le_iSup (fun Q : {P : Submodule ℝ E // Module.finrank ℝ P = m} =>
        volume (Q.1.orthogonalProjectionOnto '' C)) ⟨P, hP⟩
    · exact le_top
  have h1 : mkMetric'.pre (caratheodoryWeight E m) 1 ≤ caratheodoryMeasure E m :=
    le_iSup₂ (f := fun r (_ : 0 < r) => mkMetric'.pre (caratheodoryWeight E m) r) 1 one_pos
  exact (hν.trans h1) s

/-- An `m`-dimensional subspace has positive `m`-dimensional Carathéodory measure. -/
theorem caratheodoryMeasure_submodule_pos {m : ℕ} (P : Submodule ℝ E)
    (hP : Module.finrank ℝ P = m) : 0 < caratheodoryMeasure E m (P : Set E) := by
  refine lt_of_lt_of_le ?_ (volume_orthogonalProjection_image_le_caratheodoryMeasure P hP _)
  have : (P.orthogonalProjectionOnto '' (P : Set E)) = Set.univ := by
    refine Set.eq_univ_of_forall fun x => ⟨x, x.2, ?_⟩
    simp
  rw [this, pos_iff_ne_zero]
  exact (Measure.measure_univ_ne_zero).2 (NeZero.ne _)

end MeasureTheory.OuterMeasure
