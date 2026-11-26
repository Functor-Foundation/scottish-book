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

public import FormalConjecturesForMathlib.Topology.BorsukUlam
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
public import Mathlib.MeasureTheory.Integral.DominatedConvergence
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.Topology.Algebra.Module.FiniteDimension

/-!
# The ham sandwich theorem

For a real inner product space `V`, a measure `μ`, a set `A`, a direction `v` and a level `c`, let
`halfSpaceMeasure μ A v c = μ (A ∩ {⟪v, x⟫ < c})` and
`bisectionDefect μ A v c = μ (A ∩ {⟪v, x⟫ < c}) - μ (A ∩ {⟪-v, x⟫ < -c})`, both as real numbers
(`μ.real`); the second set equals `A ∩ {c < ⟪v, x⟫}` (`setOf_neg_inner_lt_neg`).
For an additive Haar measure on a finite-dimensional space, hyperplanes are null, so for a
measurable `A` of finite measure both are continuous in `(v, c)` wherever `v ≠ 0` or `c ≠ 0`
(dominated convergence). The defect is odd,
`bisectionDefect μ A (-v) (-c) = -bisectionDefect μ A v c`, and, for `μ A ≠ ⊤`, monotone in `c`.

The **ham sandwich theorem** (`MeasureTheory.exists_bisecting_hyperplane`): `n` sets of
finite measure in an `n`-dimensional space (`n ≥ 1`) are simultaneously bisected by one affine
hyperplane.
Proof: a point `x` of the cube `[-1, 1]ⁿ` parametrizes the half-space `{⟪e x, y⟫ < 1 - ‖x‖∞}`,
where `e : (Fin n → ℝ) ≃L V` is any linear isomorphism; on the boundary of the cube the level is
`0`, so `x` and `-x` give complementary half-spaces. The vector of defects is continuous on the
cube and odd on its boundary, so it vanishes somewhere by the Borsuk–Ulam theorem for the cube
(`BorsukUlam.exists_zero_of_odd_on_boundary`). At a zero `x ≠ 0` the hyperplane bisects every
set; at `x = 0` every set is null.

## Main statements

* `MeasureTheory.Measure.addHaar_setOf_inner_eq`: affine hyperplanes are null.
* `MeasureTheory.continuousAt_halfSpaceMeasure`, `MeasureTheory.continuousAt_bisectionDefect`;
  the dominated convergence argument uses `Set.norm_indicator_one_inter_le` (domination),
  `MeasureTheory.continuousAt_indicator_inter_setOf_inner_lt` (pointwise continuity off the
  hyperplane) and `MeasureTheory.Measure.ae_inner_ne` (the hyperplane is null).
* `MeasureTheory.bisectionDefect_neg`, `MeasureTheory.bisectionDefect_mono`.
* `MeasureTheory.halfSpaceMeasure_ball_lt`: strict monotonicity in the level on a ball, from
  `MeasureTheory.measureReal_lt_measureReal_of_isOpen_subset_diff` (a nonempty open set in `T \ S`
  separates the measures of `S ⊆ T`) and `Metric.nonempty_ball_inter_setOf_inner_mem_Ioo` (a ball
  meets every slab between levels in `[-R, R]`).
* `MeasureTheory.bisectionDefect_eq_zero_iff`: a zero of the defect is a bisection.
* `MeasureTheory.exists_bisecting_hyperplane`: the ham sandwich theorem (no measurability
  assumption; `MeasureTheory.exists_bisecting_hyperplane_of_measurableSet` is the measurable case).
  The zero of the defects comes from `MeasureTheory.exists_forall_bisectionDefect_eq_zero` (oddness
  on the boundary: `MeasureTheory.bisectionDefect_neg_one_sub_norm`), and the degenerate zero
  `x = 0` from `MeasureTheory.exists_bisecting_hyperplane_of_forall_measure_eq_zero`.

## References

* The Scottish Book, Problem 123 (Steinhaus): the question for three sets in `ℝ³` and for `n` sets
  in `ℝⁿ`.
* A. H. Stone, J. W. Tukey, *Generalized "sandwich" theorems*, Duke Math. J. 9 (1942), 356–359.
* J. Matoušek, *Using the Borsuk–Ulam theorem*, Universitext, Springer, 2003.
-/

@[expose] public section

open Set Metric Filter Topology

open scoped RealInnerProductSpace

namespace MeasureTheory

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V]
  (μ : Measure V)

omit [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] in
/-- A point of the cube `[-1, 1]ⁿ` with a coordinate `±1` has sup norm `1`. -/
theorem _root_.pi_norm_eq_one_of_mem_Icc {ι : Type*} [Fintype ι] {x : ι → ℝ}
    (hx : x ∈ Set.Icc (-1) 1) {i : ι} (hi : |x i| = 1) : ‖x‖ = 1 := by
  refine le_antisymm ((pi_norm_le_iff_of_nonneg zero_le_one).2 fun j ↦ ?_) ?_
  · rw [Real.norm_eq_abs, abs_le]
    exact ⟨hx.1 j, hx.2 j⟩
  · simpa [Real.norm_eq_abs, hi] using norm_le_pi_norm x i

/-- The measure of the part of `A` in the open half-space `{x | ⟪v, x⟫ < c}`. -/
noncomputable def halfSpaceMeasure (A : Set V) (v : V) (c : ℝ) : ℝ :=
  μ.real (A ∩ {x | ⟪v, x⟫ < c})

/-- The measure of the part of `A` below the hyperplane `{⟪v, x⟫ = c}` minus the measure of the
part above it. -/
noncomputable def bisectionDefect (A : Set V) (v : V) (c : ℝ) : ℝ :=
  halfSpaceMeasure μ A v c - halfSpaceMeasure μ A (-v) (-c)

omit [MeasurableSpace V] in
theorem setOf_neg_inner_lt_neg (v : V) (c : ℝ) : {x : V | ⟪-v, x⟫ < -c} = {x | c < ⟪v, x⟫} := by
  ext x
  simp [inner_neg_left]

theorem halfSpaceMeasure_mono {A : Set V} (hfin : μ A ≠ ⊤) (v : V) {c c' : ℝ} (h : c ≤ c') :
    halfSpaceMeasure μ A v c ≤ halfSpaceMeasure μ A v c' :=
  measureReal_mono (inter_subset_inter_right _ fun _ hx ↦ lt_of_lt_of_le hx h)
    (measure_ne_top_of_subset inter_subset_left hfin)

theorem bisectionDefect_mono {A : Set V} (hfin : μ A ≠ ⊤) (v : V) {c c' : ℝ} (h : c ≤ c') :
    bisectionDefect μ A v c ≤ bisectionDefect μ A v c' := by
  unfold bisectionDefect
  linarith [halfSpaceMeasure_mono μ hfin v h, halfSpaceMeasure_mono μ hfin (-v) (neg_le_neg h)]

theorem bisectionDefect_neg (A : Set V) (v : V) (c : ℝ) :
    bisectionDefect μ A (-v) (-c) = -bisectionDefect μ A v c := by
  unfold bisectionDefect
  simp only [neg_neg]
  ring

theorem halfSpaceMeasure_nonneg (A : Set V) (v : V) (c : ℝ) : 0 ≤ halfSpaceMeasure μ A v c :=
  measureReal_nonneg

theorem halfSpaceMeasure_le {A : Set V} (hfin : μ A ≠ ⊤) (v : V) (c : ℝ) :
    halfSpaceMeasure μ A v c ≤ μ.real A :=
  measureReal_mono inter_subset_left hfin

theorem abs_bisectionDefect_le {A : Set V} (hfin : μ A ≠ ⊤) (v : V) (c : ℝ) :
    |bisectionDefect μ A v c| ≤ μ.real A := by
  unfold bisectionDefect
  rw [abs_le]
  constructor <;> linarith [halfSpaceMeasure_nonneg μ A v c, halfSpaceMeasure_le μ hfin v c,
    halfSpaceMeasure_nonneg μ A (-v) (-c), halfSpaceMeasure_le μ hfin (-v) (-c)]

/-- A zero of the defect is a bisection by the hyperplane `{⟪v, x⟫ = c}`. -/
theorem bisectionDefect_eq_zero_iff {A : Set V} (hfin : μ A ≠ ⊤) (v : V) (c : ℝ) :
    bisectionDefect μ A v c = 0 ↔
      μ (A ∩ {x | ⟪v, x⟫ < c}) = μ (A ∩ {x | c < ⟪v, x⟫}) := by
  unfold bisectionDefect halfSpaceMeasure
  rw [setOf_neg_inner_lt_neg, sub_eq_zero]
  exact ENNReal.toReal_eq_toReal_iff' (measure_ne_top_of_subset inter_subset_left hfin)
    (measure_ne_top_of_subset inter_subset_left hfin)

/-- The part of the ball of radius `R` below level `-R` in a unit direction is empty, and the part
above it is the whole ball. -/
theorem bisectionDefect_ball_neg {R : ℝ} {v : V} (hv : ‖v‖ = 1) :
    bisectionDefect μ (ball 0 R) v (-R) = -μ.real (ball (0 : V) R) := by
  have h1 : ball (0 : V) R ∩ {x | ⟪v, x⟫ < -R} = ∅ := by
    ext x
    simp only [mem_inter_iff, mem_ball_zero_iff, mem_ofPred_eq, mem_empty_iff_false, iff_false,
      not_and, not_lt]
    intro hx
    have := abs_real_inner_le_norm v x
    rw [hv, one_mul] at this
    linarith [neg_abs_le ⟪v, x⟫]
  have h2 : ball (0 : V) R ∩ {x | ⟪-v, x⟫ < -(-R)} = ball 0 R := by
    refine inter_eq_left.2 fun x hx ↦ ?_
    simp only [mem_ofPred_eq, neg_neg]
    have := abs_real_inner_le_norm (-v) x
    rw [norm_neg, hv, one_mul] at this
    rw [mem_ball_zero_iff] at hx
    linarith [le_abs_self ⟪-v, x⟫]
  unfold bisectionDefect halfSpaceMeasure
  rw [h1, h2, measureReal_empty]
  ring

/-- The degenerate hyperplane `{⟪0, x⟫ = 1}` leaves all of `A` below it. -/
theorem bisectionDefect_zero_one (A : Set V) : bisectionDefect μ A 0 1 = μ.real A := by
  norm_num [bisectionDefect, halfSpaceMeasure]

/-- On the boundary sphere `‖x‖ = 1`, the defect along `x ↦ (e x, 1 - ‖x‖)` is odd: the level is
`0`, so `x` and `-x` give complementary half-spaces. -/
theorem bisectionDefect_neg_one_sub_norm {E : Type*} [SeminormedAddCommGroup E] [Module ℝ E]
    (A : Set V) (e : E →ₗ[ℝ] V) {x : E} (hx : ‖x‖ = 1) :
    bisectionDefect μ A (e (-x)) (1 - ‖-x‖) = -bisectionDefect μ A (e x) (1 - ‖x‖) := by
  rw [map_neg, norm_neg, hx, sub_self, ← bisectionDefect_neg, neg_zero]

/-- In a nontrivial space, a family of null sets is bisected by any hyperplane through the
origin. -/
theorem exists_bisecting_hyperplane_of_forall_measure_eq_zero [Nontrivial V] {ι : Type*}
    (A : ι → Set V) (hA : ∀ i, μ (A i) = 0) :
    ∃ (v : V) (c : ℝ), v ≠ 0 ∧
      ∀ i, μ (A i ∩ {x | ⟪v, x⟫ < c}) = μ (A i ∩ {x | c < ⟪v, x⟫}) := by
  obtain ⟨y, hy⟩ := exists_ne (0 : V)
  exact ⟨y, 0, hy, fun i ↦ by
    rw [measure_mono_null inter_subset_left (hA i), measure_mono_null inter_subset_left (hA i)]⟩

variable [BorelSpace V]

theorem measurableSet_setOf_inner_lt (v : V) (c : ℝ) : MeasurableSet {x : V | ⟪v, x⟫ < c} :=
  (isOpen_lt (continuous_const.inner continuous_id) continuous_const).measurableSet

theorem halfSpaceMeasure_eq_integral {A : Set V} (hA : MeasurableSet A) (v : V) (c : ℝ) :
    halfSpaceMeasure μ A v c = ∫ x, (A ∩ {x | ⟪v, x⟫ < c}).indicator (1 : V → ℝ) x ∂μ :=
  (integral_indicator_one (hA.inter (measurableSet_setOf_inner_lt v c))).symm

section AddHaar

variable [FiniteDimensional ℝ V] [μ.IsAddHaarMeasure]

/-- Affine hyperplanes `{⟪v, x⟫ = c}` with `v ≠ 0` are null for an additive Haar measure. -/
theorem Measure.addHaar_setOf_inner_eq {v : V} (hv : v ≠ 0) (c : ℝ) :
    μ {x | ⟪v, x⟫ = c} = 0 := by
  set p : V := (c / ‖v‖ ^ 2) • v with hp_def
  let s : AffineSubspace ℝ V := AffineSubspace.mk' p (LinearMap.ker (innerₛₗ ℝ v))
  have hv2 : ‖v‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.2 hv)
  have hp : ⟪v, p⟫ = c := by
    rw [hp_def, inner_smul_right, real_inner_self_eq_norm_sq, div_mul_cancel₀ _ hv2]
  have hsub : {x | ⟪v, x⟫ = c} ⊆ (s : Set V) := by
    intro x hx
    rw [SetLike.mem_coe, AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub,
      innerₛₗ_apply_apply, inner_sub_right, hp]
    exact sub_eq_zero.2 hx
  have hs : s ≠ ⊤ := by
    intro h
    have hmem : p + v ∈ s := by
      rw [h]
      exact AffineSubspace.mem_top ℝ V _
    rw [AffineSubspace.mem_mk', LinearMap.mem_ker, vsub_eq_sub, add_sub_cancel_left,
      innerₛₗ_apply_apply, real_inner_self_eq_norm_sq] at hmem
    exact hv2 hmem
  exact measure_mono_null hsub (Measure.addHaar_affineSubspace μ s hs)

/-- The sets `{⟪v, x⟫ = c}` with `v ≠ 0` or `c ≠ 0` are null (for `v = 0`, `c ≠ 0` they are
empty). -/
theorem Measure.addHaar_setOf_inner_eq' {v : V} {c : ℝ} (hvc : v ≠ 0 ∨ c ≠ 0) :
    μ {x | ⟪v, x⟫ = c} = 0 := by
  by_cases hv : v = 0
  · subst hv
    have hc : c ≠ 0 := hvc.resolve_left (not_not.2 rfl)
    have : {x : V | ⟪(0 : V), x⟫ = c} = ∅ := by
      ext x
      simp only [inner_zero_left, mem_ofPred_eq, mem_empty_iff_false, iff_false]
      exact fun h ↦ hc h.symm
    rw [this, measure_empty]
  · exact Measure.addHaar_setOf_inner_eq μ hv c

/-- Almost every point lies off the hyperplane `{⟪v, x⟫ = c}` when `v ≠ 0` or `c ≠ 0`. -/
theorem Measure.ae_inner_ne {v : V} {c : ℝ} (hvc : v ≠ 0 ∨ c ≠ 0) : ∀ᵐ x ∂μ, ⟪v, x⟫ ≠ c := by
  rw [ae_iff]
  simpa using Measure.addHaar_setOf_inner_eq' μ hvc

/-- The indicator of `s ∩ t` is dominated by the indicator of `s`. -/
theorem _root_.Set.norm_indicator_one_inter_le {X : Type*} (s t : Set X) (x : X) :
    ‖(s ∩ t).indicator (1 : X → ℝ) x‖ ≤ s.indicator 1 x := by
  by_cases h1 : x ∈ s ∩ t
  · rw [Set.indicator_of_mem h1, Set.indicator_of_mem h1.1]
    simp
  · rw [Set.indicator_of_notMem h1, norm_zero]
    exact Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- For a point `x` off the hyperplane `{⟪v, ·⟫ = c}`, the value at `x` of the indicator of
`A ∩ {⟪p.1, ·⟫ < p.2}` is locally constant, hence continuous, in `p` near `(v, c)`. -/
theorem continuousAt_indicator_inter_setOf_inner_lt (A : Set V) {v x : V} {c : ℝ}
    (hx : ⟪v, x⟫ ≠ c) :
    ContinuousAt (fun p : V × ℝ ↦ (A ∩ {y | ⟪p.1, y⟫ < p.2}).indicator (1 : V → ℝ) x) (v, c) := by
  rcases lt_or_gt_of_ne hx with hlt | hgt
  · have hU : IsOpen {p : V × ℝ | ⟪p.1, x⟫ < p.2} :=
      isOpen_lt (continuous_fst.inner continuous_const) continuous_snd
    refine (continuousAt_const (y := A.indicator (1 : V → ℝ) x)).congr ?_
    filter_upwards [hU.mem_nhds hlt] with p hp
    by_cases hxA : x ∈ A
    · rw [Set.indicator_of_mem hxA,
        Set.indicator_of_mem (show x ∈ A ∩ {x | ⟪p.1, x⟫ < p.2} from ⟨hxA, hp⟩)]
    · rw [Set.indicator_of_notMem hxA, Set.indicator_of_notMem (fun h ↦ hxA h.1)]
  · have hU : IsOpen {p : V × ℝ | p.2 < ⟪p.1, x⟫} :=
      isOpen_lt continuous_snd (continuous_fst.inner continuous_const)
    refine (continuousAt_const (y := (0 : ℝ))).congr ?_
    filter_upwards [hU.mem_nhds hgt] with p hp
    rw [Set.indicator_of_notMem (fun h ↦ (lt_asymm h.2 hp))]

/-- `(v, c) ↦ μ (A ∩ {⟪v, x⟫ < c})` is continuous at `(v, c)` whenever `v ≠ 0` or `c ≠ 0` (then
the hyperplane `{⟪v, x⟫ = c}` is `μ`-null). -/
theorem continuousAt_halfSpaceMeasure {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    {v : V} {c : ℝ} (hvc : v ≠ 0 ∨ c ≠ 0) :
    ContinuousAt (fun p : V × ℝ ↦ halfSpaceMeasure μ A p.1 p.2) (v, c) := by
  simp_rw [halfSpaceMeasure_eq_integral μ hA]
  refine continuousAt_of_dominated (bound := A.indicator 1) ?_ ?_ ?_ ?_
  · exact Eventually.of_forall fun p ↦ (measurable_const.indicator
      (hA.inter (measurableSet_setOf_inner_lt p.1 p.2))).aestronglyMeasurable
  · exact Eventually.of_forall fun p ↦ Eventually.of_forall (A.norm_indicator_one_inter_le _)
  · exact (integrable_indicator_iff hA).2 (integrableOn_const hfin)
  · filter_upwards [Measure.ae_inner_ne μ hvc] with x hx
    exact continuousAt_indicator_inter_setOf_inner_lt A hx

theorem continuousAt_halfSpaceMeasure_of_ne_zero {A : Set V} (hA : MeasurableSet A)
    (hfin : μ A ≠ ⊤) {v : V} (hv : v ≠ 0) (c : ℝ) :
    ContinuousAt (fun p : V × ℝ ↦ halfSpaceMeasure μ A p.1 p.2) (v, c) :=
  continuousAt_halfSpaceMeasure μ hA hfin (Or.inl hv)

theorem continuousAt_bisectionDefect {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤)
    {v : V} {c : ℝ} (hvc : v ≠ 0 ∨ c ≠ 0) :
    ContinuousAt (fun p : V × ℝ ↦ bisectionDefect μ A p.1 p.2) (v, c) := by
  have h1 := continuousAt_halfSpaceMeasure μ hA hfin hvc
  have h2 : ContinuousAt (fun p : V × ℝ ↦ halfSpaceMeasure μ A (-p.1) (-p.2)) (v, c) := by
    have := continuousAt_halfSpaceMeasure μ hA hfin (v := -v) (c := -c)
      (hvc.imp neg_ne_zero.2 neg_ne_zero.2)
    exact this.comp_of_eq (f := fun p : V × ℝ ↦ (-p.1, -p.2))
      (continuous_fst.neg.prodMk continuous_snd.neg).continuousAt rfl
  exact h1.sub h2

theorem continuousAt_bisectionDefect_of_ne_zero {A : Set V} (hA : MeasurableSet A)
    (hfin : μ A ≠ ⊤) {v : V} (hv : v ≠ 0) (c : ℝ) :
    ContinuousAt (fun p : V × ℝ ↦ bisectionDefect μ A p.1 p.2) (v, c) :=
  continuousAt_bisectionDefect μ hA hfin (Or.inl hv)

/-- The defect is continuous along `x ↦ (e x, 1 - ‖x‖)` for an injective linear map `e`: the
hyperplane is degenerate only at `x = 0`, where the level is `1`. -/
theorem continuousAt_bisectionDefect_one_sub_norm {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] {A : Set V} (hA : MeasurableSet A) (hfin : μ A ≠ ⊤) {e : E →L[ℝ] V}
    (he : Function.Injective e) (x : E) :
    ContinuousAt (fun x ↦ bisectionDefect μ A (e x) (1 - ‖x‖)) x := by
  have hvc : e x ≠ 0 ∨ 1 - ‖x‖ ≠ 0 := by
    by_cases hx : x = 0
    · right
      rw [hx, norm_zero, sub_zero]
      exact one_ne_zero
    · exact Or.inl ((map_ne_zero_iff e he).2 hx)
  exact (continuousAt_bisectionDefect μ hA hfin hvc).comp (f := fun x ↦ (e x, 1 - ‖x‖))
    (e.continuous.prodMk (continuous_const.sub continuous_norm)).continuousAt

/- ### Strict monotonicity on a ball -/

/-- If `S ⊆ T`, `S` is measurable, `T` has finite measure and `T \ S` contains a nonempty open
set, then `S` has strictly smaller measure than `T` for a measure positive on open sets. -/
theorem measureReal_lt_measureReal_of_isOpen_subset_diff {X : Type*} [TopologicalSpace X]
    [MeasurableSpace X] (μ : Measure X) [μ.IsOpenPosMeasure] {S T O : Set X} (hST : S ⊆ T)
    (hS : MeasurableSet S) (hT : μ T ≠ ⊤) (hO : IsOpen O) (hOne : O.Nonempty)
    (hOST : O ⊆ T \ S) : μ.real S < μ.real T := by
  have hpos : 0 < μ.real (T \ S) :=
    ENNReal.toReal_pos ((hO.measure_pos μ hOne).trans_le (measure_mono hOST)).ne'
      (measure_ne_top_of_subset sdiff_subset hT)
  rw [measureReal_sdiff hST hS hT] at hpos
  linarith

omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V] in
/-- In a unit direction `v`, the ball of radius `R` meets the open slab `{x | ⟪v, x⟫ ∈ (c, c')}`
whenever `-R ≤ c < c' ≤ R`. -/
theorem _root_.Metric.nonempty_ball_inter_setOf_inner_mem_Ioo {R : ℝ} {v : V} (hv : ‖v‖ = 1)
    {c c' : ℝ} (hc : -R ≤ c) (hcc : c < c') (hc' : c' ≤ R) :
    (ball (0 : V) R ∩ {x | ⟪v, x⟫ ∈ Ioo c c'}).Nonempty := by
  refine ⟨((c + c') / 2) • v, ?_, ?_⟩
  · rw [mem_ball_zero_iff, norm_smul, hv, mul_one, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · rw [mem_ofPred_eq, inner_smul_right, real_inner_self_eq_norm_sq, hv, mem_Ioo]
    constructor <;> linarith

/-- In a unit direction, the part of the ball of radius `R` below level `c` grows strictly on
`[-R, R]`. -/
theorem halfSpaceMeasure_ball_lt {R : ℝ} {v : V} (hv : ‖v‖ = 1) {c c' : ℝ} (hc : -R ≤ c)
    (hcc : c < c') (hc' : c' ≤ R) :
    halfSpaceMeasure μ (ball 0 R) v c < halfSpaceMeasure μ (ball 0 R) v c' := by
  refine measureReal_lt_measureReal_of_isOpen_subset_diff μ
    (inter_subset_inter_right _ fun _ hx ↦ lt_trans hx hcc)
    (measurableSet_ball.inter (measurableSet_setOf_inner_lt v c))
    (measure_ne_top_of_subset inter_subset_left measure_ball_lt_top.ne)
    (isOpen_ball.inter (isOpen_Ioo.preimage (continuous_const.inner continuous_id)))
    (Metric.nonempty_ball_inter_setOf_inner_mem_Ioo hv hc hcc hc') fun x hx ↦ ?_
  exact ⟨⟨hx.1, hx.2.2⟩, fun h ↦ lt_asymm (show ⟪v, x⟫ < c from h.2) hx.2.1⟩

theorem bisectionDefect_ball_lt {R : ℝ} {v : V} (hv : ‖v‖ = 1) {c c' : ℝ} (hc : -R ≤ c)
    (hcc : c < c') (hc' : c' ≤ R) :
    bisectionDefect μ (ball 0 R) v c < bisectionDefect μ (ball 0 R) v c' := by
  unfold bisectionDefect
  linarith [halfSpaceMeasure_ball_lt μ hv hc hcc hc',
    halfSpaceMeasure_mono μ (A := ball (0 : V) R) measure_ball_lt_top.ne (-v) (neg_le_neg hcc.le)]

/-- **The Borsuk–Ulam step of the ham sandwich theorem.** For an injective linear map
`e : ℝⁿ →L[ℝ] V` and `n` measurable sets of finite measure, some point `x` of the cube `[-1, 1]ⁿ`
makes the defects of all sets for the half-space `{⟪e x, y⟫ < 1 - ‖x‖}` vanish. -/
theorem exists_forall_bisectionDefect_eq_zero {n : ℕ} {e : (Fin n → ℝ) →L[ℝ] V}
    (he : Function.Injective e) (A : Fin n → Set V) (hA : ∀ i, MeasurableSet (A i))
    (hfin : ∀ i, μ (A i) ≠ ⊤) :
    ∃ x : Fin n → ℝ, ∀ i, bisectionDefect μ (A i) (e x) (1 - ‖x‖) = 0 := by
  obtain ⟨x, -, hx⟩ := BorsukUlam.exists_zero_of_odd_on_boundary
    (fun x i ↦ bisectionDefect μ (A i) (e x) (1 - ‖x‖))
    (fun x _ ↦ (continuousAt_pi.2 fun i ↦
      continuousAt_bisectionDefect_one_sub_norm μ (hA i) (hfin i) he x).continuousWithinAt)
    fun x hx ⟨i, hi⟩ ↦ funext fun j ↦
      bisectionDefect_neg_one_sub_norm μ (A j) e.toLinearMap (pi_norm_eq_one_of_mem_Icc hx hi)
  exact ⟨x, congrFun hx⟩

/-- The ham sandwich theorem for measurable sets; see `MeasureTheory.exists_bisecting_hyperplane`
for arbitrary sets of finite measure. -/
theorem exists_bisecting_hyperplane_of_measurableSet {n : ℕ} (hn : 1 ≤ n)
    (hV : Module.finrank ℝ V = n)
    (A : Fin n → Set V) (hA : ∀ i, MeasurableSet (A i)) (hfin : ∀ i, μ (A i) ≠ ⊤) :
    ∃ (v : V) (c : ℝ), v ≠ 0 ∧
      ∀ i, μ (A i ∩ {x | ⟪v, x⟫ < c}) = μ (A i ∩ {x | c < ⟪v, x⟫}) := by
  let e : (Fin n → ℝ) ≃L[ℝ] V :=
    ContinuousLinearEquiv.ofFinrankEq (by rw [Module.finrank_fin_fun, hV])
  obtain ⟨x, hzero⟩ := exists_forall_bisectionDefect_eq_zero μ
    (e := (e : (Fin n → ℝ) →L[ℝ] V)) e.injective A hA hfin
  by_cases hx : x = 0
  · -- every set is null, so any hyperplane bisects
    have : Nontrivial V := Module.nontrivial_of_finrank_pos (by rw [hV]; omega)
    refine exists_bisecting_hyperplane_of_forall_measure_eq_zero μ A fun i ↦ ?_
    have h := hzero i
    rwa [hx, map_zero, norm_zero, sub_zero, bisectionDefect_zero_one,
      measureReal_eq_zero_iff (hfin i)] at h
  · exact ⟨e x, 1 - ‖x‖, fun h ↦ hx (e.map_eq_zero_iff.1 h), fun i ↦
      (bisectionDefect_eq_zero_iff μ (hfin i) _ _).1 (hzero i)⟩

/-- **Ham sandwich theorem.** In an `n`-dimensional real inner product space (`n ≥ 1`) with an
additive Haar measure, any `n` sets of finite measure are simultaneously bisected by one affine
hyperplane `{⟪v, x⟫ = c}`. No measurability is needed: the measurable hulls of the sets are
bisected, and a measurable hull meets every measurable set in a set of the same measure. -/
theorem exists_bisecting_hyperplane {n : ℕ} (hn : 1 ≤ n) (hV : Module.finrank ℝ V = n)
    (A : Fin n → Set V) (hfin : ∀ i, μ (A i) ≠ ⊤) :
    ∃ (v : V) (c : ℝ), v ≠ 0 ∧
      ∀ i, μ (A i ∩ {x | ⟪v, x⟫ < c}) = μ (A i ∩ {x | c < ⟪v, x⟫}) := by
  obtain ⟨v, c, hv, h⟩ := exists_bisecting_hyperplane_of_measurableSet μ hn hV
    (fun i ↦ toMeasurable μ (A i)) (fun i ↦ measurableSet_toMeasurable _ _)
    (fun i ↦ by rw [measure_toMeasurable]; exact hfin i)
  refine ⟨v, c, hv, fun i ↦ ?_⟩
  have h1 := Measure.measure_toMeasurable_inter (μ := μ) (measurableSet_setOf_inner_lt v c) (hfin i)
  have h2 := Measure.measure_toMeasurable_inter (μ := μ) (s := {x | c < ⟪v, x⟫})
    (isOpen_lt continuous_const (continuous_const.inner continuous_id)).measurableSet (hfin i)
  rw [← h1, ← h2]
  exact h i

end AddHaar

end MeasureTheory
