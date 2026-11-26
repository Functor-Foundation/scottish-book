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

public import FormalConjecturesForMathlib.Topology.MetricSpace.LipschitzCurveLimit
public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.UniformConvergence

/-!
# A compact connected image of a map of bounded variation is a Lipschitz curve

Let `R` be a compact, preconnected, nonempty subset of a finite-dimensional real normed space `E`
which is the image of a set `s ⊆ ℝ` under a map `γ` of bounded variation (no continuity assumed),
with variation `V`. Then `R` is the image of `[0, 1]` under a `C · 4V`-Lipschitz map, where
`C = lipschitzExtensionConstant E` depends only on `E`. In particular a set which is the image of
`[0, 1]` both under a continuous map and under a map of bounded variation is the image of `[0, 1]`
under a map which is both. This answers the first question of Problem 93 of the Scottish Book
(Mazur), affirmatively answered by A. J. Ward in 1937 with a sharper length bound.

## Main results

* `BoundedVariationOn.exists_lipschitzWith_image_Icc_eq`: the Lipschitz parametrization.
* `exists_continuousOn_boundedVariationOn_image_Icc_eq`: a continuous description and a
  description of bounded variation give one which is both.

## Proof

The argument does not go through Hausdorff measure or arcs.
* An `ε`-separated finite subset of `R` has at most `1 + V / ε` points: sort preimages of its
  points and compare with the variation (`LipschitzCurve.card_sub_one_mul_le_eVariationOn`, any
  metric space; through `eVariationOn.natCast_card_sub_one_mul_le` and
  `eVariationOn.ofReal_card_sub_one_mul_le`: values at distance `≥ ε` at the points of a finite
  set `T` force variation `≥ (#T - 1) * ε`). Separation is non-strict here (`ε ≤ dist`), unlike
  `Metric.IsSeparated`.
* Hence (`LipschitzCurve.card_sub_one_mul_le_toReal_eVariationOn`,
  `LipschitzCurve.card_le_floor_div_add_one`) a maximal `ε`-separated finite subset `W ⊆ R`
  exists; it is an `ε`-net of `R` (`LipschitzCurve.exists_maximal_separated`, through
  `Finset.exists_card_max_of_card_le`, `LipschitzCurve.separated_singleton` and
  `LipschitzCurve.Separated.insert`).
* Since `R` is preconnected, the graph on `W` with edges of length `< 2ε` is connected
  (`LipschitzCurve.exists_adjacent`: the `ε`-balls around a part of `W` and around the rest
  cover `R`, `LipschitzCurve.subset_biUnion_ball_union_biUnion_ball`, and two such families of
  balls covering a preconnected set meet, `IsPreconnected.exists_dist_lt_of_subset_biUnion_ball`),
  so a walk through all of `W` with at most `2 (#W - 1)` steps exists
  (`LipschitzCurve.exists_walk`, by induction on the number of visited points in
  `LipschitzCurve.exists_walk_eq_or_le_card`, with `LipschitzCurve.image_range_subset_of_mem`;
  each step `LipschitzCurve.exists_walk_step` inserts a detour `u, v, u` into the walk,
  `LipschitzCurve.insertDetour`).
* Placing the `n` steps of the walk at times `k / n` and extending by the Lipschitz extension
  theorem for finite-dimensional targets (`LipschitzOnWith.extend_finite_dimension`) gives a
  `C · 2εn ≤ C · 4V`-Lipschitz curve which stays `2Cε`-close to `R` and passes within `ε` of every
  point of `R` (`LipschitzCurve.exists_approx_curve_of_net` for a finite `ε`-net `W`, with
  constant `C · 4 (#W - 1) ε`; `LipschitzCurve.exists_approx_curve`).
* Arzelà–Ascoli gives a uniformly convergent subsequence as `ε → 0`; its limit is
  `C · 4V`-Lipschitz and its image is exactly `R`
  (`exists_subseq_tendsto_lipschitzWith_image_Icc_eq`).

## References

* S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 93 and its
  addendum (A. J. Ward, March 23, 1937).
* R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 93.
-/

@[expose] public section

open Set Metric Filter Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace LipschitzCurve

section Metric

variable {E : Type*} [MetricSpace E]

/-- A finite set is `ε`-separated if distinct points are at distance at least `ε`. -/
def Separated (ε : ℝ) (W : Finset E) : Prop :=
  ∀ x ∈ W, ∀ y ∈ W, x ≠ y → ε ≤ dist x y

/-- If the values of `f` at distinct points of a finite subset `T` of `s` are at extended
distance at least `ε`, then the variation of `f` on `s` is at least `(#T - 1) * ε`. -/
theorem _root_.eVariationOn.natCast_card_sub_one_mul_le {α F : Type*} [LinearOrder α]
    [PseudoEMetricSpace F] {f : α → F} {s : Set α} {T : Finset α} (hT : (T : Set α) ⊆ s)
    {ε : ℝ≥0∞} (hε : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ≤ edist (f x) (f y)) :
    ((T.card - 1 : ℕ) : ℝ≥0∞) * ε ≤ eVariationOn f s := by
  rcases Nat.eq_zero_or_pos T.card with h0 | hpos
  · simp [h0]
  let e := T.orderEmbOfFin rfl
  let u : ℕ → α := fun i ↦ e ⟨min i (T.card - 1), by omega⟩
  have hu : Monotone u := fun i j hij ↦ e.monotone (by
    show min i (T.card - 1) ≤ min j (T.card - 1)
    omega)
  have huT : ∀ i, u i ∈ T := fun i ↦ T.orderEmbOfFin_mem rfl _
  refine le_trans ?_ (eVariationOn.sum_le (f := f) (n := T.card - 1) hu fun i ↦ hT (huT i))
  calc ((T.card - 1 : ℕ) : ℝ≥0∞) * ε = ∑ _i ∈ Finset.range (T.card - 1), ε := by simp
    _ ≤ _ := Finset.sum_le_sum fun i hi ↦ hε _ (huT _) _ (huT _) fun h ↦ by
      have h2 := e.injective h
      simp only [Fin.mk.injEq, Finset.mem_range] at h2 hi
      omega

/-- If the values of a map `f` into a metric space at distinct points of a finite subset `T` of
`s` are at distance at least `ε ≥ 0`, then the variation of `f` on `s` is at least
`(#T - 1) * ε`. -/
theorem _root_.eVariationOn.ofReal_card_sub_one_mul_le {α F : Type*} [LinearOrder α]
    [PseudoMetricSpace F] {f : α → F} {s : Set α} {T : Finset α} (hT : (T : Set α) ⊆ s)
    {ε : ℝ} (hε : 0 ≤ ε) (hsep : ∀ x ∈ T, ∀ y ∈ T, x ≠ y → ε ≤ dist (f x) (f y)) :
    ENNReal.ofReal (((T.card : ℝ) - 1) * ε) ≤ eVariationOn f s := by
  refine le_trans ?_ (eVariationOn.natCast_card_sub_one_mul_le hT fun x hx y hy hxy ↦
    (edist_dist (f x) (f y)).symm ▸ ENNReal.ofReal_le_ofReal (hsep x hx y hy hxy))
  rw [← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (Nat.cast_nonneg _)]
  refine ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right ?_ hε)
  rcases T.card with _ | n <;> simp

/-- An `ε`-separated finite subset of the image of a set under a map of bounded variation has at
most `1 + V / ε` points. -/
theorem card_sub_one_mul_le_eVariationOn {γ : ℝ → E} {s : Set ℝ} {ε : ℝ} (hε : 0 ≤ ε)
    {W : Finset E} (hW : (W : Set E) ⊆ γ '' s) (hsep : Separated ε W) :
    ENNReal.ofReal (((W.card : ℝ) - 1) * ε) ≤ eVariationOn γ s := by
  classical
  choose! t hts hγt using fun x (hx : x ∈ W) ↦ hW hx
  have hinj : Set.InjOn t W := fun x hx y hy h ↦ by rw [← hγt x hx, ← hγt y hy, h]
  rw [← Finset.card_image_of_injOn hinj]
  refine eVariationOn.ofReal_card_sub_one_mul_le (by simpa [Set.subset_def] using hts) hε ?_
  simp only [Finset.mem_image]
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ hne
  rw [hγt x hx, hγt y hy]
  exact hsep x hx y hy fun h ↦ hne (h ▸ rfl)

/-- The variation bound `(#W - 1) * ε ≤ V` for an `ε`-separated finite subset `W` of the image
of `s` under a map `γ` of bounded variation, with `V` the (finite) variation as a real number. -/
theorem card_sub_one_mul_le_toReal_eVariationOn {γ : ℝ → E} {s : Set ℝ}
    (hγ : BoundedVariationOn γ s) {ε : ℝ} (hε : 0 ≤ ε) {W : Finset E} (hW : (W : Set E) ⊆ γ '' s)
    (hsep : Separated ε W) : ((W.card : ℝ) - 1) * ε ≤ (eVariationOn γ s).toReal :=
  (ENNReal.ofReal_le_iff_le_toReal hγ).1 (card_sub_one_mul_le_eVariationOn hε hW hsep)

/-- An `ε`-separated finite subset of the image of `s` under a map `γ` of bounded variation has
at most `⌊V / ε⌋₊ + 1` points, where `V` is the variation of `γ` on `s`. -/
theorem card_le_floor_div_add_one {γ : ℝ → E} {s : Set ℝ} (hγ : BoundedVariationOn γ s)
    {ε : ℝ} (hε : 0 < ε) {W : Finset E} (hW : (W : Set E) ⊆ γ '' s) (hsep : Separated ε W) :
    W.card ≤ ⌊(eVariationOn γ s).toReal / ε⌋₊ + 1 := by
  have h2 : (W.card : ℝ) - 1 ≤ (eVariationOn γ s).toReal / ε := by
    rw [le_div_iff₀ hε]; exact card_sub_one_mul_le_toReal_eVariationOn hγ hε.le hW hsep
  have h3 : W.card - 1 ≤ ⌊(eVariationOn γ s).toReal / ε⌋₊ := by
    apply Nat.le_floor
    rcases Nat.eq_zero_or_pos W.card with h0 | hpos
    · rw [h0]; simp only [Nat.zero_sub, Nat.cast_zero]; positivity
    · rw [Nat.cast_sub hpos]; simpa using h2
  omega

/-- A singleton is `ε`-separated. -/
theorem separated_singleton (ε : ℝ) (x : E) : Separated ε {x} := by
  intro a ha b hb hab
  rw [Finset.mem_singleton] at ha hb
  exact absurd (ha.trans hb.symm) hab

/-- Adding to an `ε`-separated finite set a point at distance at least `ε` from all of its points
keeps it `ε`-separated. -/
theorem Separated.insert [DecidableEq E] {ε : ℝ} {W : Finset E} (hW : Separated ε W) {x : E}
    (hx : ∀ w ∈ W, ε ≤ dist x w) : Separated ε (insert x W) := by
  intro a ha b hb hab
  rw [Finset.mem_insert] at ha hb
  rcases ha with rfl | ha <;> rcases hb with rfl | hb
  · exact absurd rfl hab
  · exact hx b hb
  · rw [dist_comm]; exact hx a ha
  · exact hW a ha b hb hab

/-- If a property of finite sets holds for some finite set and only for finite sets with at most
`M` elements, then it holds for a finite set of maximal cardinality. -/
theorem _root_.Finset.exists_card_max_of_card_le {α : Type*} {p : Finset α → Prop}
    {W₀ : Finset α} (h₀ : p W₀) {M : ℕ} (hM : ∀ W, p W → W.card ≤ M) :
    ∃ W, p W ∧ ∀ W', p W' → W'.card ≤ W.card := by
  classical
  let P : ℕ → Prop := fun k ↦ ∃ W, p W ∧ W.card = k
  have hPle : ∀ k, P k → k ≤ M := fun k ⟨W, hW, hWc⟩ ↦ hWc ▸ hM W hW
  obtain ⟨W, hW, hWc⟩ : P (Nat.findGreatest P M) :=
    Nat.findGreatest_spec (hPle _ ⟨W₀, h₀, rfl⟩) ⟨W₀, h₀, rfl⟩
  exact ⟨W, hW, fun W' hW' ↦ hWc ▸ Nat.le_findGreatest (hM W' hW') ⟨W', hW', rfl⟩⟩

/-- If `ε`-separated finite subsets of `R` have bounded cardinality, a maximal one exists, and it
is an `ε`-net of `R`. -/
theorem exists_maximal_separated {R : Set E} (hR : R.Nonempty) {ε : ℝ} (hε : 0 < ε) {M : ℕ}
    (hM : ∀ W : Finset E, (W : Set E) ⊆ R → Separated ε W → W.card ≤ M) :
    ∃ W : Finset E, (W : Set E) ⊆ R ∧ W.Nonempty ∧ Separated ε W ∧
      ∀ x ∈ R, ∃ w ∈ W, dist x w < ε := by
  classical
  obtain ⟨x₀, hx₀⟩ := hR
  have h₀ : (({x₀} : Finset E) : Set E) ⊆ R ∧ Separated ε {x₀} :=
    ⟨by simpa using hx₀, separated_singleton ε x₀⟩
  obtain ⟨W, ⟨hWR, hWsep⟩, hmax⟩ := Finset.exists_card_max_of_card_le (p := fun W : Finset E ↦
    (W : Set E) ⊆ R ∧ Separated ε W) h₀ fun W h ↦ hM W h.1 h.2
  have hne : W.Nonempty := Finset.card_pos.1 (by simpa using hmax {x₀} h₀)
  refine ⟨W, hWR, hne, hWsep, fun x hx ↦ ?_⟩
  by_contra hcon
  push Not at hcon
  have hxW : x ∉ W := fun h ↦ (hcon x h).not_gt (by rwa [dist_self])
  have := hmax (insert x W) ⟨by simpa using Set.insert_subset hx hWR, hWsep.insert hcon⟩
  rw [Finset.card_insert_of_notMem hxW] at this
  omega

/-- If every point of `R` is within `ε` of a point of `W`, then the `ε`-balls around the points
of any `A` together with those around the points of `W \ A` cover `R`. -/
theorem subset_biUnion_ball_union_biUnion_ball {R W : Set E} {ε : ℝ}
    (hnet : ∀ x ∈ R, ∃ w ∈ W, dist x w < ε) (A : Set E) :
    R ⊆ (⋃ u ∈ A, ball u ε) ∪ ⋃ v ∈ W \ A, ball v ε := by
  intro x hx
  obtain ⟨w, hw, hxw⟩ := hnet x hx
  by_cases hwA : w ∈ A
  · exact Or.inl (mem_biUnion hwA (mem_ball.2 hxw))
  · exact Or.inr (mem_biUnion ⟨hw, hwA⟩ (mem_ball.2 hxw))

/-- If a preconnected set `R` is covered by the `ε`-balls around the points of `A` and of `B`,
and contains a point of `A` and a point of `B`, then some point of `A` is at distance `< 2ε` from
some point of `B`. -/
theorem _root_.IsPreconnected.exists_dist_lt_of_subset_biUnion_ball {R A B : Set E}
    (hR : IsPreconnected R) {ε : ℝ} (hε : 0 < ε)
    (hcover : R ⊆ (⋃ u ∈ A, ball u ε) ∪ ⋃ v ∈ B, ball v ε) {a b : E} (ha : a ∈ A) (haR : a ∈ R)
    (hb : b ∈ B) (hbR : b ∈ R) : ∃ u ∈ A, ∃ v ∈ B, dist u v < 2 * ε := by
  obtain ⟨x, -, hxU, hxV⟩ := hR _ _ (isOpen_biUnion fun _ _ ↦ isOpen_ball)
    (isOpen_biUnion fun _ _ ↦ isOpen_ball) hcover ⟨a, haR, mem_biUnion ha (mem_ball_self hε)⟩
    ⟨b, hbR, mem_biUnion hb (mem_ball_self hε)⟩
  simp only [mem_iUnion, mem_ball, exists_prop] at hxU hxV
  obtain ⟨u, hu, hxu⟩ := hxU
  obtain ⟨v, hv, hxv⟩ := hxV
  refine ⟨u, hu, v, hv, (dist_triangle u x v).trans_lt ?_⟩
  rw [dist_comm] at hxu
  linarith

/-- In a preconnected set with an `ε`-net `W`, every nonempty proper part of `W` is at distance
`< 2ε` from its complement in `W`. -/
theorem exists_adjacent {R : Set E} (hR : IsPreconnected R) {ε : ℝ} (hε : 0 < ε) {W : Finset E}
    (hWR : (W : Set E) ⊆ R) (hnet : ∀ x ∈ R, ∃ w ∈ W, dist x w < ε) {A : Finset E}
    (hAW : A ⊆ W) (hA : A.Nonempty) (hAW' : A ≠ W) :
    ∃ u ∈ A, ∃ v ∈ W, v ∉ A ∧ dist u v < 2 * ε := by
  obtain ⟨b, hbW, hbA⟩ := Finset.exists_of_ssubset (Finset.ssubset_iff_subset_ne.2 ⟨hAW, hAW'⟩)
  obtain ⟨a, ha⟩ := hA
  obtain ⟨u, hu, v, ⟨hvW, hvA⟩, huv⟩ := hR.exists_dist_lt_of_subset_biUnion_ball hε
    (subset_biUnion_ball_union_biUnion_ball (W := (W : Set E)) hnet A) (Finset.mem_coe.2 ha)
    (hWR (hAW ha)) ⟨hbW, hbA⟩ (hWR hbW)
  exact ⟨u, hu, v, hvW, hvA, huv⟩

omit [MetricSpace E] in
/-- The walk `w` with a detour to `v` after step `j`: `w 0, …, w j, v, w j, w (j + 1), …`. -/
def insertDetour (w : ℕ → E) (j : ℕ) (v : E) : ℕ → E :=
  fun i ↦ if i ≤ j then w i else if i = j + 1 then v else w (i - 2)

omit [MetricSpace E] in
lemma insertDetour_of_le {w : ℕ → E} {j i : ℕ} {v : E} (h : i ≤ j) :
    insertDetour w j v i = w i :=
  if_pos h

omit [MetricSpace E] in
@[simp]
lemma insertDetour_succ (w : ℕ → E) (j : ℕ) (v : E) : insertDetour w j v (j + 1) = v := by
  simp [insertDetour]

omit [MetricSpace E] in
lemma insertDetour_add_two {w : ℕ → E} {j i : ℕ} {v : E} (h : j ≤ i) :
    insertDetour w j v (i + 2) = w i := by
  simp only [insertDetour]
  rw [if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel]

omit [MetricSpace E] in
/-- The detour visits `v` and every point of the walk. -/
lemma image_range_insertDetour [DecidableEq E] (w : ℕ → E) {j n : ℕ} (hj : j ≤ n) (v : E) :
    insert v ((Finset.range (n + 1)).image w) ⊆
      (Finset.range (n + 2 + 1)).image (insertDetour w j v) := by
  intro x hx
  simp only [Finset.mem_insert, Finset.mem_image, Finset.mem_range] at hx ⊢
  rcases hx with rfl | ⟨i, hi, rfl⟩
  · exact ⟨j + 1, by omega, insertDetour_succ w j x⟩
  · rcases le_or_gt i j with hij | hij
    · exact ⟨i, by omega, insertDetour_of_le hij⟩
    · exact ⟨i + 2, by omega, insertDetour_add_two hij.le⟩

/-- A detour along a `δ`-close pair keeps all steps shorter than `δ`. -/
lemma dist_insertDetour_lt {w : ℕ → E} {n j : ℕ} {v : E} {δ : ℝ}
    (hw : ∀ i < n, dist (w i) (w (i + 1)) < δ) (hj : j ≤ n) (hv : dist (w j) v < δ) :
    ∀ i < n + 2, dist (insertDetour w j v i) (insertDetour w j v (i + 1)) < δ := by
  intro i hi
  rcases lt_trichotomy i j with h | rfl | h
  · rw [insertDetour_of_le h.le, insertDetour_of_le (h : i + 1 ≤ j)]
    exact hw i (by omega)
  · rw [insertDetour_of_le le_rfl, insertDetour_succ]
    exact hv
  · obtain ⟨k, rfl⟩ : ∃ k, i = k + 1 := ⟨i - 1, by omega⟩
    rcases eq_or_lt_of_le (show j ≤ k by omega) with rfl | hk
    · rw [insertDetour_succ, insertDetour_add_two le_rfl, dist_comm]
      exact hv
    · obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
      rw [insertDetour_add_two (by omega : j ≤ m), insertDetour_add_two (by omega : j ≤ m + 1)]
      exact hw m (by omega)

omit [MetricSpace E] in
lemma insertDetour_mem {w : ℕ → E} {n j : ℕ} {v : E} {W : Finset E} (hw : ∀ i ≤ n, w i ∈ W)
    (hj : j ≤ n) (hv : v ∈ W) : ∀ i ≤ n + 2, insertDetour w j v i ∈ W := by
  intro i hi
  simp only [insertDetour]
  split_ifs with h1 h2
  · exact hw i (by omega)
  · exact hv
  · exact hw _ (by omega)

/-- One step of `exists_walk`: a walk inside `W` that misses part of `W` is extended by two steps
(a detour to a `δ`-close new point and back) so that it visits one more point. -/
lemma exists_walk_step [DecidableEq E] {W : Finset E} {δ : ℝ}
    (hconn : ∀ A : Finset E, A ⊆ W → A.Nonempty → A ≠ W →
      ∃ u ∈ A, ∃ v ∈ W, v ∉ A ∧ dist u v < δ)
    {n : ℕ} {w : ℕ → E} (hw : ∀ i < n, dist (w i) (w (i + 1)) < δ) (hmem : ∀ i ≤ n, w i ∈ W)
    (hW : (Finset.range (n + 1)).image w ≠ W) :
    ∃ w' : ℕ → E, (∀ i < n + 2, dist (w' i) (w' (i + 1)) < δ) ∧ (∀ i ≤ n + 2, w' i ∈ W) ∧
      ((Finset.range (n + 1)).image w).card + 1 ≤ ((Finset.range (n + 2 + 1)).image w').card := by
  have hsub : (Finset.range (n + 1)).image w ⊆ W := Finset.image_subset_iff.2 fun i hi ↦
    hmem i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))
  obtain ⟨u, hu, v, hvW, hvC, huv⟩ :=
    hconn _ hsub ⟨w 0, Finset.mem_image_of_mem w (Finset.mem_range.2 n.succ_pos)⟩ hW
  obtain ⟨j, hj, rfl⟩ := Finset.mem_image.1 hu
  have hj : j ≤ n := Nat.lt_succ_iff.1 (Finset.mem_range.1 hj)
  refine ⟨insertDetour w j v, dist_insertDetour_lt hw hj huv, insertDetour_mem hmem hj hvW, ?_⟩
  rw [← Finset.card_insert_of_notMem hvC]
  exact Finset.card_le_card (image_range_insertDetour w hj v)

omit [MetricSpace E] in
/-- A walk `w 0, …, w n` whose points lie in `W` visits a subset of `W`. -/
lemma image_range_subset_of_mem [DecidableEq E] {W : Finset E} {n : ℕ} {w : ℕ → E}
    (hmem : ∀ i ≤ n, w i ∈ W) : (Finset.range (n + 1)).image w ⊆ W :=
  Finset.image_subset_iff.2 fun i hi ↦ hmem i (Nat.lt_succ_iff.1 (Finset.mem_range.1 hi))

/-- The induction behind `exists_walk`: for every `k` there is a walk inside `W` with steps shorter
than `δ`, at most `2 (m - 1)` steps for the number `m` of points it visits, which visits all of
`W` or at least `k + 1` points. -/
lemma exists_walk_eq_or_le_card [DecidableEq E] {W : Finset E} {w₀ : E} (hw₀ : w₀ ∈ W) {δ : ℝ}
    (hconn : ∀ A : Finset E, A ⊆ W → A.Nonempty → A ≠ W →
      ∃ u ∈ A, ∃ v ∈ W, v ∉ A ∧ dist u v < δ) (k : ℕ) :
    ∃ (n : ℕ) (w : ℕ → E), n + 2 ≤ 2 * ((Finset.range (n + 1)).image w).card ∧
      (∀ i < n, dist (w i) (w (i + 1)) < δ) ∧ (∀ i ≤ n, w i ∈ W) ∧
      ((Finset.range (n + 1)).image w = W ∨ k + 1 ≤ ((Finset.range (n + 1)).image w).card) := by
  induction k with
  | zero =>
    refine ⟨0, fun _ ↦ w₀, ?_, fun i hi ↦ absurd hi (Nat.not_lt_zero _), fun _ _ ↦ hw₀, ?_⟩
    · simp
    · right; simp
  | succ k ih =>
    obtain ⟨n, w, hlen, hch, hmem, hcase⟩ := ih
    by_cases hCW : (Finset.range (n + 1)).image w = W
    · exact ⟨n, w, hlen, hch, hmem, Or.inl hCW⟩
    have hk := hcase.resolve_left hCW
    obtain ⟨w', hch', hmem', hcard⟩ := exists_walk_step hconn hch hmem hCW
    exact ⟨n + 2, w', by omega, hch', hmem', Or.inr (by omega)⟩

/-- A walk through all points of a finite set whose "graph of `δ`-close points" is connected, with
at most `2 (#W - 1)` steps. -/
theorem exists_walk {W : Finset E} {w₀ : E} (hw₀ : w₀ ∈ W) {δ : ℝ}
    (hconn : ∀ A : Finset E, A ⊆ W → A.Nonempty → A ≠ W →
      ∃ u ∈ A, ∃ v ∈ W, v ∉ A ∧ dist u v < δ) :
    ∃ (n : ℕ) (w : ℕ → E), n + 2 ≤ 2 * W.card ∧ (∀ i < n, dist (w i) (w (i + 1)) < δ) ∧
      (∀ i ≤ n, w i ∈ W) ∧ ∀ x ∈ W, ∃ i ≤ n, w i = x := by
  classical
  obtain ⟨n, w, hlen, hch, hmem, hcase⟩ := exists_walk_eq_or_le_card hw₀ hconn W.card
  have hCW : (Finset.range (n + 1)).image w = W := hcase.resolve_right fun h ↦ by
    have := Finset.card_le_card (image_range_subset_of_mem hmem)
    omega
  refine ⟨n, w, hCW ▸ hlen, hch, hmem, fun x hx ↦ ?_⟩
  obtain ⟨i, hi, hix⟩ := Finset.mem_image.1 (hCW ▸ hx)
  exact ⟨i, Nat.lt_succ_iff.1 (Finset.mem_range.1 hi), hix⟩

/-- Along a walk with steps of length `< δ`, `dist (w i) (w j) ≤ δ (j - i)`. -/
theorem dist_walk_le {n : ℕ} {w : ℕ → E} {δ : ℝ} (hw : ∀ i < n, dist (w i) (w (i + 1)) < δ)
    {i j : ℕ} (hij : i ≤ j) (hj : j ≤ n) : dist (w i) (w j) ≤ δ * ((j : ℝ) - i) := by
  induction j, hij using Nat.le_induction with
  | base => simp
  | succ j hij ih =>
    have h1 := ih (by omega)
    have h2 := hw j (by omega)
    calc dist (w i) (w (j + 1)) ≤ dist (w i) (w j) + dist (w j) (w (j + 1)) := dist_triangle _ _ _
      _ ≤ δ * ((j : ℝ) - i) + δ := by linarith
      _ = δ * (((j + 1 : ℕ) : ℝ) - i) := by push_cast; ring


/-- `⌊(k / n) * n⌋₊ = k` for natural numbers `k ≤ n` (also when `n = 0`). -/
theorem _root_.Nat.floor_natCast_div_mul_natCast {k n : ℕ} (hk : k ≤ n) :
    ⌊((k : ℝ) / n) * n⌋₊ = k := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    simp
  · rw [div_mul_cancel₀ _ (by positivity)]
    exact Nat.floor_natCast k

/-- A walk with `n` steps of length `< δ`, read at the times `k / n` as `t ↦ w ⌊t n⌋₊`, is
`δ n`-Lipschitz on these times. -/
theorem lipschitzOnWith_walk {n : ℕ} {w : ℕ → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ i < n, dist (w i) (w (i + 1)) < δ) :
    LipschitzOnWith (Real.toNNReal (δ * n)) (fun t : ℝ ↦ w ⌊t * n⌋₊)
      {t | ∃ k ≤ n, t = k / n} := by
  apply LipschitzOnWith.of_dist_le_mul
  rintro x ⟨k, hk, rfl⟩ y ⟨l, hl, rfl⟩
  simp only [Nat.floor_natCast_div_mul_natCast hk, Nat.floor_natCast_div_mul_natCast hl]
  rw [Real.coe_toNNReal _ (mul_nonneg hδ (Nat.cast_nonneg _))]
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · obtain rfl : k = 0 := by omega
    obtain rfl : l = 0 := by omega
    simp
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have hd : dist ((k : ℝ) / n) ((l : ℝ) / n) = |(k : ℝ) - l| / n := by
    rw [Real.dist_eq, ← sub_div, abs_div, abs_of_pos hnR]
  rw [hd, mul_assoc, mul_div_cancel₀ _ hnR.ne']
  rcases le_total k l with hkl | hlk
  · have := dist_walk_le hw hkl hl
    rw [abs_of_nonpos (by simp only [sub_nonpos]; exact_mod_cast hkl)]
    linarith
  · have := dist_walk_le hw hlk hk
    rw [dist_comm, abs_of_nonneg (by simp only [sub_nonneg]; exact_mod_cast hlk)]
    linarith

/-- Every `t ∈ [0, 1]` is within `1 / n` of some time `k / n` with `k ≤ n`, in the form
`dist t (k / n) * n ≤ 1` (which also holds for `n = 0`). -/
theorem exists_le_dist_div_mul_le_one (n : ℕ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ∃ k ≤ n, dist t ((k : ℝ) / n) * n ≤ 1 := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · exact ⟨0, le_rfl, by simp⟩
  have hnR : (0 : ℝ) < n := by exact_mod_cast hn
  have htn0 : 0 ≤ t * n := mul_nonneg ht.1 hnR.le
  have hkle : (⌊t * n⌋₊ : ℝ) ≤ t * n := Nat.floor_le htn0
  have hklt : t * n < ⌊t * n⌋₊ + 1 := Nat.lt_floor_add_one _
  have hkn : (⌊t * n⌋₊ : ℝ) ≤ n := hkle.trans (by nlinarith [ht.2])
  refine ⟨⌊t * n⌋₊, by exact_mod_cast hkn, ?_⟩
  rw [Real.dist_eq, abs_of_nonneg (by rw [sub_nonneg, div_le_iff₀ hnR]; exact hkle), sub_mul,
    div_mul_cancel₀ _ hnR.ne']
  linarith

end Metric

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A walk with `n` steps of length `< δ` in a finite-dimensional real normed space is interpolated
by a `C δn`-Lipschitz curve through the points `w k` at times `k / n`, staying `Cδ`-close to the
walk on `[0, 1]`, where `C = lipschitzExtensionConstant E`. -/
theorem exists_lipschitz_of_walk {n : ℕ} {w : ℕ → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hw : ∀ i < n, dist (w i) (w (i + 1)) < δ) :
    ∃ p : ℝ → E, LipschitzWith (lipschitzExtensionConstant E * Real.toNNReal (δ * n)) p ∧
      (∀ k ≤ n, p (k / n) = w k) ∧
      ∀ t ∈ Icc (0 : ℝ) 1, ∃ k ≤ n, dist (p t) (w k) ≤ lipschitzExtensionConstant E * δ := by
  set C := lipschitzExtensionConstant E with hC
  obtain ⟨p, hp, hEq⟩ := (lipschitzOnWith_walk hδ hw).extend_finite_dimension
  have hpD : ∀ k ≤ n, p (k / n) = w k := fun k hk ↦ by
    rw [← hEq ⟨k, hk, rfl⟩]
    simp only [Nat.floor_natCast_div_mul_natCast hk]
  refine ⟨p, hp, hpD, fun t ht ↦ ?_⟩
  obtain ⟨k, hkn, hk⟩ := exists_le_dist_div_mul_le_one n ht
  refine ⟨k, hkn, ?_⟩
  have := hp.dist_le_mul t (k / n)
  rw [hpD k hkn, NNReal.coe_mul, Real.coe_toNNReal _ (mul_nonneg hδ (Nat.cast_nonneg _))] at this
  have hCδ : (0 : ℝ) ≤ C * δ := mul_nonneg C.2 hδ
  calc dist (p t) (w k) ≤ C * (δ * n) * dist t (k / n) := this
    _ = C * δ * (dist t (k / n) * n) := by ring
    _ ≤ C * δ * 1 := mul_le_mul_of_nonneg_left hk hCδ
    _ = C * δ := mul_one _

/-- A preconnected set `R` with a finite `ε`-net `W ⊆ R` carries a `C · 4 (#W - 1) ε`-Lipschitz
curve on `[0, 1]` which stays `2Cε`-close to `R` and passes within `ε` of every point of `R`,
where `C = lipschitzExtensionConstant E`. -/
theorem exists_approx_curve_of_net {R : Set E} (hRc : IsPreconnected R) {ε : ℝ} (hε : 0 < ε)
    {W : Finset E} (hWR : (W : Set E) ⊆ R) {w₀ : E} (hw₀ : w₀ ∈ W)
    (hnet : ∀ x ∈ R, ∃ w ∈ W, dist x w < ε) :
    ∃ p : ℝ → E, LipschitzWith
        (lipschitzExtensionConstant E * Real.toNNReal (4 * (((W.card : ℝ) - 1) * ε))) p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ R, dist (p t) x ≤ lipschitzExtensionConstant E * (2 * ε)) ∧
      ∀ x ∈ R, ∃ t ∈ Icc (0 : ℝ) 1, dist (p t) x < ε := by
  obtain ⟨n, w, hlen, hch, hmem, hcov⟩ := exists_walk hw₀ (δ := 2 * ε)
    (fun A hAW hA hAW' ↦ exists_adjacent hRc hε hWR hnet hAW hA hAW')
  obtain ⟨p, hp, hpk, hpclose⟩ := exists_lipschitz_of_walk (by positivity : (0 : ℝ) ≤ 2 * ε) hch
  refine ⟨p, hp.weaken ?_, ?_, ?_⟩
  · refine mul_le_mul le_rfl (Real.toNNReal_le_toNNReal ?_) zero_le zero_le
    have hn : (n : ℝ) + 2 ≤ 2 * W.card := by exact_mod_cast hlen
    nlinarith
  · intro t ht
    obtain ⟨k, hk, hd⟩ := hpclose t ht
    exact ⟨w k, hWR (hmem k hk), hd⟩
  · intro x hx
    obtain ⟨v, hv, hxv⟩ := hnet x hx
    obtain ⟨k, hk, rfl⟩ := hcov v hv
    refine ⟨k / n, ⟨by positivity, div_le_one_of_le₀ (by exact_mod_cast hk) (by positivity)⟩, ?_⟩
    rw [hpk k hk, dist_comm]; exact hxv

/-- For every `ε > 0`, a `C · 4V`-Lipschitz curve on `[0, 1]` which stays `2Cε`-close to `R` and
passes within `ε` of every point of `R`, where `C = lipschitzExtensionConstant E`. -/
theorem exists_approx_curve {R : Set E} (hRc : IsPreconnected R) (hRne : R.Nonempty)
    {γ : ℝ → E} {s : Set ℝ} (hγ : BoundedVariationOn γ s) (hR : γ '' s = R) {ε : ℝ}
    (hε : 0 < ε) :
    ∃ p : ℝ → E, LipschitzWith
        (lipschitzExtensionConstant E * Real.toNNReal (4 * (eVariationOn γ s).toReal)) p ∧
      (∀ t ∈ Icc (0 : ℝ) 1, ∃ x ∈ R, dist (p t) x ≤ lipschitzExtensionConstant E * (2 * ε)) ∧
      ∀ x ∈ R, ∃ t ∈ Icc (0 : ℝ) 1, dist (p t) x < ε := by
  subst hR
  obtain ⟨W, hWR, ⟨w₀, hw₀⟩, hWs, hnet⟩ := exists_maximal_separated hRne hε
    fun W hWR hWs ↦ card_le_floor_div_add_one hγ hε hWR hWs
  obtain ⟨p, hp, hclose, hcov⟩ := exists_approx_curve_of_net hRc hε hWR hw₀ hnet
  refine ⟨p, hp.weaken (mul_le_mul le_rfl (Real.toNNReal_le_toNNReal ?_) zero_le zero_le),
    hclose, hcov⟩
  linarith [card_sub_one_mul_le_toReal_eVariationOn hγ hε.le hWR hWs]

end Normed

end LipschitzCurve

section Main

open LipschitzCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- A compact, preconnected, nonempty subset `R` of a finite-dimensional real normed space `E`
which is the image of a set `s ⊆ ℝ` under a map `γ` of bounded variation (no continuity assumed) is
the image of `[0, 1]` under a Lipschitz map, with constant `C · 4V`, where `V` is the variation of
`γ` on `s` and `C = lipschitzExtensionConstant E` depends only on `E`. -/
theorem BoundedVariationOn.exists_lipschitzWith_image_Icc_eq {γ : ℝ → E} {s : Set ℝ}
    (hγ : BoundedVariationOn γ s) {R : Set E} (hRk : IsCompact R) (hRc : IsPreconnected R)
    (hRne : R.Nonempty) (hR : γ '' s = R) :
    ∃ p : ℝ → E, LipschitzWith
        (lipschitzExtensionConstant E * Real.toNNReal (4 * (eVariationOn γ s).toReal)) p ∧
      p '' Icc 0 1 = R := by
  choose p hp hclose hcov using fun m : ℕ ↦
    exists_approx_curve hRc hRne hγ hR (by positivity : (0 : ℝ) < 1 / ((m : ℝ) + 1))
  have h1 : Tendsto (fun n : ℕ ↦ 1 / ((n : ℝ) + 1)) atTop (𝓝 0) :=
    tendsto_one_div_add_atTop_nhds_zero_nat
  have hε : Tendsto (fun m : ℕ ↦ (lipschitzExtensionConstant E : ℝ) * (2 * (1 / ((m : ℝ) + 1))))
      atTop (𝓝 0) := by
    simpa using (h1.const_mul 2).const_mul (lipschitzExtensionConstant E : ℝ)
  obtain ⟨B, hB⟩ := hε.bddAbove_range
  obtain ⟨-, -, q, hq, hqR, -⟩ := exists_subseq_tendsto_lipschitzWith_image_Icc_eq
    hRk.cthickening hRk.isClosed hp (fun m t ht ↦ by
      obtain ⟨y, hy, hd⟩ := hclose m t ht
      exact mem_cthickening_of_dist_le _ y B R hy (hd.trans (hB (mem_range_self m))))
    hε h1 hclose fun m x hx ↦ (hcov m x hx).imp fun _ h ↦ ⟨h.1, h.2.le⟩
  exact ⟨q, hq, hqR⟩


/-- In a finite-dimensional real normed space, a set which is the image of `[0, 1]` both under a
map continuous on `[0, 1]` and under a map of bounded variation on `[0, 1]` is the image of `[0, 1]`
under a map which is both (even Lipschitz). -/
theorem exists_continuousOn_boundedVariationOn_image_Icc_eq {R : Set E}
    (h₁ : ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R)
    (h₂ : ∃ γ : ℝ → E, BoundedVariationOn γ (Icc 0 1) ∧ γ '' Icc 0 1 = R) :
    ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = R := by
  obtain ⟨γ₁, hc, hR₁⟩ := h₁
  obtain ⟨γ₂, hbv, hR₂⟩ := h₂
  have hk : IsCompact R := hR₁ ▸ isCompact_Icc.image_of_continuousOn hc
  have hconn : IsPreconnected R := hR₁ ▸ isPreconnected_Icc.image _ hc
  have hne : R.Nonempty := hR₁ ▸ (nonempty_Icc.2 zero_le_one).image _
  obtain ⟨p, hp, himg⟩ := hbv.exists_lipschitzWith_image_Icc_eq hk hconn hne hR₂
  refine ⟨p, hp.continuous.continuousOn, ?_, himg⟩
  simpa using hp.locallyBoundedVariationOn univ 0 1 trivial trivial

end Main
