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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Generic
public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Split
public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.MeasureTheory.Measure.Real
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# Approximate cuts

For a finite measure `m` without atoms on `Fin n → ℝ` and a box `B = [lo, hi]` whose boundary is
`m`-null, every intermediate mass `α` is realised up to any `ζ > 0` by the region `{x i ≤ φ x}` of a
splitting homeomorphism (`SplitData`) that is the identity off the open box and whose graph is
`m`-null. The graph function is `φ = c + κ (t - v ⬝ᵥ x - c)`: `κ` is a cut-off equal to `1` away
from the faces `x j = lo j, hi j` (`j ≠ i`) and `0` on them, and the hyperplane `x i + v ⬝ᵥ x = t`
is in a generic direction, so the mass below it depends continuously on `t`. The strips of width
`1 / (k + 1)` along the faces have small mass for large `k` (`eventually_strip_small`), since the
masses of thickened null sets tend to `0` (`tendsto_measureReal_inter_le_add_one_div`,
`tendsto_measureReal_inter_sub_one_div_le`).

The generic direction (`exists_generic`) is a point `w` near `Pi.single i 1` with null level sets,
divided by `w i`: coordinates of points of a ball are close to those of the center
(`abs_sub_lt_of_mem_ball`), dividing by `w i > 1 / 2` at most doubles them
(`abs_div_le_two_mul_of_half_lt`), and the level sets stay null
(`measure_add_dotProduct_eq_eq_zero`).

The proof of `exists_cut` assembles the following steps: choosing the error budget
(`exists_pos_le_four_mul_le`), a width whose strips and collar are light
(`exists_strip_collar_lt`), a generic direction that is small on the box
(`exists_generic_abs_dotProduct_le`), the sweep of hyperplanes hitting the target mass
(`exists_mem_Icc_measureReal_inter_add_dotProduct_le_eq`, from continuity of the mass below the
hyperplanes `continuous_measureReal_inter_le` and the bounds at the ends of the sweep
`measureReal_inter_add_dotProduct_le_le`, `measureReal_le_add_add_of_abs_dotProduct_le`), a nearby
level with a null graph (`exists_mem_Ioo_measure_cutGraph_eq_zero`), levels of the graph inside the
box (`sub_dotProduct_mem_Ioo_of_kappa_pos`) and the mass below the graph
(`measureReal_le_cutFun_mem_Icc`, `abs_measureReal_le_cutFun_sub_le`).
-/

@[expose] public section

open MeasureTheory Measure Function Filter Topology Set

namespace OxtobyUlam

/-! ### Continuity of a distribution function without atoms -/

/-- The distribution function `t ↦ ρ.real {x | L x ≤ t}` of a finite measure is right
continuous. -/
theorem continuousWithinAt_measureReal_le_Ici {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {L : X → ℝ} (hL : Measurable L) (t : ℝ) :
    ContinuousWithinAt (fun t ↦ ρ.real {x | L x ≤ t}) (Ici t) t := by
  have hT := tendsto_measure_biInter_gt (μ := ρ) (s := fun r ↦ {x | L x ≤ r}) (a := t)
    (fun r _ ↦ (measurableSet_le hL measurable_const).nullMeasurableSet)
    (fun i j _ hij x (hx : L x ≤ i) ↦ hx.trans hij) ⟨t + 1, by linarith, measure_ne_top _ _⟩
  have hinter : ⋂ r > t, {x | L x ≤ r} = {x | L x ≤ t} := by
    ext x
    simp only [mem_iInter, mem_ofPred_eq]
    exact ⟨fun h ↦ le_of_forall_gt_imp_ge_of_dense h, fun h r hr ↦ h.trans hr.le⟩
  rw [hinter] at hT
  exact continuousWithinAt_Ioi_iff_Ici.1 ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp hT)

/-- Without atoms of `L`, the masses of `{L ≤ t}` and `{-L ≤ -t}` add up to the total mass. -/
theorem measureReal_le_eq_sub_measureReal_neg_le {X : Type*} [MeasurableSpace X]
    (ρ : Measure X) [IsFiniteMeasure ρ] {L : X → ℝ} (hL : Measurable L) {t : ℝ}
    (h0 : ρ {x | L x = t} = 0) :
    ρ.real {x | L x ≤ t} = ρ.real univ - ρ.real {x | -L x ≤ -t} := by
  have hu : {x | L x ≤ t} ∪ {x | -L x ≤ -t} = univ := by
    ext x
    simp [le_total]
  have hi : {x | L x ≤ t} ∩ {x | -L x ≤ -t} = {x | L x = t} := by
    ext x
    simp [le_antisymm_iff]
  have := measureReal_union_add_inter (μ := ρ) (s := {x | L x ≤ t})
    (measurableSet_le hL.neg measurable_const : MeasurableSet {x | -L x ≤ -t})
  rw [hu, hi, measureReal_def ρ {x | L x = t}, h0, ENNReal.toReal_zero] at this
  linarith

/-- For a finite measure under which `L` has no atoms, the distribution function
`t ↦ ρ.real {x | L x ≤ t}` is continuous: right continuity is general, and left continuity follows
by applying it to `-L`. -/
theorem continuous_measureReal_le {X : Type*} [MeasurableSpace X] (ρ : Measure X)
    [IsFiniteMeasure ρ] {L : X → ℝ} (hL : Measurable L) (h0 : ∀ t, ρ {x | L x = t} = 0) :
    Continuous fun t ↦ ρ.real {x | L x ≤ t} := by
  refine continuous_iff_continuousAt.2 fun t ↦ continuousAt_iff_continuous_left_right.2
    ⟨?_, continuousWithinAt_measureReal_le_Ici ρ hL t⟩
  have hg : ContinuousWithinAt (fun s ↦ ρ.real {x | -L x ≤ -s}) (Iic t) t :=
    (continuousWithinAt_measureReal_le_Ici ρ hL.neg (-t)).comp continuous_neg.continuousWithinAt
      fun _ hs ↦ mem_Ici.2 (neg_le_neg hs)
  rw [show (fun t ↦ ρ.real {x | L x ≤ t}) = fun s ↦ ρ.real univ - ρ.real {x | -L x ≤ -s} from
    funext fun s ↦ measureReal_le_eq_sub_measureReal_neg_le ρ hL (h0 s)]
  exact continuousWithinAt_const.sub hg

/-- If `L` has no atoms under a finite measure `m`, then for every set `S` the function
`t ↦ m.real (S ∩ {x | L x ≤ t})` is continuous. -/
theorem continuous_measureReal_inter_le {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] (S : Set X) {L : X → ℝ} (hL : Measurable L)
    (h0 : ∀ t, m {x | L x = t} = 0) : Continuous fun t ↦ m.real (S ∩ {x | L x ≤ t}) := by
  refine (continuous_measureReal_le (m.restrict S) hL fun t ↦
    nonpos_iff_eq_zero.1 ((restrict_apply_le _ _).trans (h0 t).le)).congr fun t ↦ ?_
  rw [measureReal_restrict_apply (measurableSet_le hL measurable_const), inter_comm]

/-! ### The cut-off `κ` -/

/-- Clamp to `[0, 1]`. -/
noncomputable def clamp01 (u : ℝ) : ℝ := max 0 (min 1 u)

theorem clamp01_nonneg (u : ℝ) : 0 ≤ clamp01 u := le_max_left _ _

theorem clamp01_le_one (u : ℝ) : clamp01 u ≤ 1 := max_le zero_le_one (min_le_left _ _)

theorem clamp01_of_nonpos {u : ℝ} (hu : u ≤ 0) : clamp01 u = 0 :=
  max_eq_left ((min_le_right _ _).trans hu)

theorem clamp01_of_one_le {u : ℝ} (hu : 1 ≤ u) : clamp01 u = 1 := by
  simp [clamp01, min_eq_left hu]

theorem continuous_clamp01 : Continuous clamp01 :=
  continuous_const.max (continuous_const.min continuous_id)

variable {n : ℕ}

/-- The cut-off: `1` when every coordinate `j ≠ i` is at distance at least `δ` from `lo j` and
`hi j`, `0` when some coordinate `j ≠ i` is outside `(lo j, hi j)`. -/
noncomputable def kappa (i : Fin n) (lo hi : Fin n → ℝ) (δ : ℝ) (x : Fin n → ℝ) : ℝ :=
  ∏ j ∈ Finset.univ.erase i, clamp01 (min ((x j - lo j) / δ) ((hi j - x j) / δ))

section Kappa

variable (i : Fin n) (lo hi : Fin n → ℝ) (δ : ℝ)

theorem continuous_kappa : Continuous (kappa i lo hi δ) := by
  unfold kappa
  refine continuous_finsetProd _ fun j _ ↦ continuous_clamp01.comp ?_
  exact (((continuous_apply j).sub continuous_const).div_const _).min
    ((continuous_const.sub (continuous_apply j)).div_const _)

theorem kappa_update (x : Fin n → ℝ) (s : ℝ) :
    kappa i lo hi δ (update x i s) = kappa i lo hi δ x := by
  unfold kappa
  refine Finset.prod_congr rfl fun j hj ↦ ?_
  rw [update_of_ne (Finset.ne_of_mem_erase hj)]

theorem kappa_nonneg (x : Fin n → ℝ) : 0 ≤ kappa i lo hi δ x :=
  Finset.prod_nonneg fun _ _ ↦ clamp01_nonneg _

theorem kappa_le_one (x : Fin n → ℝ) : kappa i lo hi δ x ≤ 1 :=
  Finset.prod_le_one (fun _ _ ↦ clamp01_nonneg _) fun _ _ ↦ clamp01_le_one _

variable {i lo hi δ}

theorem kappa_eq_zero {x : Fin n → ℝ} (hδ : 0 < δ) {j : Fin n} (hj : j ≠ i)
    (hx : x j ≤ lo j ∨ hi j ≤ x j) : kappa i lo hi δ x = 0 := by
  unfold kappa
  refine Finset.prod_eq_zero (Finset.mem_erase.2 ⟨hj, Finset.mem_univ _⟩) (clamp01_of_nonpos ?_)
  rcases hx with hx | hx
  · exact (min_le_left _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)
  · exact (min_le_right _ _).trans (div_nonpos_of_nonpos_of_nonneg (by linarith) hδ.le)

theorem mem_of_kappa_pos {x : Fin n → ℝ} (hδ : 0 < δ) (hx : 0 < kappa i lo hi δ x) {j : Fin n}
    (hj : j ≠ i) : lo j < x j ∧ x j < hi j := by
  by_contra h
  rw [not_and_or, not_lt, not_lt] at h
  exact hx.ne' (kappa_eq_zero hδ hj h)

theorem kappa_eq_one {x : Fin n → ℝ} (hδ : 0 < δ)
    (hx : ∀ j, j ≠ i → lo j + δ ≤ x j ∧ x j ≤ hi j - δ) : kappa i lo hi δ x = 1 := by
  unfold kappa
  refine Finset.prod_eq_one fun j hj ↦ clamp01_of_one_le ?_
  obtain ⟨h1, h2⟩ := hx j (Finset.ne_of_mem_erase hj)
  refine le_min ?_ ?_ <;> rw [le_div_iff₀ hδ] <;> linarith

theorem exists_near_face_of_kappa_lt_one {x : Fin n → ℝ} (hδ : 0 < δ)
    (hx : kappa i lo hi δ x < 1) : ∃ j, j ≠ i ∧ (x j < lo j + δ ∨ hi j - δ < x j) := by
  by_contra h
  push Not at h
  exact hx.ne (kappa_eq_one hδ fun j hj ↦ ⟨by linarith [(h j hj).1], by linarith [(h j hj).2]⟩)

end Kappa

/-! ### A generic direction with prescribed `i`-th coordinate -/

/-- Every open ball of `Fin n → ℝ` contains a direction `w` all of whose level sets
`{x | w ⬝ᵥ x = t}` are `m`-null. -/
theorem exists_mem_ball_forall_measure_dotProduct_eq_zero (m : Measure (Fin n → ℝ))
    [IsFiniteMeasure m] [NullSingletonClass m] (c : Fin n → ℝ) {r : ℝ} (hr : 0 < r) :
    ∃ w ∈ Metric.ball c r, ∀ t : ℝ, m {x | w ⬝ᵥ x = t} = 0 := by
  by_contra h
  push Not at h
  refine (Metric.measure_ball_pos volume c hr).ne' (measure_mono_null (fun w hw ↦ ?_)
    (ae_iff.1 (ae_hyperplane_null m)))
  obtain ⟨t, ht⟩ := h w hw
  exact fun hall ↦ ht (hall t)

/-- Dividing `w` by its `i`-th coordinate: `w ⬝ᵥ x = w i * (x i + v ⬝ᵥ x)`, where `v` is `w / w i`
with the `i`-th coordinate set to `0`. -/
theorem dotProduct_eq_mul_add_dotProduct {w : Fin n → ℝ} {i : Fin n}
    (hwi : w i ≠ 0) (x : Fin n → ℝ) :
    w ⬝ᵥ x = w i * (x i + (fun j ↦ if j = i then 0 else w j / w i) ⬝ᵥ x) := by
  have hw : w = w i • (Pi.single i 1 + fun j ↦ if j = i then 0 else w j / w i) := by
    ext j
    by_cases hj : j = i
    · subst hj; simp
    · simp [hj, mul_div_cancel₀ _ hwi]
  conv_lhs => rw [hw]
  rw [smul_dotProduct, add_dotProduct, single_one_dotProduct, smul_eq_mul]

/-- The coordinates of a point of a ball in `ι → ℝ` (sup distance) are close to those of the
center. -/
theorem abs_sub_lt_of_mem_ball {ι : Type*} [Fintype ι] {w c : ι → ℝ} {r : ℝ}
    (h : w ∈ Metric.ball c r) (j : ι) : |w j - c j| < r := by
  simpa [Real.dist_eq] using (dist_le_pi_dist w c j).trans_lt (Metric.mem_ball.1 h)

/-- Dividing by a number greater than `1 / 2` at most doubles an absolute value. -/
theorem abs_div_le_two_mul_of_half_lt {a b s : ℝ} (hb : 1 / 2 < b) (ha : |a| ≤ s) :
    |a / b| ≤ 2 * s := by
  rw [abs_div, abs_of_pos (by linarith : (0 : ℝ) < b), div_le_iff₀ (by linarith)]
  nlinarith [abs_nonneg a]

/-- If all level sets of `x ↦ w ⬝ᵥ x` are `m`-null and `w i ≠ 0`, then so are all level sets of
`x ↦ x i + v ⬝ᵥ x`, where `v` is `w / w i` with the `i`-th coordinate set to `0`. -/
theorem measure_add_dotProduct_eq_eq_zero {m : Measure (Fin n → ℝ)} {w : Fin n → ℝ} {i : Fin n}
    (hwi : w i ≠ 0) (hw : ∀ t, m {x | w ⬝ᵥ x = t} = 0) (t : ℝ) :
    m {x | x i + (fun j ↦ if j = i then 0 else w j / w i) ⬝ᵥ x = t} = 0 := by
  convert hw (w i * t) using 2
  ext x
  show _ ↔ w ⬝ᵥ x = w i * t
  rw [dotProduct_eq_mul_add_dotProduct hwi, (mul_right_injective₀ hwi).eq_iff]
  exact Iff.rfl

/-- A small generic perturbation: `v i = 0`, `|v j| ≤ r`, and every hyperplane
`{x i + v ⬝ᵥ x = t}` is `m`-null. -/
theorem exists_generic (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] [NullSingletonClass m]
    (i : Fin n) {r : ℝ} (hr : 0 < r) :
    ∃ v : Fin n → ℝ, v i = 0 ∧ (∀ j, |v j| ≤ r) ∧ ∀ t, m {x | x i + v ⬝ᵥ x = t} = 0 := by
  set r' := min (1 / 2) (r / 4) with hr'
  have hr'0 : 0 < r' := lt_min (by norm_num) (by positivity)
  obtain ⟨w, hwb, hw⟩ := exists_mem_ball_forall_measure_dotProduct_eq_zero m (Pi.single i 1) hr'0
  have hwi : 1 / 2 < w i := by
    have := abs_sub_lt_of_mem_ball hwb i
    rw [Pi.single_eq_same, abs_lt] at this
    linarith [min_le_left (1 / 2 : ℝ) (r / 4)]
  refine ⟨fun j ↦ if j = i then 0 else w j / w i, by simp, fun j ↦ ?_,
    measure_add_dotProduct_eq_eq_zero (by linarith) hw⟩
  by_cases hj : j = i
  · simp [hj, hr.le]
  · have h1 := abs_sub_lt_of_mem_ball hwb j
    rw [Pi.single_eq_of_ne hj, sub_zero] at h1
    simp only [hj, if_false]
    refine (abs_div_le_two_mul_of_half_lt hwi h1.le).trans ?_
    linarith [min_le_right (1 / 2 : ℝ) (r / 4)]

theorem kappa_pos {i : Fin n} {lo hi : Fin n → ℝ} {δ : ℝ} (hδ : 0 < δ) {x : Fin n → ℝ}
    (hx : ∀ j, j ≠ i → lo j < x j ∧ x j < hi j) : 0 < kappa i lo hi δ x := by
  unfold kappa
  refine Finset.prod_pos fun j hj ↦ ?_
  obtain ⟨h1, h2⟩ := hx j (Finset.ne_of_mem_erase hj)
  have : 0 < min ((x j - lo j) / δ) ((hi j - x j) / δ) :=
    lt_min (div_pos (by linarith) hδ) (div_pos (by linarith) hδ)
  unfold clamp01
  exact lt_max_of_lt_right (lt_min one_pos this)

theorem dotProduct_update_of_eq_zero {v : Fin n → ℝ} {i : Fin n} (hv : v i = 0)
    (x : Fin n → ℝ) (s : ℝ) : v ⬝ᵥ update x i s = v ⬝ᵥ x := by
  simp only [dotProduct]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  by_cases hj : j = i
  · subst hj; simp [hv]
  · rw [update_of_ne hj]

/-! ### Thin strips along the faces -/

theorem tendsto_measureReal_of_antitone {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] {A : ℕ → Set X} (hA : ∀ k, MeasurableSet (A k)) (hmono : Antitone A)
    (h0 : m (⋂ k, A k) = 0) : Tendsto (fun k ↦ m.real (A k)) atTop (𝓝 0) := by
  have := (ENNReal.tendsto_toReal (measure_ne_top m (⋂ k, A k))).comp
    (tendsto_measure_iInter_atTop (μ := m) (fun k ↦ (hA k).nullMeasurableSet) hmono
      ⟨0, measure_ne_top _ _⟩)
  rw [h0] at this
  exact this

theorem le_of_forall_le_add_one_div {u w : ℝ} (h : ∀ k : ℕ, u ≤ w + 1 / (k + 1)) : u ≤ w := by
  by_contra hu
  obtain ⟨k, hk⟩ := exists_nat_one_div_lt (sub_pos.2 (not_le.1 hu))
  linarith [h k]

theorem one_div_succ_antitone : Antitone fun k : ℕ ↦ (1 : ℝ) / (k + 1) := fun k l hkl ↦
  one_div_le_one_div_of_le (by positivity) (by exact_mod_cast Nat.add_le_add_right hkl 1)

/-- If `s ∩ {f ≤ c}` is null for a finite measure, then the masses of the thickened sets
`s ∩ {f ≤ c + 1 / (k + 1)}` tend to `0`. -/
theorem tendsto_measureReal_inter_le_add_one_div {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] {s : Set X} (hs : MeasurableSet s) {f : X → ℝ} (hf : Measurable f)
    {c : ℝ} (h0 : m (s ∩ {x | f x ≤ c}) = 0) :
    Tendsto (fun k : ℕ ↦ m.real (s ∩ {x | f x ≤ c + 1 / (k + 1)})) atTop (𝓝 0) := by
  refine tendsto_measureReal_of_antitone m
    (fun k ↦ hs.inter (measurableSet_le hf measurable_const)) ?_ ?_
  · intro k l hkl x ⟨hx, (hxj : f x ≤ c + 1 / (l + 1))⟩
    exact ⟨hx, show f x ≤ c + 1 / (k + 1) by linarith [one_div_succ_antitone hkl]⟩
  · refine measure_mono_null (fun x hx ↦ ?_) h0
    simp only [mem_iInter] at hx
    exact ⟨(hx 0).1, le_of_forall_le_add_one_div fun k ↦ (hx k).2⟩

/-- If `s ∩ {c ≤ f}` is null for a finite measure, then the masses of the thickened sets
`s ∩ {c - 1 / (k + 1) ≤ f}` tend to `0`. -/
theorem tendsto_measureReal_inter_sub_one_div_le {X : Type*} [MeasurableSpace X] (m : Measure X)
    [IsFiniteMeasure m] {s : Set X} (hs : MeasurableSet s) {f : X → ℝ} (hf : Measurable f)
    {c : ℝ} (h0 : m (s ∩ {x | c ≤ f x}) = 0) :
    Tendsto (fun k : ℕ ↦ m.real (s ∩ {x | c - 1 / (k + 1) ≤ f x})) atTop (𝓝 0) := by
  have h := tendsto_measureReal_inter_le_add_one_div m hs hf.neg (f := fun x ↦ -f x) (c := -c)
    (by simpa only [neg_le_neg_iff] using h0)
  refine h.congr fun k ↦ ?_
  congr 2
  ext x
  exact ⟨fun h ↦ show c - 1 / (k + 1) ≤ f x by linarith [show -f x ≤ -c + 1 / (k + 1) from h],
    fun h ↦ show -f x ≤ -c + 1 / (k + 1) by linarith [show c - 1 / (k + 1) ≤ f x from h]⟩

/-- Thin strips along the faces of a box with null boundary have small measure. -/
theorem eventually_strip_small (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] {lo hi : Fin n → ℝ}
    (hbd : m (Icc lo hi \ Set.pi univ fun j ↦ Ioo (lo j) (hi j)) = 0) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ k : ℕ in atTop, ∀ j, m.real (Icc lo hi ∩ {x | x j ≤ lo j + 1 / (k + 1)}) < ε ∧
      m.real (Icc lo hi ∩ {x | hi j - 1 / (k + 1) ≤ x j}) < ε := by
  refine eventually_all.2 fun j ↦ ?_
  have h1 : m (Icc lo hi ∩ {x | x j ≤ lo j}) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hbd
    exact ⟨hx.1, fun hpi ↦ (hpi j (mem_univ j)).1.not_ge hx.2⟩
  have h2 : m (Icc lo hi ∩ {x | hi j ≤ x j}) = 0 := by
    refine measure_mono_null (fun x hx ↦ ?_) hbd
    exact ⟨hx.1, fun hpi ↦ (hpi j (mem_univ j)).2.not_ge hx.2⟩
  exact ((tendsto_measureReal_inter_le_add_one_div m measurableSet_Icc (measurable_pi_apply j)
    h1).eventually (gt_mem_nhds hε)).and ((tendsto_measureReal_inter_sub_one_div_le m
    measurableSet_Icc (measurable_pi_apply j) h2).eventually (gt_mem_nhds hε))

/-! ### Bounds for the generic direction -/

/-- If `v i = 0` and `|v j| ≤ r` for every `j`, then on the slab `lo j ≤ x j ≤ hi j` (`j ≠ i`) the
dot product `v ⬝ᵥ x` is at most `r * ∑ j, (|lo j| + |hi j|)` in absolute value. -/
theorem abs_dotProduct_le_of_forall_ne {v x lo hi : Fin n → ℝ} {i : Fin n} {r : ℝ}
    (hvi : v i = 0) (hv : ∀ j, |v j| ≤ r) (hx : ∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j) :
    |v ⬝ᵥ x| ≤ r * ∑ j, (|lo j| + |hi j|) := by
  have hr : 0 ≤ r := (abs_nonneg _).trans (hv i)
  unfold dotProduct
  rw [Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
  by_cases hj : j = i
  · subst hj
    simp only [hvi, zero_mul, abs_zero]
    positivity
  · rw [abs_mul]
    have hxj : |x j| ≤ |lo j| + |hi j| := by
      obtain ⟨h1, h2⟩ := hx j hj
      rw [abs_le]
      constructor <;> cases abs_cases (lo j) <;> cases abs_cases (hi j) <;> linarith
    exact mul_le_mul (hv j) hxj (abs_nonneg _) hr

/-- A generic direction `v` with `v i = 0`, whose dot product is at most `s` in absolute value on
the slab `lo j ≤ x j ≤ hi j` (`j ≠ i`), and such that every hyperplane `{x i + v ⬝ᵥ x = t}` is
`m`-null. -/
theorem exists_generic_abs_dotProduct_le (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    [NullSingletonClass m] (i : Fin n) (lo hi : Fin n → ℝ) {s : ℝ} (hs : 0 < s) :
    ∃ v : Fin n → ℝ, v i = 0 ∧
      (∀ x : Fin n → ℝ, (∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j) → |v ⬝ᵥ x| ≤ s) ∧
      ∀ t, m {x | x i + v ⬝ᵥ x = t} = 0 := by
  set K : ℝ := ∑ j, (|lo j| + |hi j|) with hK
  have hK0 : 0 ≤ K := Finset.sum_nonneg fun j _ ↦ by positivity
  obtain ⟨v, hvi, hvr, hvnull⟩ := exists_generic m i (r := s / (K + 1)) (by positivity)
  refine ⟨v, hvi, fun x hx ↦ (abs_dotProduct_le_of_forall_ne hvi hvr hx).trans ?_, hvnull⟩
  rw [← hK, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  nlinarith

/-- If `|v ⬝ᵥ x| ≤ s` on `T ⊆ S` and `t + s ≤ u`, then the part of `T` below the hyperplane
`x i + v ⬝ᵥ x = t` lies in the strip `S ∩ {x i ≤ u}`. -/
theorem measureReal_inter_add_dotProduct_le_le (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    {S T : Set (Fin n → ℝ)} (hTS : T ⊆ S) {i : Fin n} {v : Fin n → ℝ} {s t u : ℝ}
    (hv : ∀ x ∈ T, |v ⬝ᵥ x| ≤ s) (hu : t + s ≤ u) :
    m.real (T ∩ {x | x i + v ⬝ᵥ x ≤ t}) ≤ m.real (S ∩ {x | x i ≤ u}) := by
  refine measureReal_mono fun x ⟨hxT, (hx : x i + v ⬝ᵥ x ≤ t)⟩ ↦ ⟨hTS hxT, show x i ≤ u from ?_⟩
  have := abs_le.1 (hv x hxT)
  linarith

/-- If `|v ⬝ᵥ x| ≤ s` on `B`, `f ≤ 1` and `u ≤ t - s`, then `B` is covered by the part of
`{f = 1}` below the hyperplane `x i + v ⬝ᵥ x = t`, the collar `{f < 1}` and the strip
`{u ≤ x i}`. -/
theorem measureReal_le_add_add_of_abs_dotProduct_le (m : Measure (Fin n → ℝ))
    [IsFiniteMeasure m] {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, f x ≤ 1)
    {i : Fin n} {v : Fin n → ℝ} {s t u : ℝ} (hv : ∀ x ∈ B, |v ⬝ᵥ x| ≤ s) (hu : u ≤ t - s) :
    m.real B ≤ m.real (B ∩ {x | f x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) +
      m.real (B ∩ {x | f x < 1}) + m.real (B ∩ {x | u ≤ x i}) := by
  have hcover : B ⊆ (B ∩ {x | f x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) ∪ (B ∩ {x | f x < 1}) ∪
      (B ∩ {x | u ≤ x i}) := by
    intro x hxB
    rcases (hf x).lt_or_eq with h1 | h1
    · exact Or.inl (Or.inr ⟨hxB, h1⟩)
    by_cases h2 : x i + v ⬝ᵥ x ≤ t
    · exact Or.inl (Or.inl ⟨⟨hxB, h1⟩, h2⟩)
    · refine Or.inr ⟨hxB, show u ≤ x i from ?_⟩
      have := abs_le.1 (hv x hxB)
      linarith
  exact (measureReal_mono hcover).trans
    ((measureReal_union_le _ _).trans (add_le_add (measureReal_union_le _ _) le_rfl))

/-- **Sweep of hyperplanes.** Let `|v ⬝ᵥ x| ≤ s` on `B`, let the hyperplanes `x i + v ⬝ᵥ x = t`
be `m`-null and `f ≤ 1`. Every `β` between the mass of the strip `B ∩ {x i ≤ u}` (`a + s ≤ u`) and
the mass of `B` minus the collar `B ∩ {f < 1}` and the strip `B ∩ {u' ≤ x i}` (`u' ≤ b - s`) is
the mass of the part of `B ∩ {f = 1}` below the hyperplane `x i + v ⬝ᵥ x = t` for some
`t ∈ [a, b]`. -/
theorem exists_mem_Icc_measureReal_inter_add_dotProduct_le_eq (m : Measure (Fin n → ℝ))
    [IsFiniteMeasure m] {B : Set (Fin n → ℝ)} {f : (Fin n → ℝ) → ℝ} (hf : ∀ x, f x ≤ 1)
    {i : Fin n} {v : Fin n → ℝ} {s a b u u' β : ℝ} (hv : ∀ x ∈ B, |v ⬝ᵥ x| ≤ s)
    (hnull : ∀ t, m {x | x i + v ⬝ᵥ x = t} = 0) (hab : a ≤ b) (hu : a + s ≤ u)
    (hu' : u' ≤ b - s) (hlo : m.real (B ∩ {x | x i ≤ u}) ≤ β)
    (hhi : β ≤ m.real B - m.real (B ∩ {x | f x < 1}) - m.real (B ∩ {x | u' ≤ x i})) :
    ∃ t ∈ Icc a b, m.real (B ∩ {x | f x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) = β := by
  have hlo' := measureReal_inter_add_dotProduct_le_le m (inter_subset_left (t := {x | f x = 1}))
    (fun x hx ↦ hv x hx.1) (i := i) (t := a) hu
  have hhi' := measureReal_le_add_add_of_abs_dotProduct_le m hf hv (i := i) (t := b) hu'
  exact intermediate_value_Icc hab (continuous_measureReal_inter_le m _
    (by simp only [dotProduct]; fun_prop) hnull).continuousOn ⟨hlo'.trans hlo, by linarith⟩

/-- If `|v ⬝ᵥ x| ≤ s` on the slab `lo j ≤ x j ≤ hi j` (`j ≠ i`) and `lo i + s < t < hi i - s`,
then over the support of the cut-off the hyperplane levels `t - v ⬝ᵥ x` lie in `(lo i, hi i)`. -/
theorem sub_dotProduct_mem_Ioo_of_kappa_pos {i : Fin n} {lo hi : Fin n → ℝ} {δ : ℝ}
    (hδ : 0 < δ) {v : Fin n → ℝ} {s t : ℝ}
    (hv : ∀ x : Fin n → ℝ, (∀ j, j ≠ i → lo j ≤ x j ∧ x j ≤ hi j) → |v ⬝ᵥ x| ≤ s)
    (ht1 : lo i + s < t) (ht2 : t < hi i - s) (x : Fin n → ℝ) (hx : 0 < kappa i lo hi δ x) :
    t - v ⬝ᵥ x ∈ Ioo (lo i) (hi i) := by
  have := abs_le.1 (hv x fun j hj ↦ (mem_of_kappa_pos hδ hx hj).imp le_of_lt le_of_lt)
  constructor <;> linarith

/-- The collar `{κ < 1}` of a set `B` lies in the union of the `2n` strips of width `δ` along the
faces. -/
theorem measureReal_inter_kappa_lt_one_le (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    (B : Set (Fin n → ℝ)) (i : Fin n) (lo hi : Fin n → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    m.real (B ∩ {x | kappa i lo hi δ x < 1}) ≤
      ∑ j, (m.real (B ∩ {x | x j ≤ lo j + δ}) + m.real (B ∩ {x | hi j - δ ≤ x j})) := by
  calc m.real (B ∩ {x | kappa i lo hi δ x < 1})
      ≤ m.real (⋃ j, (B ∩ {x | x j ≤ lo j + δ}) ∪ (B ∩ {x | hi j - δ ≤ x j})) := by
        refine measureReal_mono (fun x ⟨hxB, (hx : kappa i lo hi δ x < 1)⟩ ↦ ?_)
        obtain ⟨j, -, hj⟩ := exists_near_face_of_kappa_lt_one hδ hx
        refine mem_iUnion.2 ⟨j, ?_⟩
        rcases hj with hj | hj
        · exact Or.inl ⟨hxB, show x j ≤ lo j + δ from hj.le⟩
        · exact Or.inr ⟨hxB, show hi j - δ ≤ x j from hj.le⟩
    _ ≤ ∑ j, m.real ((B ∩ {x | x j ≤ lo j + δ}) ∪ (B ∩ {x | hi j - δ ≤ x j})) :=
        measureReal_iUnion_fintype_le _
    _ ≤ _ := Finset.sum_le_sum fun j _ ↦ measureReal_union_le _ _

/-- In a box with null boundary there are arbitrarily small widths `δ > 0` for which all strips of
width `δ` along the faces, and the collar `{κ < 1}` of the cut-off, have mass less than `ε`. -/
theorem exists_strip_collar_lt (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    {lo hi : Fin n → ℝ} (hbd : m (Icc lo hi \ Set.pi univ fun j ↦ Ioo (lo j) (hi j)) = 0)
    (i : Fin n) {ε r : ℝ} (hε : 0 < ε) (hr : 0 < r) :
    ∃ δ, 0 < δ ∧ δ < r ∧ (∀ j, m.real (Icc lo hi ∩ {x | x j ≤ lo j + δ}) < ε ∧
      m.real (Icc lo hi ∩ {x | hi j - δ ≤ x j}) < ε) ∧
      m.real (Icc lo hi ∩ {x | kappa i lo hi δ x < 1}) < ε := by
  set ε0 := ε / (2 * n + 2) with hε0
  have hε00 : 0 < ε0 := by positivity
  have hε0ε : ε0 ≤ ε := div_le_self hε.le (by linarith)
  obtain ⟨k, hk, hkr⟩ := ((eventually_strip_small m hbd hε00).and
    ((tendsto_one_div_add_atTop_nhds_zero_nat).eventually (gt_mem_nhds hr))).exists
  refine ⟨1 / (k + 1), by positivity, hkr,
    fun j ↦ ⟨(hk j).1.trans_le hε0ε, (hk j).2.trans_le hε0ε⟩, ?_⟩
  refine (measureReal_inter_kappa_lt_one_le m _ i lo hi (by positivity)).trans_lt ?_
  calc ∑ j, (m.real (Icc lo hi ∩ {x | x j ≤ lo j + 1 / (k + 1)}) +
        m.real (Icc lo hi ∩ {x | hi j - 1 / (k + 1) ≤ x j}))
      ≤ ∑ j : Fin n, (ε0 + ε0) := Finset.sum_le_sum fun j _ ↦ add_le_add (hk j).1.le (hk j).2.le
    _ = 2 * n * ε0 := by simp; ring
    _ < ε := by
        rw [hε0, mul_div_assoc', div_lt_iff₀ (by positivity)]
        nlinarith

/-! ### Choosing a level with a null set -/

/-- Among pairwise disjoint measurable sets indexed by `ℝ`, every nonempty open set of indices
contains one whose set is null: an s-finite measure charges only countably many of them. -/
theorem exists_mem_measure_eq_zero_of_pairwise_disjoint {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SFinite m] {G : ℝ → Set X} (hGm : ∀ t, MeasurableSet (G t))
    (hGd : Pairwise (Disjoint on G)) {U : Set ℝ} (hU : IsOpen U) (hne : U.Nonempty) :
    ∃ t ∈ U, m (G t) = 0 := by
  obtain ⟨t, ht, htU⟩ :=
    ((Measure.countable_meas_pos_of_disjoint_iUnion (μ := m) hGm hGd).dense_compl ℝ).exists_mem_open
      hU hne
  exact ⟨t, htU, by simpa [not_lt] using ht⟩

/-- Among pairwise disjoint measurable sets `G t`, `t ∈ ℝ`, there is for `t₀ ∈ [a, b]` and `F`
continuous at `t₀` a level `t ∈ (a, b)` with `G t` null and `F t` within `ε` of `F t₀`. -/
theorem exists_mem_Ioo_measure_eq_zero_of_pairwise_disjoint {X : Type*} [MeasurableSpace X]
    (m : Measure X) [SFinite m] {G : ℝ → Set X} (hGm : ∀ t, MeasurableSet (G t))
    (hGd : Pairwise (Disjoint on G)) {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b)
    {F : ℝ → ℝ} (hF : ContinuousAt F t₀) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo a b, m (G t) = 0 ∧ |F t - F t₀| < ε := by
  obtain ⟨ρ, hρ, hρF⟩ := Metric.continuousAt_iff.1 hF ε hε
  have hne : (Metric.ball t₀ ρ ∩ Ioo a b).Nonempty := by
    have : t₀ ∈ closure (Ioo a b) := by rwa [closure_Ioo hab.ne]
    exact mem_closure_iff.1 this _ Metric.isOpen_ball (Metric.mem_ball_self hρ)
  obtain ⟨t, ⟨htρ, ht⟩, hG⟩ := exists_mem_measure_eq_zero_of_pairwise_disjoint m hGm hGd
    (Metric.isOpen_ball.inter isOpen_Ioo) hne
  exact ⟨t, ht, hG, by simpa [Real.dist_eq] using hρF htρ⟩

/-! ### The graph of an approximate cut -/

/-- The graph function of an approximate cut, `c + κ x * (t - v ⬝ᵥ x - c)`: equal to `c` where the
cut-off `κ` vanishes and to the hyperplane level `t - v ⬝ᵥ x` where `κ = 1`. -/
noncomputable def cutFun (i : Fin n) (lo hi : Fin n → ℝ) (δ : ℝ) (v : Fin n → ℝ) (c t : ℝ)
    (x : Fin n → ℝ) : ℝ :=
  c + kappa i lo hi δ x * (t - v ⬝ᵥ x - c)

section CutFun

variable {i : Fin n} {lo hi : Fin n → ℝ} {δ : ℝ} {v : Fin n → ℝ} {c t : ℝ}

theorem continuous_cutFun : Continuous (cutFun i lo hi δ v c t) := by
  unfold cutFun
  simp only [dotProduct]
  exact continuous_const.add ((continuous_kappa i lo hi δ).mul (by fun_prop))

theorem cutFun_update (hvi : v i = 0) (x : Fin n → ℝ) (s : ℝ) :
    cutFun i lo hi δ v c t (update x i s) = cutFun i lo hi δ v c t x := by
  simp only [cutFun, kappa_update, dotProduct_update_of_eq_zero hvi]

theorem cutFun_of_kappa_eq_zero {x : Fin n → ℝ} (hx : kappa i lo hi δ x = 0) :
    cutFun i lo hi δ v c t x = c := by
  rw [cutFun, hx, zero_mul, add_zero]

theorem cutFun_of_kappa_eq_one {x : Fin n → ℝ} (hx : kappa i lo hi δ x = 1) :
    cutFun i lo hi δ v c t x = t - v ⬝ᵥ x := by
  rw [cutFun, hx, one_mul]
  ring

/-- The graph lies strictly between `a` and `b` as soon as `c` and the hyperplane levels over the
support of the cut-off do. -/
theorem cutFun_mem_Ioo {a b : ℝ} (hc : c ∈ Ioo a b)
    (h : ∀ x, 0 < kappa i lo hi δ x → t - v ⬝ᵥ x ∈ Ioo a b) (x : Fin n → ℝ) :
    cutFun i lo hi δ v c t x ∈ Ioo a b := by
  rcases (kappa_nonneg i lo hi δ x).eq_or_lt with h0 | hpos
  · rwa [cutFun_of_kappa_eq_zero h0.symm]
  obtain ⟨h1, h2⟩ := h x hpos
  have hle := kappa_le_one i lo hi δ x
  obtain ⟨hc1, hc2⟩ := hc
  unfold cutFun
  constructor <;> nlinarith

theorem measurableSet_cutGraph {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) (t : ℝ) :
    MeasurableSet (B ∩ {x | 0 < kappa i lo hi δ x ∧ x i = cutFun i lo hi δ v c t x}) :=
  hB.inter ((measurableSet_lt measurable_const (continuous_kappa i lo hi δ).measurable).inter
    (measurableSet_eq_fun (measurable_pi_apply i) continuous_cutFun.measurable))

/-- Over the support of the cut-off, the graphs for different levels `t` are disjoint. -/
theorem pairwise_disjoint_cutGraph (B : Set (Fin n → ℝ)) :
    Pairwise (Disjoint on fun t ↦
      B ∩ {x | 0 < kappa i lo hi δ x ∧ x i = cutFun i lo hi δ v c t x}) := by
  intro s t hst
  refine Set.disjoint_left.2 fun x hxs hxt ↦ hst ?_
  obtain ⟨-, hκ, hs⟩ := hxs
  obtain ⟨-, -, ht⟩ := hxt
  have : kappa i lo hi δ x * (s - v ⬝ᵥ x - c) = kappa i lo hi δ x * (t - v ⬝ᵥ x - c) := by
    simp only [cutFun] at hs ht
    linarith
  have := mul_left_cancel₀ hκ.ne' this
  linarith

/-- Off the support of the cut-off, a point of `B` is outside the open box. -/
theorem inter_eq_cutFun_subset (hδ : 0 < δ) (B : Set (Fin n → ℝ)) :
    B ∩ {x | x i = cutFun i lo hi δ v c t x} ⊆
      (B ∩ {x | 0 < kappa i lo hi δ x ∧ x i = cutFun i lo hi δ v c t x}) ∪
        (B \ Set.pi univ fun j ↦ Ioo (lo j) (hi j)) := by
  rintro x ⟨hxB, hx⟩
  by_cases hκx : 0 < kappa i lo hi δ x
  · exact Or.inl ⟨hxB, hκx, hx⟩
  · exact Or.inr ⟨hxB, fun hpi ↦ hκx (kappa_pos hδ fun j _ ↦ hpi j (mem_univ j))⟩

/-- Where the cut-off is `1`, the region below the graph contains the half-space
`x i + v ⬝ᵥ x ≤ t`. -/
theorem measureReal_le_measureReal_le_cutFun (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    (B : Set (Fin n → ℝ)) :
    m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) ≤
      m.real (B ∩ {x | x i ≤ cutFun i lo hi δ v c t x}) := by
  refine measureReal_mono fun x ⟨⟨hxB, hκ1⟩, hx⟩ ↦ ⟨hxB, ?_⟩
  change kappa i lo hi δ x = 1 at hκ1
  change x i + v ⬝ᵥ x ≤ t at hx
  show x i ≤ cutFun i lo hi δ v c t x
  rw [cutFun_of_kappa_eq_one hκ1]
  linarith

/-- The region below the graph differs from the half-space `x i + v ⬝ᵥ x ≤ t` only on the collar
`{κ < 1}`. -/
theorem measureReal_le_cutFun_le (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    (B : Set (Fin n → ℝ)) :
    m.real (B ∩ {x | x i ≤ cutFun i lo hi δ v c t x}) ≤
      m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) +
        m.real (B ∩ {x | kappa i lo hi δ x < 1}) := by
  refine le_trans (measureReal_mono (s₂ := (B ∩ {x | kappa i lo hi δ x = 1} ∩
    {x | x i + v ⬝ᵥ x ≤ t}) ∪ (B ∩ {x | kappa i lo hi δ x < 1})) ?_) (measureReal_union_le _ _)
  rintro x ⟨hxB, hx⟩
  change x i ≤ cutFun i lo hi δ v c t x at hx
  rcases (kappa_le_one i lo hi δ x).lt_or_eq with h1 | h1
  · exact Or.inr ⟨hxB, h1⟩
  · refine Or.inl ⟨⟨hxB, h1⟩, show x i + v ⬝ᵥ x ≤ t from ?_⟩
    rw [cutFun_of_kappa_eq_one h1] at hx
    linarith

/-- The mass below the graph lies between the mass of the half-space `x i + v ⬝ᵥ x ≤ t` over
`{κ = 1}` and that mass plus the mass of the collar `{κ < 1}`. -/
theorem measureReal_le_cutFun_mem_Icc (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    (B : Set (Fin n → ℝ)) :
    m.real (B ∩ {x | x i ≤ cutFun i lo hi δ v c t x}) ∈
      Icc (m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}))
        (m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) +
          m.real (B ∩ {x | kappa i lo hi δ x < 1})) :=
  ⟨measureReal_le_measureReal_le_cutFun m B, measureReal_le_cutFun_le m B⟩

/-- The mass below the graph differs from `α` by at most the distance from `α` of the mass of the
half-space `x i + v ⬝ᵥ x ≤ t` over `{κ = 1}` plus the mass of the collar `{κ < 1}`. -/
theorem abs_measureReal_le_cutFun_sub_le (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    (B : Set (Fin n → ℝ)) (α : ℝ) :
    |m.real (B ∩ {x | x i ≤ cutFun i lo hi δ v c t x}) - α| ≤
      |m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) - α| +
        m.real (B ∩ {x | kappa i lo hi δ x < 1}) := by
  obtain ⟨h1, h2⟩ := measureReal_le_cutFun_mem_Icc (c := c) (t := t) m B
  have h0 := measureReal_nonneg (μ := m) (s := B ∩ {x | kappa i lo hi δ x < 1})
  set F := m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t})
  exact abs_le.2 ⟨by linarith [neg_abs_le (F - α)], by linarith [le_abs_self (F - α)]⟩

/-- **Perturbing the level.** Near a level `t₀ ∈ [a, b]` there is a level `t ∈ (a, b)` whose
graph over the support of the cut-off is null and for which the mass of the part of
`B ∩ {κ = 1}` below the hyperplane `x i + v ⬝ᵥ x = t` is within `ε` of that for `t₀`. -/
theorem exists_mem_Ioo_measure_cutGraph_eq_zero (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    {B : Set (Fin n → ℝ)} (hB : MeasurableSet B) (hv : ∀ t, m {x | x i + v ⬝ᵥ x = t} = 0)
    {a b t₀ : ℝ} (hab : a < b) (ht₀ : t₀ ∈ Icc a b) {ε : ℝ} (hε : 0 < ε) :
    ∃ t ∈ Ioo a b, m (B ∩ {x | 0 < kappa i lo hi δ x ∧ x i = cutFun i lo hi δ v c t x}) = 0 ∧
      |m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t}) -
        m.real (B ∩ {x | kappa i lo hi δ x = 1} ∩ {x | x i + v ⬝ᵥ x ≤ t₀})| < ε :=
  exists_mem_Ioo_measure_eq_zero_of_pairwise_disjoint m (measurableSet_cutGraph hB)
    (pairwise_disjoint_cutGraph B) hab ht₀ (continuous_measureReal_inter_le m _
      (by simp only [dotProduct]; fun_prop) hv).continuousAt hε

end CutFun

/-- The splitting homeomorphism of an approximate cut, for a direction with `v i = 0` and levels
that keep the graph `cutFun` inside `(lo i, hi i)`. -/
noncomputable def cutData (i : Fin n) (lo hi : Fin n → ℝ) (δ : ℝ) (v : Fin n → ℝ) (c t : ℝ)
    (hvi : v i = 0) (hc : c ∈ Ioo (lo i) (hi i))
    (h : ∀ x, 0 < kappa i lo hi δ x → t - v ⬝ᵥ x ∈ Ioo (lo i) (hi i)) : SplitData n where
  i := i
  a := lo i
  b := hi i
  c := c
  φ := cutFun i lo hi δ v c t
  continuous_φ := continuous_cutFun
  a_lt_φ x := (cutFun_mem_Ioo hc h x).1
  φ_lt_b x := (cutFun_mem_Ioo hc h x).2
  a_lt_c := hc.1
  c_lt_b := hc.2
  φ_update := cutFun_update hvi

/-- The splitting homeomorphism of an approximate cut is the identity off the open box. -/
theorem cutData_homeo_eq_self {i : Fin n} {lo hi : Fin n → ℝ} {δ : ℝ} {v : Fin n → ℝ} {c t : ℝ}
    {hvi : v i = 0} {hc : c ∈ Ioo (lo i) (hi i)}
    {h : ∀ x, 0 < kappa i lo hi δ x → t - v ⬝ᵥ x ∈ Ioo (lo i) (hi i)} (hδ : 0 < δ)
    {x : Fin n → ℝ} (hx : x ∉ Set.pi univ fun j ↦ Ioo (lo j) (hi j)) :
    (cutData i lo hi δ v c t hvi hc h).homeo x = x := by
  simp only [Set.mem_pi, mem_univ, true_implies, not_forall, mem_Ioo, not_and_or, not_lt] at hx
  obtain ⟨j, hj⟩ := hx
  by_cases hji : j = i
  · subst hji
    exact SplitData.homeo_eq_self_of_not_mem _ x hj
  · exact SplitData.homeo_eq_self_of_φ _ x (cutFun_of_kappa_eq_zero (kappa_eq_zero hδ hji hj))

/-! ### The approximate cut -/

/-- For `0 < ζ` and `0 < α < M` there is `z` with `0 < z ≤ ζ`, `4 * z ≤ α` and
`4 * z ≤ M - α`. -/
theorem exists_pos_le_four_mul_le {ζ α M : ℝ} (hζ : 0 < ζ) (hα : 0 < α) (hαM : α < M) :
    ∃ z, 0 < z ∧ z ≤ ζ ∧ 4 * z ≤ α ∧ 4 * z ≤ M - α :=
  ⟨min ζ (min (α / 4) ((M - α) / 4)), lt_min hζ (lt_min (by linarith) (by linarith)),
    min_le_left _ _, by linarith [(min_le_right ζ _).trans (min_le_left (α / 4) ((M - α) / 4))],
    by linarith [(min_le_right ζ _).trans (min_le_right (α / 4) ((M - α) / 4))]⟩

/-- **Approximate cut.** Inside a box with null boundary, a splitting homeomorphism in the
`i`-th coordinate towards a level `c` realises any intermediate mass `α` below its graph up to `ζ`,
is the identity off the open box, and has a null graph.

The proof takes strips and a collar of mass `< z ≤ ζ / 2` (`exists_strip_collar_lt`), a generic
direction (`exists_generic_abs_dotProduct_le`), a level `t₀` where the mass below the hyperplane
over the core `{κ = 1}` is `α` (`exists_mem_Icc_measureReal_inter_add_dotProduct_le_eq`), and a
nearby level `t` whose graph over the collar is null (`exists_mem_Ioo_measure_cutGraph_eq_zero`);
the mass below the graph is within the collar mass of that below the hyperplane
(`abs_measureReal_le_cutFun_sub_le`). -/
theorem exists_cut (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] [NullSingletonClass m]
    {lo hi : Fin n → ℝ} (hlohi : ∀ j, lo j < hi j)
    (hbd : m (Icc lo hi \ Set.pi univ fun j ↦ Ioo (lo j) (hi j)) = 0)
    (i : Fin n) {c : ℝ} (hc1 : lo i < c) (hc2 : c < hi i)
    {α ζ : ℝ} (hα0 : 0 < α) (hα1 : α < m.real (Icc lo hi)) (hζ : 0 < ζ) :
    ∃ d : SplitData n, d.i = i ∧ d.a = lo i ∧ d.b = hi i ∧ d.c = c ∧
      (∀ x, x ∉ (Set.pi univ fun j ↦ Ioo (lo j) (hi j)) → d.homeo x = x) ∧
      |m.real (Icc lo hi ∩ {x | x i ≤ d.φ x}) - α| ≤ ζ ∧
      m (Icc lo hi ∩ {x | x i = d.φ x}) = 0 := by
  obtain ⟨z, hz0, hzζ, hzα, hzβ⟩ := exists_pos_le_four_mul_le (half_pos hζ) hα0 hα1
  obtain ⟨η, hη0, hηab, hk, hcollar⟩ :=
    exists_strip_collar_lt m hbd i hz0 (div_pos (sub_pos.2 (hlohi i)) four_pos)
  obtain ⟨v, hvi, hvx, hvnull⟩ := exists_generic_abs_dotProduct_le m i lo hi (div_pos hη0 four_pos)
  obtain ⟨t0, ht0, hFt0⟩ := exists_mem_Icc_measureReal_inter_add_dotProduct_le_eq m
    (kappa_le_one i lo hi η) (fun x hx ↦ hvx x fun j _ ↦ ⟨hx.1 j, hx.2 j⟩) hvnull
    (a := lo i + η / 2) (b := hi i - η / 2) (u' := hi i - η) (β := α) (by linarith) (by linarith)
    (by linarith) ((hk i).1.le.trans (by linarith)) (by linarith [(hk i).2])
  obtain ⟨t, ⟨ht1, ht2⟩, hGt, hFt⟩ := exists_mem_Ioo_measure_cutGraph_eq_zero m (c := c)
    measurableSet_Icc hvnull (by linarith) ht0 hz0
  exact ⟨cutData i lo hi η v c t hvi ⟨hc1, hc2⟩
    (sub_dotProduct_mem_Ioo_of_kappa_pos hη0 hvx (by linarith) (by linarith)), rfl, rfl, rfl,
    rfl, fun x hx ↦ cutData_homeo_eq_self hη0 hx,
    (abs_measureReal_le_cutFun_sub_le m _ α).trans (by rw [hFt0] at hFt; linarith),
    measure_mono_null (inter_eq_cutFun_subset hη0 _) (measure_union_null hGt hbd)⟩

end OxtobyUlam
