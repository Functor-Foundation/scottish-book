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
import FormalConjectures.ScottishBook.«82»
import FormalConjecturesForMathlib.Probability.AEConst

/-!
# Scottish Book Problem 82: mutually independent functions

Proofs of both variants of Problem 82 in Stroock's reading (Mauldin 2015, pp. 163–164):
`ScottishBook82.scottish_book_82.variants.countable` (all but countably many members of a mutually
independent family are constant almost everywhere) and
`ScottishBook82.scottish_book_82.variants.not_complete` (a mutually independent family of square
integrable functions is never complete in `L²[0, 1]`).

Proof of `countable`. If `f` is not constant a.e., some interval with rational end points `(a, b)`
has `0 < μ{a < f < b} < 1` (`MeasureTheory.exists_rat_measureReal_Ioo_pos_lt_one` from the
library: otherwise the rational sublevel sets `{f < q}` all have measure `0` or `1`, and `f`
equals a.e. the supremum of the rationals `q` with `μ{f < q} = 0`).
Fix `(a, b)` and `k`, and let `S` be the set of indices with `1/(k+1) < pᵢ < 1 - 1/(k+1)`, where
`pᵢ = μ(Aᵢ)` and `Aᵢ = {a < yᵢ < b}`. Steinhaus' independence of `yᵢ` from `yⱼ` (with `F` the
coordinate) gives `μ(Aᵢ ∩ Aⱼ) = pᵢ pⱼ`, so the indicators of `Aᵢ` and `Aⱼ` are at `L¹` distance
`μ(Aᵢ ∆ Aⱼ) ≥ pᵢ (1 - pⱼ) > 1/(k+1)²`. Balls of half that radius are disjoint, and `L¹[0, 1]` is
separable, so `S` is countable. The non-constant indices lie in the countable union of these `S`.

Proof of `not_complete`. Steinhaus' independence of `f` from `y₀, …, yₙ₋₁` is independence of `f`
and the vector `(y₀, …, yₙ₋₁)` in the sense of `ProbabilityTheory.IndepFun`: the open rational
intervals form a generating π-system for `f`, and every measurable `B` in `ℝⁿ` gives the set
`{1/2 < 1_B(y) < 2}` (`indepFun_of_indepOf`). If two members `yᵢ`, `yⱼ` are not constant, then
`h = (yᵢ - Eyᵢ)(yⱼ - Eyⱼ)` is square integrable with `E h² = Var yᵢ · Var yⱼ > 0`, and `h` is
orthogonal to every `yₖ` (for `k ∉ {i, j}` by independence of `yᵢ` from `(yⱼ, yₖ)`, for `k = i, j`
by independence of `yᵢ` and `yⱼ`), so `h` is orthogonal to the closed span. Otherwise the span lies
in the span of the constant `1` and the single non-constant member, of dimension at most `2`, while
`L²[0, 1]` contains three orthogonal indicators.
-/

open MeasureTheory Set ScottishBook82
open scoped ENNReal

namespace Funktor.ScottishBook82

/-- `μ`, Lebesgue measure on `[0, 1]`, is a probability measure (local to this file). -/
local instance isProbabilityMeasure_μ : IsProbabilityMeasure μ := ⟨μ_univ⟩

local instance fact_one_ne_top : Fact ((1 : ℝ≥0∞) ≠ ∞) := ⟨ENNReal.one_ne_top⟩

/-- Question (1) of Problem 82 in Stroock's reading: all but countably many functions of a mutually
independent family are constant almost everywhere. -/
theorem countable {ι : Type} (y : ι → ℝ → ℝ) (hm : ∀ i, Measurable (y i))
    (h : MutuallyIndependent y) :
    {i | ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c}.Countable := by
  classical
  set A : ι → ℚ → ℚ → Set ℝ := fun i a b ↦ {t | (a : ℝ) < y i t ∧ y i t < b} with hAdef
  have hA : ∀ i a b, MeasurableSet (A i a b) := fun i a b ↦
    (measurableSet_lt measurable_const (hm i)).inter (measurableSet_lt (hm i) measurable_const)
  -- pairwise independence of the interval sets
  have hind : ∀ i j, i ≠ j → ∀ a b : ℚ,
      μ.real (A i a b ∩ A j a b) = μ.real (A i a b) * μ.real (A j a b) := by
    intro i j hij a b
    have := h i 1 (fun _ ↦ j) (fun _ ↦ hij.symm) (fun v ↦ v 0) (measurable_pi_apply 0) a b a b
    simp only [measureReal_def, ← ENNReal.toReal_mul]
    exact congrArg ENNReal.toReal this
  -- the indicators in `L¹`
  let x : ι → ℚ → ℚ → Lp ℝ 1 μ := fun i a b ↦
    indicatorConstLp 1 (hA i a b) (measure_ne_top μ _) (1 : ℝ)
  have hdist : ∀ i j a b, μ.real (A i a b \ A j a b) ≤ dist (x i a b) (x j a b) := by
    intro i j a b
    simp only [x]
    rw [dist_indicatorConstLp_eq_norm, norm_indicatorConstLp one_ne_zero ENNReal.one_ne_top]
    simp only [norm_one, ENNReal.toReal_one, div_one, Real.rpow_one, one_mul]
    exact measureReal_mono (fun t ht ↦ Or.inl ht)
  have hdiff : ∀ i j, i ≠ j → ∀ a b : ℚ,
      μ.real (A i a b \ A j a b) = μ.real (A i a b) * (1 - μ.real (A j a b)) := by
    intro i j hij a b
    have h1 := measureReal_sdiff_add_inter (μ := μ) (s := A i a b) (hA j a b)
    rw [hind i j hij] at h1
    linarith
  -- the index sets
  let S : ℚ → ℚ → ℕ → Set ι := fun a b k ↦
    {i | 1 / ((k : ℝ) + 1) < μ.real (A i a b) ∧ μ.real (A i a b) < 1 - 1 / ((k : ℝ) + 1)}
  have hS : ∀ a b k, (S a b k).Countable := by
    intro a b k
    set δ : ℝ := 1 / ((k : ℝ) + 1) with hδ
    have hδpos : 0 < δ := by positivity
    have hsep : ∀ i ∈ S a b k, ∀ j ∈ S a b k, i ≠ j → δ * δ < dist (x i a b) (x j a b) := by
      intro i hi j hj hij
      refine lt_of_lt_of_le ?_ (hdist i j a b)
      rw [hdiff i j hij]
      have h2 : δ < 1 - μ.real (A j a b) := by linarith [hj.2]
      exact mul_lt_mul'' hi.1 h2 hδpos.le hδpos.le
    refine Set.PairwiseDisjoint.countable_of_isOpen
      (s := fun i ↦ Metric.ball (x i a b) (δ * δ / 2)) ?_ (fun _ _ ↦ Metric.isOpen_ball)
      (fun i _ ↦ ⟨x i a b, Metric.mem_ball_self (by positivity)⟩)
    intro i hi j hj hij
    refine Set.disjoint_left.2 fun z hz1 hz2 ↦ ?_
    have := hsep i hi j hj hij
    have h3 := dist_triangle_right (x i a b) (x j a b) z
    rw [Metric.mem_ball] at hz1 hz2
    rw [dist_comm (x i a b) z, dist_comm (x j a b) z] at h3
    linarith
  -- every non-constant index is in some `S a b k`
  have hsub : {i | ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c} ⊆ ⋃ a : ℚ, ⋃ b : ℚ, ⋃ k : ℕ, S a b k := by
    intro i hi
    obtain ⟨a, b, h0, h1⟩ := exists_rat_measureReal_Ioo_pos_lt_one (y i) (hm i) hi
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt
      (lt_min h0 (sub_pos.2 h1) : 0 < min (μ.real (A i a b)) (1 - μ.real (A i a b)))
    simp only [mem_iUnion]
    refine ⟨a, b, k, ?_, ?_⟩
    · exact lt_of_lt_of_le hk (min_le_left _ _)
    · have := lt_of_lt_of_le hk (min_le_right _ _)
      linarith
  exact (countable_iUnion fun a ↦ countable_iUnion fun b ↦ countable_iUnion fun k ↦
    hS a b k).mono hsub

/- ### Question (2): a mutually independent family is never complete in `L²` -/

section NotComplete

open ProbabilityTheory InnerProductSpace

/-- Steinhaus' independence of `f` from `y₀, …, yₙ₋₁` is independence of `f` and the vector
`(y₀, …, yₙ₋₁)` in the sense of probability theory. -/
theorem indepFun_of_indepOf {n : ℕ} (f : ℝ → ℝ) (y : Fin n → ℝ → ℝ) (hf : Measurable f)
    (hy : ∀ m, Measurable (y m)) (h : IndepOf f y) :
    IndepFun f (fun t m ↦ y m t) μ := by
  have hg : Measurable (fun t m ↦ y m t) := measurable_pi_lambda _ hy
  rw [IndepFun_iff_Indep]
  refine IndepSets.indep hf.comap_le hg.comap_le (Real.isPiSystem_Ioo_rat.comap f)
    (MeasurableSpace.isPiSystem_measurableSet (α := Fin n → ℝ) |>.comap (fun t m ↦ y m t)) ?_ ?_ ?_
  · have := MeasurableSpace.comap_generateFrom (f := f)
      (s := ⋃ (a : ℚ) (b : ℚ) (_ : a < b), {Ioo (a : ℝ) (b : ℝ)})
    rw [← Real.borel_eq_generateFrom_Ioo_rat, ← BorelSpace.measurable_eq] at this
    exact this
  · have := MeasurableSpace.comap_generateFrom (f := fun t m ↦ y m t)
      (s := {s : Set (Fin n → ℝ) | MeasurableSet s})
    rw [MeasurableSpace.generateFrom_measurableSet] at this
    exact this
  · rw [IndepSets_iff]
    rintro _ _ ⟨S, hS, rfl⟩ ⟨B, hB, rfl⟩
    simp only [mem_iUnion, mem_singleton_iff] at hS
    obtain ⟨a, b, -, rfl⟩ := hS
    have e1 : f ⁻¹' Ioo (a : ℝ) b = {t | (a : ℝ) < f t ∧ f t < b} := rfl
    have e2 : (fun t m ↦ y m t) ⁻¹' B =
        {t | (1 / 2 : ℝ) < B.indicator (1 : (Fin n → ℝ) → ℝ) (fun m ↦ y m t) ∧
        B.indicator (1 : (Fin n → ℝ) → ℝ) (fun m ↦ y m t) < 2} := by
      ext t
      simp only [mem_preimage, mem_ofPred_eq]
      by_cases ht : (fun m ↦ y m t) ∈ B <;> norm_num [ht]
    rw [e1, e2]
    exact h _ (measurable_one.indicator hB) _ _ _ _

variable {ι : Type} {y : ι → ℝ → ℝ}

theorem indepFun_pair (hm : ∀ i, Measurable (y i)) (h : MutuallyIndependent y) {i j : ι}
    (hij : i ≠ j) : IndepFun (y i) (y j) μ :=
  (indepFun_of_indepOf (y i) (fun _ : Fin 1 ↦ y j) (hm i) (fun _ ↦ hm j)
    (h i 1 (fun _ ↦ j) fun _ ↦ hij.symm)).comp measurable_id (measurable_pi_apply 0)

theorem indepFun_triple (hm : ∀ i, Measurable (y i)) (h : MutuallyIndependent y) {i j k : ι}
    (hij : i ≠ j) (hik : i ≠ k) : IndepFun (y i) (fun t ↦ (y j t, y k t)) μ :=
  (indepFun_of_indepOf (y i) (fun m : Fin 2 ↦ y (![j, k] m)) (hm i) (fun _ ↦ hm _)
    (h i 2 ![j, k] (by
      intro m
      fin_cases m
      · exact hij.symm
      · exact hik.symm))).comp measurable_id
    ((measurable_pi_apply 0).prodMk (measurable_pi_apply 1))

/-- The case of two non-constant members. -/
theorem not_complete_of_two (hm : ∀ i, Measurable (y i)) (hy : ∀ i, MemLp (y i) 2 μ)
    (h : MutuallyIndependent y) {i j : ι} (hij : i ≠ j)
    (hi : ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c) (hj : ¬ ∃ c : ℝ, y j =ᵐ[μ] fun _ ↦ c) :
    (Submodule.span ℝ (Set.range fun k ↦ (hy k).toLp (y k))).topologicalClosure ≠ ⊤ := by
  set mi := ∫ s, y i s ∂μ
  set mj := ∫ s, y j s ∂μ
  set ui : ℝ → ℝ := fun t ↦ y i t - mi with hui
  set uj : ℝ → ℝ := fun t ↦ y j t - mj with huj
  have hint : ∀ k, Integrable (y k) μ := fun k ↦ (hy k).integrable one_le_two
  have hui2 : MemLp ui 2 μ := (hy i).sub (memLp_const _)
  have huj2 : MemLp uj 2 μ := (hy j).sub (memLp_const _)
  have hmui : Measurable ui := (hm i).sub_const _
  have hmuj : Measurable uj := (hm j).sub_const _
  set hfun : ℝ → ℝ := fun t ↦ ui t * uj t with hhfun
  -- independence of the squares
  have hsq : IndepFun (fun t ↦ ui t ^ 2) (fun t ↦ uj t ^ 2) μ :=
    (indepFun_pair hm h hij).comp ((measurable_id.sub_const mi).pow_const 2)
      ((measurable_id.sub_const mj).pow_const 2)
  have hsqint : Integrable (fun t ↦ hfun t ^ 2) μ := by
    have := hsq.integrable_mul hui2.integrable_sq huj2.integrable_sq
    refine this.congr (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply, hhfun]
    ring
  have hH : MemLp hfun 2 μ :=
    (memLp_two_iff_integrable_sq (hmui.mul hmuj).aestronglyMeasurable).2 hsqint
  have hnorm : ∫ t, hfun t ^ 2 ∂μ = (∫ t, ui t ^ 2 ∂μ) * ∫ t, uj t ^ 2 ∂μ := by
    have := hsq.integral_mul_eq_mul_integral (hmui.pow_const 2).aestronglyMeasurable
      (hmuj.pow_const 2).aestronglyMeasurable
    rw [← this]
    refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
    simp only [Pi.mul_apply, hhfun]
    ring
  have hpos : ∀ {k : ι} {u : ℝ → ℝ}, u = (fun t ↦ y k t - ∫ s, y k s ∂μ) →
      (¬ ∃ c : ℝ, y k =ᵐ[μ] fun _ ↦ c) → MemLp u 2 μ → 0 < ∫ t, u t ^ 2 ∂μ := by
    intro k u hu hk hu2
    refine lt_of_le_of_ne (integral_nonneg fun t ↦ sq_nonneg _) (Ne.symm fun h0 ↦ hk ?_)
    have := (integral_eq_zero_iff_of_nonneg (fun t ↦ sq_nonneg (u t)) hu2.integrable_sq).1 h0
    refine ⟨∫ s, y k s ∂μ, this.mono fun t ht ↦ ?_⟩
    simp only [Pi.zero_apply, hu, pow_eq_zero_iff two_ne_zero] at ht
    simpa [sub_eq_zero] using ht
  have hHpos : 0 < ∫ t, hfun t ^ 2 ∂μ := by
    rw [hnorm]
    exact mul_pos (hpos rfl hi hui2) (hpos rfl hj huj2)
  -- orthogonality to every member
  have horth : ∀ k, ∫ t, y k t * hfun t ∂μ = 0 := by
    intro k
    by_cases hki : k = i
    · subst hki
      have := IndepFun.integral_sub_integral_mul_eq_zero (hm j)
        (((measurable_id.sub_const mi).mul measurable_id).comp (hm k)) (hint j)
        ((indepFun_pair hm h (Ne.symm hij)).comp measurable_id
          ((measurable_id.sub_const mi).mul measurable_id))
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [hhfun, hui, huj, mi, mj, Function.comp_apply, id, Pi.mul_apply]
      ring
    by_cases hkj : k = j
    · subst hkj
      have := IndepFun.integral_sub_integral_mul_eq_zero (hm i)
        (((measurable_id.sub_const mj).mul measurable_id).comp (hm k)) (hint i)
        ((indepFun_pair hm h hij).comp measurable_id
          ((measurable_id.sub_const mj).mul measurable_id))
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [hhfun, hui, huj, mi, mj, Function.comp_apply, id, Pi.mul_apply]
      ring
    · have hmeas : Measurable fun p : ℝ × ℝ ↦ (p.1 - mj) * p.2 :=
        (measurable_fst.sub_const mj).mul measurable_snd
      have := IndepFun.integral_sub_integral_mul_eq_zero (hm i)
        (hmeas.comp ((hm j).prodMk (hm k))) (hint i)
        ((indepFun_triple hm h hij (Ne.symm hki)).comp measurable_id hmeas)
      rw [← this]
      refine integral_congr_ae (Filter.Eventually.of_forall fun t ↦ ?_)
      simp only [hhfun, hui, huj, mi, mj, Function.comp_apply]
      ring
  -- the element `H` of `L²`
  set H : Lp ℝ 2 μ := hH.toLp hfun
  have hinner : ∀ k, ⟪(hy k).toLp (y k), H⟫_ℝ = 0 := by
    intro k
    rw [MeasureTheory.L2.inner_def, ← horth k]
    refine integral_congr_ae ?_
    filter_upwards [(hy k).coeFn_toLp, hH.coeFn_toLp] with t h1 h2
    rw [h1, h2, Real.inner_apply]
  have hHH : ⟪H, H⟫_ℝ ≠ 0 := by
    rw [MeasureTheory.L2.inner_def]
    have : ∫ t, ⟪H t, H t⟫_ℝ ∂μ = ∫ t, hfun t ^ 2 ∂μ := by
      refine integral_congr_ae ?_
      filter_upwards [hH.coeFn_toLp] with t h1
      rw [h1, Real.inner_apply, sq]
    rw [this]
    exact hHpos.ne'
  intro htop
  have hle : (Submodule.span ℝ (Set.range fun k ↦ (hy k).toLp (y k))) ≤ (ℝ ∙ H)ᗮ := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    rw [SetLike.mem_coe, Submodule.mem_orthogonal_singleton_iff_inner_right, real_inner_comm]
    exact hinner k
  have hcl := Submodule.topologicalClosure_minimal _ hle (Submodule.isClosed_orthogonal _)
  rw [htop] at hcl
  have hmem : H ∈ (ℝ ∙ H)ᗮ := hcl Submodule.mem_top
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right] at hmem
  exact hHH hmem

/-- Three disjoint open thirds of `[0, 1]`. -/
def third (m : Fin 3) : Set ℝ := Ioo (((m : ℕ) : ℝ) / 3) ((((m : ℕ) : ℝ) + 1) / 3)

theorem measureReal_third (m : Fin 3) : μ.real (third m) = 1 / 3 := by
  have hm : ((m : ℕ) : ℝ) + 1 ≤ 3 := by exact_mod_cast m.isLt
  have hsub : third m ⊆ Icc 0 1 := by
    intro x hx
    simp only [third, mem_Ioo] at hx
    constructor
    · have : (0 : ℝ) ≤ ((m : ℕ) : ℝ) / 3 := by positivity
      linarith [hx.1]
    · have : (((m : ℕ) : ℝ) + 1) / 3 ≤ 1 := by rw [div_le_one (by norm_num)]; exact hm
      linarith [hx.2]
  rw [measureReal_def, show μ (third m) = volume (third m ∩ Icc 0 1) from
    Measure.restrict_apply measurableSet_Ioo, inter_eq_left.2 hsub, third,
    Real.volume_Ioo, ENNReal.toReal_ofReal (by linarith)]
  ring

theorem disjoint_third {a b : Fin 3} (hab : a ≠ b) : Disjoint (third a) (third b) := by
  refine Set.disjoint_left.2 fun x hxa hxb ↦ hab ?_
  simp only [third, mem_Ioo] at hxa hxb
  have h1 : ((a : ℕ) : ℝ) < (b : ℕ) + 1 := by linarith [hxa.1, hxb.2]
  have h2 : ((b : ℕ) : ℝ) < (a : ℕ) + 1 := by linarith [hxb.1, hxa.2]
  have h1' : (a : ℕ) < b + 1 := by exact_mod_cast h1
  have h2' : (b : ℕ) < a + 1 := by exact_mod_cast h2
  exact Fin.ext (by omega)

theorem measurableSet_third (m : Fin 3) : MeasurableSet (third m) := measurableSet_Ioo

/-- The indicators of the thirds in `L²[0, 1]`. -/
noncomputable def e (m : Fin 3) : Lp ℝ 2 μ :=
  indicatorConstLp 2 (measurableSet_third m) (measure_ne_top μ _) (1 : ℝ)

theorem coeFn_e (m : Fin 3) : e m =ᵐ[μ] (third m).indicator fun _ ↦ (1 : ℝ) :=
  indicatorConstLp_coeFn

theorem linearIndependent_e : LinearIndependent ℝ e := by
  refine linearIndependent_of_ne_zero_of_inner_eq_zero (fun m ↦ ?_) fun a b hab ↦ ?_
  · rw [← norm_pos_iff, e, norm_indicatorConstLp two_ne_zero ENNReal.ofNat_ne_top,
      measureReal_third]
    simp only [norm_one, one_mul]
    positivity
  · change ⟪e a, e b⟫_ℝ = 0
    rw [MeasureTheory.L2.inner_def]
    refine (integral_congr_ae ?_).trans (integral_zero ℝ ℝ)
    filter_upwards [coeFn_e a, coeFn_e b] with t h1 h2
    rw [h1, h2, Real.inner_apply]
    by_cases ha : t ∈ third a
    · have hb : t ∉ third b := Set.disjoint_left.1 (disjoint_third hab) ha
      simp [hb]
    · simp [ha]

/-- The case of at most one non-constant member: the span lies in a space of dimension `≤ 2`. -/
theorem not_complete_of_subsingleton (hy : ∀ i, MemLp (y i) 2 μ)
    (hN : {i | ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c}.Subsingleton) :
    (Submodule.span ℝ (Set.range fun k ↦ (hy k).toLp (y k))).topologicalClosure ≠ ⊤ := by
  classical
  obtain ⟨G, hG⟩ : ∃ G : Lp ℝ 2 μ,
      ∀ i, (¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c) → (hy i).toLp (y i) = G := by
    by_cases hex : ∃ i, ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c
    · obtain ⟨i₀, hi₀⟩ := hex
      exact ⟨(hy i₀).toLp (y i₀), fun i hi ↦ by rw [hN hi hi₀]⟩
    · exact ⟨0, fun i hi ↦ absurd ⟨i, hi⟩ hex⟩
  set one : Lp ℝ 2 μ := (memLp_const (1 : ℝ)).toLp (fun _ ↦ (1 : ℝ)) with hone
  set K : Submodule ℝ (Lp ℝ 2 μ) :=
    Submodule.span ℝ (({one, G} : Finset (Lp ℝ 2 μ)) : Set (Lp ℝ 2 μ)) with hK
  have hspan : Submodule.span ℝ (Set.range fun k ↦ (hy k).toLp (y k)) ≤ K := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change (hy k).toLp (y k) ∈ K
    by_cases hk : ∃ c : ℝ, y k =ᵐ[μ] fun _ ↦ c
    · obtain ⟨c, hc⟩ := hk
      have : (hy k).toLp (y k) = c • one := by
        rw [hone, ← MemLp.toLp_const_smul]
        exact MemLp.toLp_congr _ _ (hc.trans (Filter.Eventually.of_forall fun t ↦ by simp))
      rw [this]
      exact K.smul_mem c (Submodule.subset_span (by simp))
    · rw [hG k hk]
      exact Submodule.subset_span (by simp)
  have hKc : IsClosed (K : Set (Lp ℝ 2 μ)) := K.closed_of_finiteDimensional
  intro htop
  have hle : Submodule.span ℝ (Set.range e) ≤ K := by
    have := Submodule.topologicalClosure_minimal _ hspan hKc
    rw [htop] at this
    exact le_top.trans this
  have h3 := Submodule.finrank_mono hle
  rw [finrank_span_eq_card linearIndependent_e, Fintype.card_fin] at h3
  have h2 : Module.finrank ℝ K ≤ 2 :=
    (finrank_span_finset_le_card (R := ℝ) ({one, G} : Finset (Lp ℝ 2 μ))).trans
      ((Finset.card_insert_le _ _).trans (by simp))
  omega

/-- Question (2) of Problem 82 in Stroock's reading. -/
theorem not_complete (y : ι → ℝ → ℝ) (hm : ∀ i, Measurable (y i)) (hy : ∀ i, MemLp (y i) 2 μ)
    (h : MutuallyIndependent y) :
    (Submodule.span ℝ (Set.range fun i ↦ (hy i).toLp (y i))).topologicalClosure ≠ ⊤ := by
  by_cases hN : {i | ¬ ∃ c : ℝ, y i =ᵐ[μ] fun _ ↦ c}.Subsingleton
  · exact not_complete_of_subsingleton hy hN
  · obtain ⟨i, hi, j, hj, hij⟩ := Set.not_subsingleton_iff.1 hN
    exact not_complete_of_two hm hy h hij hi hj

end NotComplete

end Funktor.ScottishBook82
