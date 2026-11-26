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
import FormalConjectures.ScottishBook.«76»

/-!
# Scottish Book Problem 76: the section body need not be convex

Proof of `ScottishBook76.scottish_book_76` (negative answer). Sakata (Canad. Math. Bull. 67 (2024))
states that the intersection body of a convex body with respect to an interior point is in general
not convex; the counterexample below is ours (a cube with the point near an edge), written for the
formalization; we do not claim novelty.

* `W = [0, 1]³`, `O = (ε, ε, 1/2)` with `ε = 1/16`.
* The sections through `O` perpendicular to `e₁` and `e₂` are unit squares; their `μH[2]` is at
  least `1`, since a `1`-Lipschitz projection maps them onto `[0, 1]²` in `ℝ²` with the sup metric,
  where `μH[2]` is Lebesgue measure (`hausdorffMeasure_pi_real`). So `O + e₁` and `O + e₂` lie in
  the body.
* The section perpendicular to `w = (1/2, 1/2, 0)` is `{(s, 2ε - s, z)}`, the image of the rectangle
  `[0, 2ε] × [0, 1]` under a `2`-Lipschitz map, so its `μH[2]` is at most `4 · 2ε = 1/2`.
* The midpoint `O + w` of `O + e₁` and `O + e₂` is at distance `√(1/2) > 1/2` from `O` in the
  direction of `w`, hence outside the body.

Mathlib's `μH[2]` is not normalized: on a plane in `ℝ³` it equals `4/π` times the area. The factor
is the same for all sections and scaling the body about `O` preserves convexity, so the statement
does not depend on it; with true areas the three sections have areas `1`, `1` and `√2/8 < √(1/2)`.
-/

open MeasureTheory
open ScottishBook76 (IsConvexBody sectionArea mazurBody)

local notation "E3" => EuclideanSpace ℝ (Fin 3)

namespace Funktor.ScottishBook76

noncomputable section

/- ### Hausdorff measure of plane pieces through Lipschitz maps -/

lemma muH_two_eq_volume : (μH[2] : Measure (Fin 2 → ℝ)) = volume := by
  simpa using (hausdorffMeasure_pi_real (ι := Fin 2))

/-- Upper bound: a set covered by a `2`-Lipschitz image of `R ⊆ ℝ²` (sup metric). -/
lemma muH_le {S : Set E3} (R : Set (Fin 2 → ℝ)) (g : (Fin 2 → ℝ) → E3)
    (hg : LipschitzWith 2 g) (hS : S ⊆ g '' R) : μH[2] S ≤ 4 * volume R := by
  have h := hg.hausdorffMeasure_image_le (d := 2) (by norm_num) R
  rw [muH_two_eq_volume] at h
  have h4 : ((2 : NNReal) : ENNReal) ^ (2 : ℝ) = 4 := by
    rw [ENNReal.rpow_two]; norm_num
  rw [h4] at h
  exact (measure_mono hS).trans h

/-- Lower bound: a set whose `1`-Lipschitz image into `ℝ²` contains `R`. -/
lemma le_muH {S : Set E3} (R : Set (Fin 2 → ℝ)) (h : E3 → (Fin 2 → ℝ))
    (hh : LipschitzWith 1 h) (hR : R ⊆ h '' S) : volume R ≤ μH[2] S := by
  have h1 := hh.hausdorffMeasure_image_le (d := 2) (by norm_num) S
  rw [muH_two_eq_volume] at h1
  simp only [ENNReal.coe_one, ENNReal.one_rpow, one_mul] at h1
  exact (measure_mono hR).trans h1

/-- A map from the plane with coordinatewise squared distances at most `4 d²` is `2`-Lipschitz. -/
lemma lipschitz_two (g : (Fin 2 → ℝ) → E3)
    (hg : ∀ p q, ∑ i, dist (g p i) (g q i) ^ 2 ≤ 4 * dist p q ^ 2) : LipschitzWith 2 g := by
  refine LipschitzWith.of_dist_le_mul fun p q ↦ ?_
  rw [EuclideanSpace.dist_eq]
  calc √(∑ i, dist (g p i) (g q i) ^ 2) ≤ √((2 * dist p q) ^ 2) :=
        Real.sqrt_le_sqrt (by nlinarith [hg p q])
    _ = 2 * dist p q := Real.sqrt_sq (by positivity)
    _ = ((2 : NNReal) : ℝ) * dist p q := by norm_num

/-- Projection to the last two coordinates. -/
def proj12 (x : E3) : Fin 2 → ℝ := ![x 1, x 2]

lemma lipschitz_proj12 : LipschitzWith 1 proj12 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro b
  fin_cases b
  · simpa [proj12] using PiLp.dist_apply_le x y 1
  · simpa [proj12] using PiLp.dist_apply_le x y 2

/- ### The cube and the point -/

/-- The unit cube. -/
def cube : Set E3 := {x | ∀ i, x i ∈ Set.Icc (0 : ℝ) 1}

/-- The small parameter. -/
def ε : ℝ := 1 / 16

/-- The point near an edge of the cube. -/
def O : E3 := !₂[ε, ε, 1 / 2]

lemma isCompact_cube : IsCompact cube := by
  have : cube = (EuclideanSpace.equiv (Fin 3) ℝ) ⁻¹' Set.univ.pi fun _ ↦ Set.Icc (0 : ℝ) 1 := by
    ext x; simp [cube, EuclideanSpace.equiv, Pi.le_def, forall_and]
  rw [this]
  exact (EuclideanSpace.equiv (Fin 3) ℝ).toHomeomorph.isCompact_preimage.mpr
    (isCompact_univ_pi fun _ ↦ isCompact_Icc)

lemma convex_cube : Convex ℝ cube := by
  intro x hx y hy a b ha hb hab i
  have hxi := hx i
  have hyi := hy i
  simp only [Set.mem_Icc] at hxi hyi ⊢
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul]
  constructor <;> nlinarith

lemma O_mem_interior : O ∈ interior cube := by
  have hε : (0 : ℝ) < ε := by norm_num [ε]
  refine mem_interior_iff_mem_nhds.mpr (Filter.mem_of_superset (Metric.ball_mem_nhds O hε) ?_)
  intro x hx i
  have hi := (PiLp.dist_apply_le x O i).trans_lt hx
  rw [Real.dist_eq, abs_lt] at hi
  fin_cases i <;> simp [O, ε] at hi ⊢ <;> constructor <;> linarith

/- ### Three sections -/

/-- Unit vectors and the midpoint direction. -/
def e₁ : E3 := !₂[1, 0, 0]
def e₂ : E3 := !₂[0, 1, 0]
def w : E3 := !₂[1 / 2, 1 / 2, 0]

lemma vol_unit : volume (Set.Icc (0 : Fin 2 → ℝ) 1) = 1 := by
  rw [Real.volume_Icc_pi]; simp

lemma inner_e₁ (x : E3) : inner ℝ (x - O) e₁ = x 0 - ε := by
  simp [e₁, O, PiLp.inner_apply, Fin.sum_univ_three]

lemma inner_e₂ (x : E3) : inner ℝ (x - O) e₂ = x 1 - ε := by
  simp [e₂, O, PiLp.inner_apply, Fin.sum_univ_three]

lemma inner_w (x : E3) : inner ℝ (x - O) w = (x 0 - ε) / 2 + (x 1 - ε) / 2 := by
  simp [w, O, PiLp.inner_apply, Fin.sum_univ_three]; ring

/-- Parametrizations of the three sections by plane rectangles. -/
def g₁ (p : Fin 2 → ℝ) : E3 := !₂[ε, p 0, p 1]
def g₂ (p : Fin 2 → ℝ) : E3 := !₂[p 0, ε, p 1]
def g₀ (p : Fin 2 → ℝ) : E3 := !₂[p 0, 2 * ε - p 0, p 1]

/-- Projection to the first and last coordinates. -/
def proj02 (x : E3) : Fin 2 → ℝ := ![x 0, x 2]

lemma lipschitz_proj02 : LipschitzWith 1 proj02 := by
  refine LipschitzWith.of_dist_le_mul fun x y ↦ ?_
  rw [NNReal.coe_one, one_mul, dist_pi_le_iff dist_nonneg]
  intro b
  fin_cases b
  · simpa [proj02] using PiLp.dist_apply_le x y 0
  · simpa [proj02] using PiLp.dist_apply_le x y 2

lemma lipschitz_g₁ : LipschitzWith 2 g₁ := lipschitz_two _ fun p q ↦ by
  have h0 := dist_le_pi_dist p q 0
  have h1 := dist_le_pi_dist p q 1
  have := dist_nonneg (x := p 0) (y := q 0)
  have := dist_nonneg (x := p 1) (y := q 1)
  simp [g₁, Fin.sum_univ_three]
  nlinarith

lemma lipschitz_g₂ : LipschitzWith 2 g₂ := lipschitz_two _ fun p q ↦ by
  have h0 := dist_le_pi_dist p q 0
  have h1 := dist_le_pi_dist p q 1
  have := dist_nonneg (x := p 0) (y := q 0)
  have := dist_nonneg (x := p 1) (y := q 1)
  simp [g₂, Fin.sum_univ_three]
  nlinarith

lemma lipschitz_g₀ : LipschitzWith 2 g₀ := lipschitz_two _ fun p q ↦ by
  have h0 := dist_le_pi_dist p q 0
  have h1 := dist_le_pi_dist p q 1
  have := dist_nonneg (x := p 0) (y := q 0)
  have := dist_nonneg (x := p 1) (y := q 1)
  have h3 : dist (2 * ε - p 0) (2 * ε - q 0) = dist (p 0) (q 0) := dist_sub_left _ _ _
  rw [Fin.sum_univ_three]
  change dist (p 0) (q 0) ^ 2 + dist (2 * ε - p 0) (2 * ε - q 0) ^ 2 + dist (p 1) (q 1) ^ 2 ≤ _
  rw [h3]
  nlinarith

lemma mem_Icc_fin2 {p a b : Fin 2 → ℝ} : p ∈ Set.Icc a b ↔
    (a 0 ≤ p 0 ∧ p 0 ≤ b 0) ∧ (a 1 ≤ p 1 ∧ p 1 ≤ b 1) := by
  simp only [Set.mem_Icc, Pi.le_def, Fin.forall_fin_two]; tauto

lemma area_e₁ : 1 ≤ μH[2] (cube ∩ {x | inner ℝ (x - O) e₁ = 0}) ∧
    μH[2] (cube ∩ {x | inner ℝ (x - O) e₁ = 0}) ≤ 4 := by
  constructor
  · rw [← vol_unit]
    refine le_muH _ proj12 lipschitz_proj12 fun p hp ↦ ⟨g₁ p, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · rw [mem_Icc_fin2] at hp
      fin_cases i <;> simp [g₁, ε] <;> norm_num <;> tauto
    · simp [inner_e₁, g₁]
    · funext b; fin_cases b <;> simp [proj12, g₁]
  · calc _ ≤ 4 * volume (Set.Icc (0 : Fin 2 → ℝ) 1) := by
          refine muH_le _ g₁ lipschitz_g₁ fun x hx ↦ ⟨proj12 x, ?_, ?_⟩
          · have h1 := hx.1 1
            have h2 := hx.1 2
            rw [mem_Icc_fin2]; simp only [Set.mem_Icc] at h1 h2; simp [proj12]; tauto
          · have h0 : x 0 = ε := by simpa [inner_e₁, sub_eq_zero] using hx.2
            ext i; fin_cases i <;> simp [proj12, g₁, h0]
      _ = 4 := by rw [vol_unit, mul_one]

lemma area_e₂ : 1 ≤ μH[2] (cube ∩ {x | inner ℝ (x - O) e₂ = 0}) ∧
    μH[2] (cube ∩ {x | inner ℝ (x - O) e₂ = 0}) ≤ 4 := by
  constructor
  · rw [← vol_unit]
    refine le_muH _ proj02 lipschitz_proj02 fun p hp ↦ ⟨g₂ p, ⟨fun i ↦ ?_, ?_⟩, ?_⟩
    · rw [mem_Icc_fin2] at hp
      fin_cases i <;> simp [g₂, ε] <;> norm_num <;> tauto
    · simp [inner_e₂, g₂]
    · funext b; fin_cases b <;> simp [proj02, g₂]
  · calc _ ≤ 4 * volume (Set.Icc (0 : Fin 2 → ℝ) 1) := by
          refine muH_le _ g₂ lipschitz_g₂ fun x hx ↦ ⟨proj02 x, ?_, ?_⟩
          · have h1 := hx.1 0
            have h2 := hx.1 2
            rw [mem_Icc_fin2]; simp only [Set.mem_Icc] at h1 h2; simp [proj02]; tauto
          · have h0 : x 1 = ε := by simpa [inner_e₂, sub_eq_zero] using hx.2
            ext i; fin_cases i <;> simp [proj02, g₂, h0]
      _ = 4 := by rw [vol_unit, mul_one]

lemma area_w : μH[2] (cube ∩ {x | inner ℝ (x - O) w = 0}) ≤ ENNReal.ofReal (1 / 2) := by
  calc _ ≤ 4 * volume (Set.Icc (0 : Fin 2 → ℝ) ![2 * ε, 1]) := by
        refine muH_le _ g₀ lipschitz_g₀ fun x hx ↦ ⟨proj02 x, ?_, ?_⟩
        · have h0 := hx.1 0
          have h1 := hx.1 1
          have h2 := hx.1 2
          have hs : x 0 + x 1 = 2 * ε := by
            have := hx.2; simp only [Set.mem_ofPred_eq, inner_w] at this; linarith
          simp only [Set.mem_Icc] at h0 h1 h2
          rw [mem_Icc_fin2]
          simpa [proj02] using ⟨⟨h0.1, by linarith⟩, h2⟩
        · have hs : x 1 = 2 * ε - x 0 := by
            have := hx.2; simp only [Set.mem_ofPred_eq, inner_w] at this; linarith
          ext i; fin_cases i <;> simp [proj02, g₀, hs]
    _ = ENNReal.ofReal (1 / 2) := by
        rw [Real.volume_Icc_pi, Fin.prod_univ_two]
        have e0 : (![2 * ε, 1] : Fin 2 → ℝ) 0 - (0 : Fin 2 → ℝ) 0 = 1 / 8 := by norm_num [ε]
        have e1 : (![2 * ε, 1] : Fin 2 → ℝ) 1 - (0 : Fin 2 → ℝ) 1 = 1 := by norm_num
        rw [e0, e1, ENNReal.ofReal_one, mul_one,
          show (4 : ENNReal) = ENNReal.ofReal 4 by norm_num, ← ENNReal.ofReal_mul (by norm_num)]
        norm_num

/-- **Scottish Book Problem 76**: negative answer. -/
theorem scottish_book_76 :
    ¬ ∀ (W : Set E3) (O : E3), IsConvexBody W → O ∈ interior W → Convex ℝ (mazurBody W O) := by
  intro h
  have hconv := h cube O ⟨isCompact_cube, convex_cube, O, O_mem_interior⟩ O_mem_interior
  have hA : ∀ u ∈ ({e₁, e₂} : Set E3), 1 ≤ sectionArea cube O u := by
    intro u hu
    rcases hu with rfl | rfl
    · obtain ⟨h1, h4⟩ := area_e₁
      unfold sectionArea
      simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) h4) h1
    · obtain ⟨h1, h4⟩ := area_e₂
      unfold sectionArea
      simpa using ENNReal.toReal_mono (ne_top_of_le_ne_top (by norm_num) h4) h1
  have hn₁ : ‖e₁‖ = 1 := by simp [e₁, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hn₂ : ‖e₂‖ = 1 := by simp [e₂, EuclideanSpace.norm_eq, Fin.sum_univ_three]
  have hP₁ : O + (1 : ℝ) • e₁ ∈ mazurBody cube O :=
    ⟨e₁, hn₁, 1, zero_le_one, hA e₁ (by simp), rfl⟩
  have hP₂ : O + (1 : ℝ) • e₂ ∈ mazurBody cube O :=
    ⟨e₂, hn₂, 1, zero_le_one, hA e₂ (by simp), rfl⟩
  have hM := hconv hP₁ hP₂ (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num : (0 : ℝ) ≤ 1 / 2)
    (by norm_num)
  have hmid : (1 / 2 : ℝ) • (O + (1 : ℝ) • e₁) + (1 / 2 : ℝ) • (O + (1 : ℝ) • e₂) = O + w := by
    ext i; fin_cases i <;> simp [O, e₁, e₂, w] <;> ring
  rw [hmid] at hM
  obtain ⟨u, hu, t, ht0, htA, hEq⟩ := hM
  have htw : t • u = w := (add_left_cancel hEq).symm
  have hwn : ‖w‖ = √(1 / 2) := by
    simp [w, EuclideanSpace.norm_eq, Fin.sum_univ_three]; norm_num
  have ht : t = √(1 / 2) := by
    rw [← hwn, ← htw, norm_smul, hu, Real.norm_of_nonneg ht0, mul_one]
  have htpos : 0 < t := by rw [ht]; positivity
  have hsec : sectionArea cube O u = sectionArea cube O w := by
    have hu' : u = t⁻¹ • w := by rw [← htw, smul_smul, inv_mul_cancel₀ htpos.ne', one_smul]
    unfold sectionArea
    congr 2
    ext x
    simp [hu', inner_smul_right, htpos.ne']
  have hw : sectionArea cube O w ≤ 1 / 2 := ENNReal.toReal_le_of_le_ofReal (by norm_num) area_w
  have hsq : (1 / 2 : ℝ) < √(1 / 2) := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [hsec] at htA
  linarith

example : type_of% @scottish_book_76 = type_of% @_root_.ScottishBook76.scottish_book_76 := rfl

end

end Funktor.ScottishBook76
