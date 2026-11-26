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
import FormalConjectures.ScottishBook.«57»

/-!
# Scottish Book Problem 57: a lacunary series of sawtooth functions

`saw y` is the distance from `y` to the nearest integer. For sequences of amplitudes `a j` and
scales `lam j` with `a (j + 1) ≤ a j / 16` and `16 * (a j / lam j) ≤ a (j + 1) / lam (j + 1)`
(`Scales`), the function `F x = ∑' j, a j * saw (x / lam j)` satisfies

* `Scales.abs_F_sub_le`: `|F (x + h) - F x| ≤ |h| * crs J + 8 / 15 * a J` for every `J`, where
  `crs J = ∑ j < J, a j / lam j`;
* `Scales.exists_big_increment`: for every `x`, `j` and every sign `σ` there is
  `h ∈ {σ * lam j / 4, σ * lam j / 2}` with `a j / 20 ≤ |F (x + h) - F x|`.
-/

namespace Funktor.Open.P57

open Filter Topology Finset

/-- The distance to the nearest integer. -/
noncomputable def saw (y : ℝ) : ℝ := |y - round y|

theorem saw_nonneg (y : ℝ) : 0 ≤ saw y := abs_nonneg _

theorem saw_le_half (y : ℝ) : saw y ≤ 1 / 2 := abs_sub_round y

theorem saw_le (y : ℝ) (n : ℤ) : saw y ≤ |y - n| := round_le y n

theorem saw_le_add (u v : ℝ) : saw u ≤ saw v + |u - v| := by
  have h := saw_le u (round v)
  have h2 : |u - round v| ≤ |u - v| + |v - round v| := by
    have := abs_add_le (u - v) (v - round v)
    rwa [sub_add_sub_cancel] at this
  unfold saw at *
  linarith

theorem abs_saw_sub_le (u v : ℝ) : |saw u - saw v| ≤ |u - v| := by
  rw [abs_le]
  constructor
  · have := saw_le_add v u
    rw [abs_sub_comm] at this
    linarith
  · have := saw_le_add u v
    linarith

theorem abs_saw_sub_le_half (u v : ℝ) : |saw u - saw v| ≤ 1 / 2 := by
  rw [abs_le]
  constructor <;> linarith [saw_nonneg u, saw_nonneg v, saw_le_half u, saw_le_half v]

theorem saw_eq (z : ℝ) (n : ℤ) (h : |z - n| ≤ 1 / 2) : saw z = |z - n| := by
  apply le_antisymm (saw_le z n)
  by_cases hn : n = round z
  · rw [hn]
    exact le_refl _
  · have h1 : (1 : ℝ) ≤ |(n : ℝ) - round z| := by
      have : (1 : ℤ) ≤ |n - round z| := Int.one_le_abs (sub_ne_zero.mpr hn)
      exact_mod_cast this
    have h2 : |(n : ℝ) - round z| ≤ |z - round z| + |z - n| := by
      have := abs_sub (z - round z) (z - n)
      rwa [sub_sub_sub_cancel_left] at this
    have h3 : saw z = |z - round z| := rfl
    linarith

theorem saw_neg (y : ℝ) : saw (-y) = saw y := by
  apply le_antisymm
  · have h := saw_le (-y) (-round y)
    rw [Int.cast_neg, neg_sub_neg, abs_sub_comm] at h
    exact h
  · have h := saw_le y (-round (-y))
    rw [Int.cast_neg, show y - -(round (-y) : ℝ) = -(-y - round (-y)) by ring, abs_neg] at h
    exact h

theorem saw_add_half (y : ℝ) : saw (y + 1 / 2) = 1 / 2 - saw y := by
  have hr := abs_le.mp (abs_sub_round y)
  have hy : saw y = |y - round y| := rfl
  rcases le_or_gt 0 (y - round y) with h0 | h0
  · have e : saw (y + 1 / 2) = |y + 1 / 2 - (round y + 1 : ℤ)| :=
      saw_eq _ _ (by push_cast; rw [abs_le]; constructor <;> linarith)
    rw [e, hy, abs_of_nonneg h0]
    push_cast
    rw [abs_of_nonpos (by linarith)]
    ring
  · have e : saw (y + 1 / 2) = |y + 1 / 2 - round y| :=
      saw_eq _ _ (by rw [abs_le]; constructor <;> linarith)
    rw [e, hy, abs_of_neg h0, abs_of_nonneg (by linarith)]
    ring

theorem exists_step_right (y : ℝ) :
    ∃ ε : ℝ, (ε = 1 / 4 ∨ ε = 1 / 2) ∧ 1 / 8 ≤ |saw (y + ε) - saw y| := by
  by_cases hc : saw y ≤ 3 / 16 ∨ 5 / 16 ≤ saw y
  · refine ⟨1 / 2, Or.inr rfl, ?_⟩
    rw [saw_add_half, le_abs]
    rcases hc with h | h
    · left; linarith
    · right; linarith
  · push Not at hc
    refine ⟨1 / 4, Or.inl rfl, ?_⟩
    have hr := abs_le.mp (abs_sub_round y)
    have hy : saw y = |y - round y| := rfl
    rw [le_abs]
    rcases le_or_gt 0 (y - round y) with h0 | h0
    · have e3 : saw y = y - round y := by rw [hy, abs_of_nonneg h0]
      rcases le_or_gt (y - round y) (1 / 4) with h1 | h1
      · have e : saw (y + 1 / 4) = |y + 1 / 4 - round y| :=
          saw_eq _ _ (by rw [abs_le]; constructor <;> linarith)
        have e2 : saw (y + 1 / 4) = y + 1 / 4 - round y := by
          rw [e, abs_of_nonneg (by linarith)]
        left; linarith
      · have e : saw (y + 1 / 4) = |y + 1 / 4 - (round y + 1 : ℤ)| :=
          saw_eq _ _ (by push_cast; rw [abs_le]; constructor <;> linarith)
        have e2 : saw (y + 1 / 4) = -(y + 1 / 4 - (round y + 1)) := by
          rw [e]
          push_cast
          rw [abs_of_nonpos (by linarith)]
        left; linarith
    · have e3 : saw y = -(y - round y) := by rw [hy, abs_of_neg h0]
      have e : saw (y + 1 / 4) = |y + 1 / 4 - round y| :=
        saw_eq _ _ (by rw [abs_le]; constructor <;> linarith)
      have e2 : saw (y + 1 / 4) ≤ 1 / 16 := by
        rw [e, abs_le]
        constructor <;> linarith
      right; linarith

theorem exists_step (y σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ ε : ℝ, (ε = σ * (1 / 4) ∨ ε = σ * (1 / 2)) ∧ 1 / 8 ≤ |saw (y + ε) - saw y| := by
  rcases hσ with rfl | rfl
  · obtain ⟨ε, hε, h⟩ := exists_step_right y
    exact ⟨ε, by rcases hε with rfl | rfl <;> simp, h⟩
  · obtain ⟨ε, hε, h⟩ := exists_step_right (-y)
    refine ⟨-ε, by rcases hε with rfl | rfl <;> simp, ?_⟩
    rw [saw_neg y] at h
    rwa [← saw_neg (y + -ε), show -(y + -ε) = -y + ε by ring]

theorem abs_tsum_le_tsum {u b : ℕ → ℝ} (hu : ∀ j, |u j| ≤ b j) (hb : Summable b) :
    |∑' j, u j| ≤ ∑' j, b j := by
  have hs : Summable u :=
    Summable.of_norm_bounded hb fun j ↦ by rw [Real.norm_eq_abs]; exact hu j
  rw [abs_le]
  constructor
  · rw [← tsum_neg]
    exact hb.neg.tsum_le_tsum (fun j ↦ by linarith [neg_abs_le (u j), hu j]) hs
  · exact hs.tsum_le_tsum (fun j ↦ (le_abs_self _).trans (hu j)) hb

/-- Amplitudes `a` and scales `lam` of a lacunary sawtooth series. -/
structure Scales (a lam : ℕ → ℝ) : Prop where
  a_pos : ∀ j, 0 < a j
  lam_pos : ∀ j, 0 < lam j
  a_step : ∀ j, a (j + 1) ≤ a j / 16
  r_step : ∀ j, 16 * (a j / lam j) ≤ a (j + 1) / lam (j + 1)

/-- The sawtooth series. -/
noncomputable def F (a lam : ℕ → ℝ) (x : ℝ) : ℝ := ∑' j, a j * saw (x / lam j)

/-- The `j`-th term of the increment of the sawtooth series. -/
noncomputable def term (a lam : ℕ → ℝ) (x h : ℝ) (j : ℕ) : ℝ :=
  a j * (saw ((x + h) / lam j) - saw (x / lam j))

/-- The sum of the slopes of the coarse scales. -/
noncomputable def crs (a lam : ℕ → ℝ) (J : ℕ) : ℝ := ∑ j ∈ range J, a j / lam j

namespace Scales

variable {a lam : ℕ → ℝ} (S : Scales a lam)
include S

theorem a_le (J k : ℕ) : a (J + k) ≤ a J * (1 / 16) ^ k := by
  induction k with
  | zero => simp
  | succ k ih =>
    have h := S.a_step (J + k)
    rw [← add_assoc, pow_succ]
    linarith

theorem summable_shift (J : ℕ) : Summable fun k ↦ a (J + k) :=
  Summable.of_nonneg_of_le (fun k ↦ (S.a_pos _).le) (S.a_le J)
    ((summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _)

theorem tsum_shift_le (J : ℕ) : ∑' k, a (J + k) ≤ 16 / 15 * a J := by
  have hg : Summable fun k : ℕ ↦ a J * (1 / 16 : ℝ) ^ k :=
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left _
  have h := (S.summable_shift J).tsum_le_tsum (S.a_le J) hg
  rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)] at h
  linarith

theorem summable_a : Summable a := by
  simpa using S.summable_shift 0

theorem summable_F (x : ℝ) : Summable fun j ↦ a j * saw (x / lam j) :=
  Summable.of_nonneg_of_le (fun j ↦ mul_nonneg (S.a_pos j).le (saw_nonneg _))
    (fun j ↦ mul_le_mul_of_nonneg_left (saw_le_half _) (S.a_pos j).le)
    (S.summable_a.mul_right _)

theorem F_sub (x h : ℝ) : F a lam (x + h) - F a lam x = ∑' j, term a lam x h j := by
  unfold F
  rw [← (S.summable_F (x + h)).tsum_sub (S.summable_F x)]
  refine tsum_congr fun j ↦ ?_
  unfold term
  ring

theorem summable_term (x h : ℝ) : Summable (term a lam x h) := by
  have := (S.summable_F (x + h)).sub (S.summable_F x)
  refine this.congr fun j ↦ ?_
  unfold term
  ring

theorem abs_term_le_half (x h : ℝ) (j : ℕ) : |term a lam x h j| ≤ a j * (1 / 2) := by
  unfold term
  rw [abs_mul, abs_of_pos (S.a_pos j)]
  exact mul_le_mul_of_nonneg_left (abs_saw_sub_le_half _ _) (S.a_pos j).le

theorem abs_term_le (x h : ℝ) (j : ℕ) : |term a lam x h j| ≤ |h| * (a j / lam j) := by
  unfold term
  rw [abs_mul, abs_of_pos (S.a_pos j)]
  have h1 := abs_saw_sub_le ((x + h) / lam j) (x / lam j)
  have h2 : (x + h) / lam j - x / lam j = h / lam j := by ring
  rw [h2, abs_div, abs_of_pos (S.lam_pos j)] at h1
  calc a j * |saw ((x + h) / lam j) - saw (x / lam j)| ≤ a j * (|h| / lam j) :=
        mul_le_mul_of_nonneg_left h1 (S.a_pos j).le
    _ = |h| * (a j / lam j) := by ring

theorem head_bound (x h : ℝ) (J : ℕ) :
    |∑ j ∈ range J, term a lam x h j| ≤ |h| * crs a lam J := by
  unfold crs
  rw [Finset.mul_sum]
  exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ S.abs_term_le x h j)

theorem tail_bound (x h : ℝ) (J : ℕ) :
    |∑' i, term a lam x h (i + J)| ≤ 8 / 15 * a J := by
  have hb : Summable fun i ↦ a (J + i) * (1 / 2) := (S.summable_shift J).mul_right _
  have h := abs_tsum_le_tsum (u := fun i ↦ term a lam x h (i + J))
    (b := fun i ↦ a (J + i) * (1 / 2))
    (fun i ↦ by rw [add_comm J i]; exact S.abs_term_le_half x h (i + J)) hb
  rw [tsum_mul_right] at h
  have := S.tsum_shift_le J
  linarith

theorem abs_F_sub_le (x h : ℝ) (J : ℕ) :
    |F a lam (x + h) - F a lam x| ≤ |h| * crs a lam J + 8 / 15 * a J := by
  rw [S.F_sub, ← (S.summable_term x h).sum_add_tsum_nat_add J]
  exact (abs_add_le _ _).trans (add_le_add (S.head_bound x h J) (S.tail_bound x h J))

theorem crs_succ_le (j : ℕ) : crs a lam (j + 1) ≤ 16 / 15 * (a j / lam j) := by
  induction j with
  | zero =>
    have := div_pos (S.a_pos 0) (S.lam_pos 0)
    have e : crs a lam (0 + 1) = a 0 / lam 0 := by simp [crs]
    rw [e]
    linarith
  | succ j ih =>
    have h := S.r_step j
    have e : crs a lam (j + 1 + 1) = crs a lam (j + 1) + a (j + 1) / lam (j + 1) := by
      unfold crs
      rw [Finset.sum_range_succ]
    rw [e]
    linarith

theorem crs_le (j : ℕ) : crs a lam j ≤ 1 / 15 * (a j / lam j) := by
  cases j with
  | zero =>
    have := div_pos (S.a_pos 0) (S.lam_pos 0)
    have e : crs a lam 0 = 0 := by simp [crs]
    rw [e]
    linarith
  | succ j =>
    have h := S.r_step j
    have := S.crs_succ_le j
    linarith

theorem crs_nonneg (j : ℕ) : 0 ≤ crs a lam j :=
  Finset.sum_nonneg fun i _ ↦ (div_pos (S.a_pos i) (S.lam_pos i)).le

theorem exists_big_increment (x : ℝ) (j : ℕ) (σ : ℝ) (hσ : σ = 1 ∨ σ = -1) :
    ∃ h : ℝ, (h = σ * (lam j / 4) ∨ h = σ * (lam j / 2)) ∧
      a j / 20 ≤ |F a lam (x + h) - F a lam x| := by
  obtain ⟨ε, hε, hq⟩ := exists_step (x / lam j) σ hσ
  have hl := S.lam_pos j
  have ha := S.a_pos j
  refine ⟨ε * lam j, ?_, ?_⟩
  · rcases hε with rfl | rfl
    · left; ring
    · right; ring
  · have hε2 : |ε| ≤ 1 / 2 := by
      rw [abs_le]
      rcases hε with rfl | rfl <;> rcases hσ with rfl | rfl <;> constructor <;> norm_num
    have habs : |ε * lam j| ≤ lam j / 2 := by
      rw [abs_mul, abs_of_pos hl]
      nlinarith
    have hmain : a j / 8 ≤ |term a lam x (ε * lam j) j| := by
      unfold term
      rw [show (x + ε * lam j) / lam j = x / lam j + ε by field_simp, abs_mul, abs_of_pos ha]
      nlinarith
    have hhead := S.head_bound x (ε * lam j) j
    have htail := S.tail_bound x (ε * lam j) (j + 1)
    have hc := S.crs_le j
    have hstep := S.a_step j
    have hhead' : |∑ i ∈ range j, term a lam x (ε * lam j) i| ≤ a j / 30 := by
      refine hhead.trans ?_
      calc |ε * lam j| * crs a lam j ≤ lam j / 2 * (1 / 15 * (a j / lam j)) :=
            mul_le_mul habs hc (S.crs_nonneg j) (by positivity)
        _ = a j / 30 := by field_simp; ring
    rw [S.F_sub, ← (S.summable_term x (ε * lam j)).sum_add_tsum_nat_add (j + 1),
      Finset.sum_range_succ]
    have h1 := abs_le.mp hhead'
    have h2 := abs_le.mp htail
    rw [le_abs]
    rcases le_abs.mp hmain with e | e
    · left
      linarith [h1.1, h2.1]
    · right
      linarith [h1.2, h2.2]

end Scales

end Funktor.Open.P57
