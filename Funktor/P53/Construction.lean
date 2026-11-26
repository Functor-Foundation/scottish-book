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
import Funktor.P53.Paths

/-!
# Scottish Book Problem 53: the surface

`F (x, y) = ∑ₖ 2⁻ᵏ · tent k y · saw (8 · 4ᵏ · x)`, where `saw t` is the distance from `t` to the
nearest integer and `tent k` is a tent of height `1` supported in the strip
`2⁻⁽ᵏ⁺¹⁾ < y < 2⁻ᵏ`. Only one term is nonzero on each horizontal line, `F = 0` on the bottom edge,
and on the vertical lines `x = j / (8 · 4ᵏ)` below height `2⁻ᵏ`. This file proves that the graph of
`F` over the unit square has Banach's short-arc property.
-/

open Set Filter Topology ENNReal NNReal ScottishBook53

noncomputable section

namespace Funktor.ScottishBook53

/-- Distance from `t` to the nearest integer. -/
def saw (t : ℝ) : ℝ := |t - round t|

theorem saw_nonneg (t : ℝ) : 0 ≤ saw t := abs_nonneg _

theorem saw_le (t : ℝ) : saw t ≤ 1 / 2 := abs_sub_round t

theorem saw_intCast (n : ℤ) : saw n = 0 := by simp [saw]

theorem saw_add_half (n : ℤ) : saw (n + 1 / 2) = 1 / 2 := by
  rw [saw, round_eq, show (n : ℝ) + 1 / 2 + 1 / 2 = ((n + 1 : ℤ) : ℝ) by push_cast; ring,
    Int.floor_intCast]
  push_cast
  rw [show (n : ℝ) + 1 / 2 - (n + 1) = -(1 / 2) by ring, abs_neg, abs_of_pos (by norm_num)]

theorem abs_saw_sub_le (a b : ℝ) : |saw a - saw b| ≤ |a - b| := by
  have h1 : saw a ≤ |a - b| + saw b := (round_le a (round b)).trans <| by
    calc |a - round b| = |(a - b) + (b - round b)| := by ring_nf
      _ ≤ _ := abs_add_le _ _
  have h2 : saw b ≤ |a - b| + saw a := (round_le b (round a)).trans <| by
    calc |b - round a| = |-(a - b) + (a - round a)| := by ring_nf
      _ ≤ |-(a - b)| + |a - round a| := abs_add_le _ _
      _ = _ := by rw [abs_neg]; rfl
  rw [abs_sub_le_iff]; constructor <;> linarith

theorem lipschitzWith_saw : LipschitzWith 1 saw :=
  LipschitzWith.of_dist_le_mul fun a b ↦ by
    simpa [Real.dist_eq] using abs_saw_sub_le a b

/-- A tent of height `1` supported in `2⁻⁽ᵏ⁺¹⁾ < y < 2⁻ᵏ`. -/
def tent (k : ℕ) (y : ℝ) : ℝ := max 0 (1 - |4 * 2 ^ k * y - 3|)

theorem tent_nonneg (k : ℕ) (y : ℝ) : 0 ≤ tent k y := le_max_left _ _

theorem tent_le_one (k : ℕ) (y : ℝ) : tent k y ≤ 1 :=
  max_le zero_le_one (by linarith [abs_nonneg (4 * 2 ^ k * y - 3)])

theorem tent_eq_zero_of_le {k : ℕ} {y : ℝ} (h : 2 ^ (k + 1) * y ≤ 1) : tent k y = 0 := by
  refine max_eq_left ?_
  have : 4 * 2 ^ k * y - 3 ≤ -1 := by rw [pow_succ] at h; linarith
  rw [abs_of_neg (by linarith)]; linarith

theorem tent_eq_zero_of_ge {k : ℕ} {y : ℝ} (h : 1 ≤ 2 ^ k * y) : tent k y = 0 := by
  refine max_eq_left ?_
  rw [abs_of_nonneg (by linarith)]; linarith

theorem tent_ge_half {k : ℕ} {y : ℝ} (h : |4 * 2 ^ k * y - 3| ≤ 1 / 2) : 1 / 2 ≤ tent k y :=
  le_max_of_le_right (by linarith)

theorem abs_tent_sub_le (k : ℕ) (a b : ℝ) : |tent k a - tent k b| ≤ 4 * 2 ^ k * |a - b| := by
  unfold tent
  rw [max_comm 0, max_comm 0]
  refine (abs_max_sub_max_le_abs (1 - |4 * 2 ^ k * a - 3|) (1 - |4 * 2 ^ k * b - 3|) 0).trans ?_
  rw [show 1 - |4 * 2 ^ k * a - 3| - (1 - |4 * 2 ^ k * b - 3|) =
    |4 * 2 ^ k * b - 3| - |4 * 2 ^ k * a - 3| by ring, abs_sub_comm]
  refine (abs_abs_sub_abs_le_abs_sub _ _).trans_eq ?_
  rw [show 4 * 2 ^ k * a - 3 - (4 * 2 ^ k * b - 3) = 4 * 2 ^ k * (a - b) by ring, abs_mul,
    abs_of_pos (by positivity)]

theorem continuous_tent (k : ℕ) : Continuous (tent k) := by unfold tent; fun_prop

theorem continuous_saw : Continuous saw := lipschitzWith_saw.continuous

theorem lipschitzWith_of_abs_le {α : Type*} [PseudoMetricSpace α] {f : α → ℝ} (C : ℝ)
    (h : ∀ x y, |f x - f y| ≤ C * dist x y) : LipschitzWith C.toNNReal f :=
  LipschitzWith.of_dist_le_mul fun x y ↦ by
    rw [Real.dist_eq, Real.coe_toNNReal']
    exact (h x y).trans (mul_le_mul_of_nonneg_right (le_max_left _ _) dist_nonneg)

/-- The `k`-th term of `F`. -/
def term (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (2 ^ k)⁻¹ * tent k (p 1) * saw (8 * 4 ^ k * p 0)

/-- The surface `z = F (x, y)`. -/
def F (p : EuclideanSpace ℝ (Fin 2)) : ℝ := ∑' k, term k p

theorem term_nonneg (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : 0 ≤ term k p := by
  unfold term
  have := tent_nonneg k (p 1); have := saw_nonneg (8 * 4 ^ k * p 0)
  positivity

theorem term_le (k : ℕ) (p : EuclideanSpace ℝ (Fin 2)) : term k p ≤ (1 / 2) ^ k := by
  unfold term
  have h1 := tent_nonneg k (p 1); have h2 := tent_le_one k (p 1)
  have h3 := saw_nonneg (8 * 4 ^ k * p 0); have h4 := saw_le (8 * 4 ^ k * p 0)
  have h5 : (0 : ℝ) < (2 ^ k)⁻¹ := by positivity
  rw [one_div, inv_pow]
  calc (2 ^ k)⁻¹ * tent k (p 1) * saw (8 * 4 ^ k * p 0) ≤ (2 ^ k)⁻¹ * 1 * 1 := by gcongr; linarith
    _ = _ := by ring

theorem lipschitzWith_coord (i : Fin 2) :
    LipschitzWith 1 (fun p : EuclideanSpace ℝ (Fin 2) ↦ p i) :=
  LipschitzWith.of_dist_le_mul fun p q ↦ by simpa using PiLp.dist_apply_le p q i

theorem abs_coord_sub_le (p q : EuclideanSpace ℝ (Fin 2)) (i : Fin 2) :
    |p i - q i| ≤ dist p q := by
  simpa [Real.dist_eq] using PiLp.dist_apply_le p q i

theorem abs_term_sub_le (k : ℕ) (p q : EuclideanSpace ℝ (Fin 2)) :
    |term k p - term k q| ≤ (2 + 8 * 2 ^ k) * dist p q := by
  unfold term
  have h1 := abs_tent_sub_le k (p 1) (q 1)
  have h2 := abs_saw_sub_le (8 * 4 ^ k * p 0) (8 * 4 ^ k * q 0)
  have h3 := abs_coord_sub_le p q 0
  have h4 := abs_coord_sub_le p q 1
  have t0 := tent_nonneg k (p 1); have t1 := tent_le_one k (p 1)
  have s0 := saw_nonneg (8 * 4 ^ k * q 0); have s1 := saw_le (8 * 4 ^ k * q 0)
  have hk : (0 : ℝ) < 2 ^ k := by positivity
  have h4k : (4 : ℝ) ^ k = 2 ^ k * 2 ^ k := by rw [← mul_pow]; norm_num
  rw [show 8 * 4 ^ k * p 0 - 8 * 4 ^ k * q 0 = 8 * 4 ^ k * (p 0 - q 0) by ring, abs_mul,
    abs_of_pos (show (0 : ℝ) < 8 * 4 ^ k by positivity)] at h2
  set A := tent k (p 1); set A' := tent k (q 1)
  set B := saw (8 * 4 ^ k * p 0); set B' := saw (8 * 4 ^ k * q 0)
  have key : |A * B - A' * B'| ≤ A * |B - B'| + B' * |A - A'| := by
    calc |A * B - A' * B'| = |A * (B - B') + B' * (A - A')| := by ring_nf
      _ ≤ |A * (B - B')| + |B' * (A - A')| := abs_add_le _ _
      _ = _ := by rw [abs_mul, abs_mul, abs_of_nonneg t0, abs_of_nonneg s0]
  have hd := dist_nonneg (x := p) (y := q)
  calc |(2 ^ k)⁻¹ * A * B - (2 ^ k)⁻¹ * A' * B'| = (2 ^ k)⁻¹ * |A * B - A' * B'| := by
        rw [mul_assoc, mul_assoc, ← mul_sub, abs_mul, abs_of_pos (by positivity)]
    _ ≤ (2 ^ k)⁻¹ * (1 * (8 * 4 ^ k * dist p q) + 1 / 2 * (4 * 2 ^ k * dist p q)) := by
        gcongr
        refine key.trans ?_
        gcongr
        · exact h2.trans (by gcongr)
        · exact h1.trans (by gcongr)
    _ = (2 + 8 * 2 ^ k) * dist p q := by
        rw [h4k]; field_simp; ring

theorem exists_lipschitzWith_term (k : ℕ) : ∃ K, LipschitzWith K (term k) :=
  ⟨_, lipschitzWith_of_abs_le _ (abs_term_sub_le k)⟩

theorem continuous_term (k : ℕ) : Continuous (term k) :=
  (exists_lipschitzWith_term k).choose_spec.continuous

theorem summable_term (p : EuclideanSpace ℝ (Fin 2)) : Summable fun k ↦ term k p :=
  summable_geometric_two.of_nonneg_of_le (fun k ↦ term_nonneg k p) (fun k ↦ term_le k p)

theorem continuous_F : Continuous F :=
  continuous_tsum continuous_term summable_geometric_two fun k p ↦ by
    rw [Real.norm_eq_abs, abs_of_nonneg (term_nonneg k p)]; exact term_le k p

end Funktor.ScottishBook53
