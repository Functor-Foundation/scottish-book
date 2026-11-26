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
import Funktor.P41.Fin.Base
import Funktor.P41.Octagon
import Mathlib.Logic.Equiv.Fin.Basic

/-!
# The `2n`-parameter family of symmetric polygons (Problem 41, finite-dimensional variant)

For `t : Fin (n * 2) → ℝ` the polygon has the `2 (n + 2)` vertices `± V t k`, `k : Fin (n + 2)`,
where `V t k = V⁰ k + δ t k`: the first `n` base points `V⁰ k` are moved by the free displacement
`δ t k = (t (k, 0), t (k, 1))`, the last two stay fixed (this removes the freedom of `GL(2)`).
The convex hull is a neighbourhood of `0` for every `t`, because it contains the convex hull of
`± V⁰ n, ± V⁰ (n + 1)` (Cramer's rule).
-/

namespace ScottishBook41.Fin

open Set Real

variable {n : ℕ}

/-- The free displacement of the vertex `k` (zero for the last two vertices). -/
noncomputable def δ (t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) : Fin 2 → ℝ :=
  if h : (k : ℕ) < n then fun j => t (finProdFinEquiv (⟨k, h⟩, j)) else 0

/-- The vertices with positive sign. -/
noncomputable def V (t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) : Fin 2 → ℝ := V₀ (n + 2) k + δ t k

/-- The sign attached to a Boolean. -/
def sg (b : Bool) : ℝ := if b then -1 else 1

theorem abs_sg (b : Bool) : |sg b| = 1 := by cases b <;> simp [sg]

theorem sg_mul_self (b : Bool) : sg b * sg b = 1 := by cases b <;> norm_num [sg]

theorem sg_not (b : Bool) : sg (!b) = -sg b := by cases b <;> simp [sg]

/-- All `2 (n + 2)` vertices. -/
noncomputable def vert (t : Fin (n * 2) → ℝ) (i : Bool × Fin (n + 2)) : Fin 2 → ℝ :=
  sg i.1 • V t i.2

theorem vert_neg (t : Fin (n * 2) → ℝ) (i : Bool × Fin (n + 2)) :
    ∃ j, vert t j = -vert t i :=
  ⟨(!i.1, i.2), by simp [vert, sg_not, neg_smul]⟩

theorem δ_of_le (t : Fin (n * 2) → ℝ) {k : Fin (n + 2)} (hk : n ≤ (k : ℕ)) : δ t k = 0 := by
  simp [δ, not_lt.2 hk]

theorem δ_sub (s t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) : δ s k - δ t k = δ (s - t) k := by
  unfold δ
  split_ifs with h
  · ext j; simp
  · simp

theorem norm_δ_le (t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) : ‖δ t k‖ ≤ ‖t‖ := by
  unfold δ
  split_ifs with h
  · refine (pi_norm_le_iff_of_nonneg (norm_nonneg t)).2 fun j => ?_
    exact norm_le_pi_norm t _
  · simp

theorem norm_δ_sub_le (s t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) :
    ‖δ s k - δ t k‖ ≤ dist s t := by
  rw [δ_sub, dist_eq_norm]
  exact norm_δ_le _ _

/-- The parameters are recovered from the displacements. -/
theorem dist_le_of_δ {s t : Fin (n * 2) → ℝ} {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ k, ‖δ s k - δ t k‖ ≤ c) : dist s t ≤ c := by
  refine (dist_pi_le_iff hc).2 fun p => ?_
  obtain ⟨⟨i, j⟩, rfl⟩ := finProdFinEquiv.surjective p
  have hk : ((Fin.castAdd 2 i : Fin (n + 2)) : ℕ) < n := by simp
  have h1 := h (Fin.castAdd 2 i)
  rw [δ_sub] at h1
  have h2 : |δ (s - t) (Fin.castAdd 2 i) j| ≤ c :=
    (abs_coord_le_norm _ j).trans h1
  simp only [δ, hk, dif_pos, Pi.sub_apply] at h2
  rw [Real.dist_eq]
  exact h2

theorem V_sub_V (s t : Fin (n * 2) → ℝ) (k : Fin (n + 2)) : V s k - V t k = δ s k - δ t k := by
  simp [V]

theorem V_of_le (t : Fin (n * 2) → ℝ) {k : Fin (n + 2)} (hk : n ≤ (k : ℕ)) :
    V t k = V₀ (n + 2) k := by
  simp [V, δ_of_le t hk]

theorem norm_V₀_le (m : ℕ) (k : Fin m) : ‖V₀ m k‖ ≤ 1 := by
  refine (pi_norm_le_iff_of_nonneg zero_le_one).2 fun j => ?_
  fin_cases j
  · simpa [V₀, Real.norm_eq_abs] using abs_cos_le_one (θ m k)
  · simpa [V₀, Real.norm_eq_abs] using abs_sin_le_one (θ m k)

theorem norm_vert_sub_le (t : Fin (n * 2) → ℝ) (i : Bool × Fin (n + 2)) :
    ‖vert t i - sg i.1 • V₀ (n + 2) i.2‖ ≤ ‖t‖ := by
  rw [vert, V, smul_add, add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_sg, one_mul]
  exact norm_δ_le t i.2

theorem norm_vert_le (t : Fin (n * 2) → ℝ) (i : Bool × Fin (n + 2)) :
    ‖vert t i‖ ≤ 1 + ‖t‖ := by
  have h := norm_vert_sub_le t i
  have h0 : ‖sg i.1 • V₀ (n + 2) i.2‖ ≤ 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_sg, one_mul]; exact norm_V₀_le _ _
  calc ‖vert t i‖ = ‖(vert t i - sg i.1 • V₀ (n + 2) i.2) + sg i.1 • V₀ (n + 2) i.2‖ := by
        rw [sub_add_cancel]
    _ ≤ _ := norm_add_le _ _
    _ ≤ 1 + ‖t‖ := by linarith

/- ### Cramer's rule in the plane -/

theorem det2_self (x : Fin 2 → ℝ) : det2 x x = 0 := by simp [det2]; ring

theorem det2_comm (x y : Fin 2 → ℝ) : det2 x y = -det2 y x := by simp [det2]; ring

/-- **Cramer's rule.** -/
theorem cramer {a b : Fin 2 → ℝ} (h : det2 a b ≠ 0) (x : Fin 2 → ℝ) :
    x = (det2 x b / det2 a b) • a + (det2 a x / det2 a b) • b := by
  ext j
  have h' : a 0 * b 1 - a 1 * b 0 ≠ 0 := h
  fin_cases j <;> simp only [det2, Pi.add_apply, Pi.smul_apply, smul_eq_mul] <;>
    rw [div_mul_eq_mul_div, div_mul_eq_mul_div, ← add_div, eq_div_iff h'] <;> simp <;> ring

theorem abs_det2_le (x y : Fin 2 → ℝ) : |det2 x y| ≤ 2 * (‖x‖ * ‖y‖) := by
  have h := abs_det2_sub_le x y 0 0
  simpa [det2] using h

/- ### The convex hull is a neighbourhood of `0` -/

/-- The first fixed vertex. -/
def k₀ (n : ℕ) : Fin (n + 2) := ⟨n, by omega⟩

/-- The second fixed vertex. -/
def k₁ (n : ℕ) : Fin (n + 2) := ⟨n + 1, by omega⟩

theorem k₀_ne_k₁ (n : ℕ) : k₀ n ≠ k₁ n := by simp [k₀, k₁, Fin.ext_iff]

/-- The determinant of the two fixed vertices. -/
noncomputable def D₀ (n : ℕ) : ℝ := det2 (V₀ (n + 2) (k₀ n)) (V₀ (n + 2) (k₁ n))

theorem abs_D₀_pos (n : ℕ) : 0 < |D₀ n| := abs_det2_V₀_pos (k₀_ne_k₁ n)

theorem V_k₀ (t : Fin (n * 2) → ℝ) : V t (k₀ n) = V₀ (n + 2) (k₀ n) :=
  V_of_le t (by simp [k₀])

theorem V_k₁ (t : Fin (n * 2) → ℝ) : V t (k₁ n) = V₀ (n + 2) (k₁ n) :=
  V_of_le t (by simp [k₁])

theorem convexHull_vert_mem_nhds (t : Fin (n * 2) → ℝ) :
    convexHull ℝ (range (vert t)) ∈ nhds (0 : Fin 2 → ℝ) := by
  set a := V₀ (n + 2) (k₀ n)
  set b := V₀ (n + 2) (k₁ n)
  set D := D₀ n with hD
  have hDpos := abs_D₀_pos n
  have hD0 : D ≠ 0 := abs_pos.1 hDpos
  have hmem : ∀ i, vert t i ∈ convexHull ℝ (range (vert t)) :=
    fun i => subset_convexHull ℝ _ (mem_range_self i)
  have ha : vert t (false, k₀ n) = a := by simp [vert, sg, V_k₀, a]
  have ha' : vert t (true, k₀ n) = -a := by simp [vert, sg, V_k₀, a]
  have hb : vert t (false, k₁ n) = b := by simp [vert, sg, V_k₁, b]
  have hb' : vert t (true, k₁ n) = -b := by simp [vert, sg, V_k₁, b]
  have hna : ‖a‖ ≤ 1 := norm_V₀_le _ _
  have hnb : ‖b‖ ≤ 1 := norm_V₀_le _ _
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by positivity : 0 < |D| / 4)) ?_
  intro x hx
  rw [mem_ball_zero_iff] at hx
  have hx0 := norm_nonneg x
  have key : ∀ y : Fin 2 → ℝ, ‖y‖ ≤ 1 → |2 * (det2 x y / D)| ≤ 1 := by
    intro y hy
    rw [abs_mul, abs_div, abs_two]
    have h1 := abs_det2_le x y
    have h2 : |det2 x y| ≤ 2 * ‖x‖ := h1.trans (by nlinarith [norm_nonneg y])
    rw [mul_div_assoc', div_le_one hDpos]
    linarith
  have key' : |2 * (det2 a x / D)| ≤ 1 := by
    rw [det2_comm, neg_div, mul_neg, abs_neg]
    exact key a hna
  have e1 : (2 * (det2 x b / D)) • a ∈ convexHull ℝ (range (vert t)) := by
    refine Octagon.smul_mem_convexHull (ha ▸ hmem _) (ha' ▸ hmem _) (key b hnb)
  have e2 : (2 * (det2 a x / D)) • b ∈ convexHull ℝ (range (vert t)) := by
    refine Octagon.smul_mem_convexHull (hb ▸ hmem _) (hb' ▸ hmem _) key'
  have := convex_convexHull ℝ _ e1 e2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  convert this using 1
  have hc := cramer (a := a) (b := b) hD0 x
  rw [show det2 a b = D from rfl] at hc
  conv_lhs => rw [hc]
  simp only [smul_smul]
  congr 1 <;> congr 1 <;> ring

end ScottishBook41.Fin
