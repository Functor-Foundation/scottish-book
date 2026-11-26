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
import FormalConjecturesForMathlib.Analysis.Convex.GaugeNorm

/-!
# A three-parameter family of symmetric octagons (Problem 41)

For `t : Fin 3 → ℝ` the octagon `P t` is the convex hull of `±e₁, ±e₂, ±(-t₁, t₀), ±(6/5, t₂)`
(coordinates of `ℝ²` with the sup norm). Near the base point `t₀ = (1/2, 4/5, 3/2)` (the box
`InBox t`: `|t i - t₀ i| ≤ 1/100`) all eight points are vertices, uniformly exposed by fixed
linear functionals `ψ₀ k` with modulus `1/20`, and pairwise at distance `≥ 12/25`.

The numbers were found and checked beforehand with exact rational arithmetic (a separate script,
not part of this repository and not needed for the proofs below).
-/

namespace ScottishBook41.Octagon

open Set

/-- The base parameters. -/
noncomputable def t₀ : Fin 3 → ℝ := ![1 / 2, 4 / 5, 3 / 2]

/-- The parameter box around `t₀`. -/
def InBox (t : Fin 3 → ℝ) : Prop := ∀ i, |t i - t₀ i| ≤ 1 / 100

/-- First coordinates of the eight vertices. -/
noncomputable def vx (t : Fin 3 → ℝ) : Fin 8 → ℝ := ![1, 0, -t 1, 6 / 5, -1, 0, t 1, -6 / 5]

/-- Second coordinates of the eight vertices. -/
noncomputable def vy (t : Fin 3 → ℝ) : Fin 8 → ℝ := ![0, 1, t 0, t 2, 0, -1, -t 0, -t 2]

/-- The eight vertices: `v₁ = e₁, v₂ = e₂, v₃ = (-t₁, t₀), v₄ = (6/5, t₂)` and their negatives
(indices `0, 1, 2, 3` and `4, 5, 6, 7`). -/
noncomputable def vert (t : Fin 3 → ℝ) (k : Fin 8) : Fin 2 → ℝ := ![vx t k, vy t k]

/-- First coefficients of the exposing functionals. -/
noncomputable def ψa : Fin 8 → ℝ := ![1, -1 / 2, -10 / 13, 10 / 27, -1, 1 / 2, 10 / 13, -10 / 27]

/-- Second coefficients of the exposing functionals. -/
noncomputable def ψb : Fin 8 → ℝ := ![-1 / 5, 1, 10 / 13, 10 / 27, 1 / 5, -1, -10 / 13, -10 / 27]

/-- The functional exposing the vertex `vert t k` (for `t` in the box). -/
noncomputable def ψ₀ (k : Fin 8) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  ψa k • LinearMap.proj 0 + ψb k • LinearMap.proj 1

theorem ψ₀_apply (k : Fin 8) (x : Fin 2 → ℝ) : ψ₀ k x = ψa k * x 0 + ψb k * x 1 := by
  simp [ψ₀]

theorem vert_neg (t : Fin 3 → ℝ) (i : Fin 8) : ∃ j, vert t j = -vert t i := by
  have hx : ∀ i : Fin 8, vx t (i + 4) = -vx t i := by
    intro i; fin_cases i <;> simp [vx] <;> ring
  have hy : ∀ i : Fin 8, vy t (i + 4) = -vy t i := by
    intro i; fin_cases i <;> simp [vy]
  refine ⟨i + 4, ?_⟩
  ext k
  fin_cases k <;> simp [vert, hx, hy]

/-- `a • v` lies in the convex hull of `v` and `-v` for `|a| ≤ 1`. -/
theorem smul_mem_convexHull {s : Set (Fin 2 → ℝ)} {v : Fin 2 → ℝ} (hv : v ∈ convexHull ℝ s)
    (hv' : -v ∈ convexHull ℝ s) {a : ℝ} (ha : |a| ≤ 1) : a • v ∈ convexHull ℝ s := by
  rw [abs_le] at ha
  have := convex_convexHull ℝ s hv hv' (a := (1 + a) / 2) (b := (1 - a) / 2) (by linarith)
    (by linarith) (by ring)
  convert this using 1
  ext i
  simp only [Pi.smul_apply, Pi.add_apply, Pi.neg_apply, smul_eq_mul]
  ring

theorem convexHull_vert_mem_nhds (t : Fin 3 → ℝ) :
    convexHull ℝ (range (vert t)) ∈ nhds (0 : Fin 2 → ℝ) := by
  refine Filter.mem_of_superset (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2)) ?_
  intro x hx
  rw [mem_ball_zero_iff, pi_norm_lt_iff (by norm_num)] at hx
  have hmem : ∀ i, vert t i ∈ convexHull ℝ (range (vert t)) :=
    fun i => subset_convexHull ℝ _ (mem_range_self i)
  have e1 : (2 * x 0) • vert t 0 ∈ convexHull ℝ (range (vert t)) := by
    refine smul_mem_convexHull (hmem 0) ?_ ?_
    · convert hmem 4 using 1; ext k; fin_cases k <;> simp [vert, vx, vy]
    · have := hx 0; rw [Real.norm_eq_abs] at this; rw [abs_mul]; norm_num; linarith
  have e2 : (2 * x 1) • vert t 1 ∈ convexHull ℝ (range (vert t)) := by
    refine smul_mem_convexHull (hmem 1) ?_ ?_
    · convert hmem 5 using 1; ext k; fin_cases k <;> simp [vert, vx, vy]
    · have := hx 1; rw [Real.norm_eq_abs] at this; rw [abs_mul]; norm_num; linarith
  have := convex_convexHull ℝ _ e1 e2 (a := 1 / 2) (b := 1 / 2) (by norm_num) (by norm_num)
    (by norm_num)
  convert this using 1
  ext k
  fin_cases k <;> simp [vert, vx, vy]

/-- Bounds on the parameters in the box. -/
theorem InBox.bounds {t : Fin 3 → ℝ} (ht : InBox t) :
    49 / 100 ≤ t 0 ∧ t 0 ≤ 51 / 100 ∧ 79 / 100 ≤ t 1 ∧ t 1 ≤ 81 / 100 ∧
      149 / 100 ≤ t 2 ∧ t 2 ≤ 151 / 100 := by
  have h0 := abs_le.1 (ht 0)
  have h1 := abs_le.1 (ht 1)
  have h2 := abs_le.1 (ht 2)
  rw [show t₀ 0 = 1 / 2 from rfl] at h0
  rw [show t₀ 1 = 4 / 5 from rfl] at h1
  rw [show t₀ 2 = 3 / 2 from rfl] at h2
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩ <;> linarith [h0.1, h0.2, h1.1, h1.2, h2.1, h2.2]

/-- The sup norm on `Fin 2 → ℝ` is bounded by a common bound of both coordinates. -/
theorem norm_fin_two_le {x : Fin 2 → ℝ} {c : ℝ} (h0 : |x 0| ≤ c) (h1 : |x 1| ≤ c) : ‖x‖ ≤ c := by
  refine (pi_norm_le_iff_of_nonneg ((abs_nonneg _).trans h0)).2 fun i => ?_
  fin_cases i
  · exact h0
  · exact h1

-- 256 small linear inequalities over the parameter box.
set_option maxHeartbeats 4000000 in
theorem sharp_coord {t : Fin 3 → ℝ} (ht : InBox t) (k j : Fin 8) :
    |vx t j - vx t k| ≤ 20 * (ψa k * (vx t k - vx t j) + ψb k * (vy t k - vy t j)) ∧
      |vy t j - vy t k| ≤ 20 * (ψa k * (vx t k - vx t j) + ψb k * (vy t k - vy t j)) := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ht.bounds
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> fin_cases k <;> fin_cases j <;> simp only [vx, vy, ψa, ψb] <;>
    norm_num <;> linarith

/-- **Uniform exposedness.** For `t` in the box, `ψ₀ k` exposes `vert t k` with modulus `1/20`. -/
theorem sharp {t : Fin 3 → ℝ} (ht : InBox t) (k j : Fin 8) :
    ψ₀ k (vert t j) + 1 / 20 * ‖vert t j - vert t k‖ ≤ ψ₀ k (vert t k) := by
  obtain ⟨h0, h1⟩ := sharp_coord ht k j
  have hn : ‖vert t j - vert t k‖ ≤
      20 * (ψa k * (vx t k - vx t j) + ψb k * (vy t k - vy t j)) :=
    norm_fin_two_le (by simpa [vert] using h0) (by simpa [vert] using h1)
  simp only [ψ₀_apply, vert, Matrix.cons_val_zero, Matrix.cons_val_one] at hn ⊢
  linarith

/-- The exposing functionals take values in `[1/2, 2]` at their vertices. -/
theorem ψ₀_vert_self {t : Fin 3 → ℝ} (ht : InBox t) (k : Fin 8) :
    1 / 2 ≤ ψ₀ k (vert t k) ∧ ψ₀ k (vert t k) ≤ 2 := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ht.bounds
  simp only [ψ₀_apply]
  constructor <;> fin_cases k <;> simp [vert, vx, vy, ψa, ψb] <;> linarith

theorem norm_vert_le {t : Fin 3 → ℝ} (ht : InBox t) (j : Fin 8) : ‖vert t j‖ ≤ 2 := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ht.bounds
  rw [pi_norm_le_iff_of_nonneg (by norm_num)]
  intro i
  rw [Real.norm_eq_abs, abs_le]
  constructor <;> fin_cases j <;> fin_cases i <;> simp [vert, vx, vy] <;> linarith

/-- **Separation.** Distinct vertices are at sup-distance `≥ 12/25`. -/
theorem sep {t : Fin 3 → ℝ} (ht : InBox t) {i j : Fin 8} (hij : i ≠ j) :
    12 / 25 ≤ ‖vert t i - vert t j‖ := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ht.bounds
  have h0 : |vx t i - vx t j| ≤ ‖vert t i - vert t j‖ := by
    simpa [Real.norm_eq_abs, vert] using norm_le_pi_norm (vert t i - vert t j) 0
  have h1 : |vy t i - vy t j| ≤ ‖vert t i - vert t j‖ := by
    simpa [Real.norm_eq_abs, vert] using norm_le_pi_norm (vert t i - vert t j) 1
  generalize ‖vert t i - vert t j‖ = N at h0 h1 ⊢
  fin_cases i <;> fin_cases j <;> norm_num [vx, vy] at h0 h1 hij <;>
    first
    | linarith
    | (rw [abs_le] at h0; linarith [h0.1, h0.2])
    | (rw [abs_le] at h1; linarith [h1.1, h1.2])

end ScottishBook41.Octagon
