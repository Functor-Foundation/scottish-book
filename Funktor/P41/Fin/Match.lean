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
import Funktor.P41.Fin.Family
import FormalConjecturesForMathlib.Order.Preorder.FiniteLowerBound

/-!
# Uniform exposedness and vertex matching (Problem 41, finite-dimensional variant)

The base vertices `u i = ± V⁰ k` are `2 (n + 2)` distinct points of the unit circle; the
functional `ψ i = ⟨u i, ·⟩` exposes `u i` with modulus `g₀ / 2`, where `g₀ > 0` is a lower bound
for the distances between distinct base vertices (taken from the finiteness of the configuration,
no numerics). For parameters of norm `≤ r` with `r` small in terms of `g₀`, the moved vertices
stay exposed with modulus `g₀ / 4`, and the gauge lemma `exists_norm_sub_le_of_gauge` sends every
vertex of the target close to the image of a vertex of the source (`exists_match`).
-/

namespace ScottishBook41.Fin

open Set Real

variable (n : ℕ)

/-- The base vertices. -/
noncomputable def u (i : Bool × Fin (n + 2)) : Fin 2 → ℝ := sg i.1 • V₀ (n + 2) i.2

/-- The functional exposing the base vertex `u i`. -/
noncomputable def ψ (i : Bool × Fin (n + 2)) : (Fin 2 → ℝ) →ₗ[ℝ] ℝ :=
  u n i 0 • LinearMap.proj 0 + u n i 1 • LinearMap.proj 1

variable {n}

theorem ψ_apply (i : Bool × Fin (n + 2)) (x : Fin 2 → ℝ) :
    ψ n i x = u n i 0 * x 0 + u n i 1 * x 1 := by
  simp [ψ]

theorem u_sq (i : Bool × Fin (n + 2)) : u n i 0 ^ 2 + u n i 1 ^ 2 = 1 := by
  have h := sg_mul_self i.1
  simp only [u, V₀, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one]
  have := sin_sq_add_cos_sq (θ (n + 2) i.2)
  nlinarith

theorem u_injective : Function.Injective (u n) := by
  rintro ⟨b, k⟩ ⟨c, l⟩ h
  by_cases hkl : k = l
  · subst hkl
    by_contra hne
    have hbc : b ≠ c := fun hbc => hne (by rw [hbc])
    have h1 : sg c = -sg b := by cases b <;> cases c <;> simp_all [sg]
    have h0 := u_sq (n := n) (b, k)
    have h2 : u n (b, k) = -u n (b, k) := by
      conv_rhs => rw [h]
      simp [u, h1, neg_smul]
    have e0 : u n (b, k) 0 = 0 := by have := congr_fun h2 0; simp at this; linarith
    have e1 : u n (b, k) 1 = 0 := by have := congr_fun h2 1; simp at this; linarith
    rw [e0, e1] at h0
    norm_num at h0
  · exfalso
    have hpos := abs_det2_V₀_pos hkl
    have hV : V₀ (n + 2) k = (sg b * sg c) • V₀ (n + 2) l := by
      have := congr_arg (sg b • ·) h
      simp only [u, smul_smul, sg_mul_self, one_smul] at this
      exact this
    rw [hV] at hpos
    have h0 : det2 ((sg b * sg c) • V₀ (n + 2) l) (V₀ (n + 2) l) = 0 := by
      simp only [det2, Pi.smul_apply, smul_eq_mul]; ring
    rw [h0, abs_zero] at hpos
    exact lt_irrefl _ hpos

theorem ψ_self (i : Bool × Fin (n + 2)) : ψ n i (u n i) = 1 := by
  rw [ψ_apply]; nlinarith [u_sq i]

theorem abs_u_le (i : Bool × Fin (n + 2)) (j : Fin 2) : |u n i j| ≤ 1 := by
  have := u_sq i
  rw [abs_le]
  fin_cases j <;> simp <;> constructor <;> nlinarith [sq_nonneg (u n i 0), sq_nonneg (u n i 1)]

theorem abs_ψ_le (i : Bool × Fin (n + 2)) (x : Fin 2 → ℝ) : |ψ n i x| ≤ 2 * ‖x‖ := by
  rw [ψ_apply]
  have h0 := abs_u_le i 0
  have h1 := abs_u_le i 1
  have c0 := abs_coord_le_norm x 0
  have c1 := abs_coord_le_norm x 1
  calc |u n i 0 * x 0 + u n i 1 * x 1| ≤ |u n i 0| * |x 0| + |u n i 1| * |x 1| := by
        rw [← abs_mul, ← abs_mul]; exact abs_add_le _ _
    _ ≤ 1 * ‖x‖ + 1 * ‖x‖ := by gcongr
    _ = 2 * ‖x‖ := by ring

/-- The sup norm in the plane is at most the Euclidean norm. -/
theorem norm_sq_le (x : Fin 2 → ℝ) : ‖x‖ ^ 2 ≤ x 0 ^ 2 + x 1 ^ 2 := by
  have h : ‖x‖ ≤ √(x 0 ^ 2 + x 1 ^ 2) := by
    refine (pi_norm_le_iff_of_nonneg (sqrt_nonneg _)).2 fun j => ?_
    rw [Real.norm_eq_abs]
    fin_cases j
    · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (x 1)])
    · exact Real.abs_le_sqrt (by simp; nlinarith [sq_nonneg (x 0)])
  calc ‖x‖ ^ 2 ≤ √(x 0 ^ 2 + x 1 ^ 2) ^ 2 := by gcongr
    _ = _ := sq_sqrt (by positivity)

variable (n) in
theorem exists_gap : ∃ g > 0, ∀ i j : Bool × Fin (n + 2), i ≠ j → g ≤ ‖u n i - u n j‖ :=
  Finite.exists_pos_forall_le (fun p : (Bool × Fin (n + 2)) × (Bool × Fin (n + 2)) =>
      ‖u n p.1 - u n p.2‖) (fun p => p.1 ≠ p.2)
    (fun _ hp => norm_pos_iff.2 (sub_ne_zero.2 fun h => hp (u_injective h))) |>.imp
    fun _ ⟨hg, h⟩ => ⟨hg, fun i j hij => h (i, j) hij⟩

variable (n) in
/-- A positive lower bound for the distances between distinct base vertices. -/
noncomputable def g₀ : ℝ := (exists_gap n).choose

theorem g₀_pos : 0 < g₀ n := (exists_gap n).choose_spec.1

theorem g₀_le {i j : Bool × Fin (n + 2)} (hij : i ≠ j) : g₀ n ≤ ‖u n i - u n j‖ :=
  (exists_gap n).choose_spec.2 i j hij

/-- **Exposedness at the base.** -/
theorem ψ_u_le (i j : Bool × Fin (n + 2)) :
    ψ n i (u n j) + g₀ n / 2 * ‖u n j - u n i‖ ≤ 1 := by
  set N := ‖u n j - u n i‖ with hN
  have hS := norm_sq_le (u n j - u n i)
  simp only [Pi.sub_apply] at hS
  have hgN : g₀ n * N ≤ N ^ 2 := by
    by_cases hij : j = i
    · simp [hN, hij]
    · have := g₀_le hij
      nlinarith [norm_nonneg (u n j - u n i)]
  have hi := u_sq i
  have hj := u_sq j
  rw [ψ_apply]
  nlinarith

theorem norm_u_sub_le (t : Fin (n * 2) → ℝ) (i : Bool × Fin (n + 2)) :
    ‖vert t i - u n i‖ ≤ ‖t‖ :=
  norm_vert_sub_le t i

/-- The smallness condition on the radius of the parameter ball. -/
def Small (n : ℕ) (r : ℝ) : Prop := 0 ≤ r ∧ r ≤ 1 / 4 ∧ (4 + g₀ n / 2) * r ≤ g₀ n ^ 2 / 4

/-- **Exposedness after moving the vertices.** -/
theorem ψ_vert_le {r : ℝ} (hr : Small n r) {t : Fin (n * 2) → ℝ} (ht : ‖t‖ ≤ r)
    (i j : Bool × Fin (n + 2)) :
    ψ n i (vert t j) + g₀ n / 4 * ‖vert t j - vert t i‖ ≤ ψ n i (vert t i) := by
  by_cases hij : j = i
  · simp [hij]
  obtain ⟨hr0, -, hr⟩ := hr
  have hg := g₀_pos (n := n)
  have hN₀ := g₀_le hij
  have hj := (norm_u_sub_le t j).trans ht
  have hi := (norm_u_sub_le t i).trans ht
  have e1 : ψ n i (vert t j) ≤ ψ n i (u n j) + 2 * r := by
    have := (abs_le.1 (abs_ψ_le i (vert t j - u n j))).2
    rw [map_sub] at this
    linarith
  have e2 : 1 - 2 * r ≤ ψ n i (vert t i) := by
    have := (abs_le.1 (abs_ψ_le i (vert t i - u n i))).1
    rw [map_sub, ψ_self] at this
    linarith
  have e3 : ‖vert t j - vert t i‖ ≤ ‖u n j - u n i‖ + 2 * r := by
    have : vert t j - vert t i = (u n j - u n i) + (vert t j - u n j) - (vert t i - u n i) := by
      abel
    have h1 := norm_sub_le (u n j - u n i + (vert t j - u n j)) (vert t i - u n i)
    have h2 := norm_add_le (u n j - u n i) (vert t j - u n j)
    rw [this]
    linarith
  have e4 := ψ_u_le i j
  rw [norm_sub_rev (u n j)] at e4 hN₀
  rw [norm_sub_rev (u n j)] at e3
  nlinarith

/-- Distinct moved vertices stay apart. -/
theorem norm_vert_sub_vert {r : ℝ} {t : Fin (n * 2) → ℝ} (ht : ‖t‖ ≤ r)
    {i j : Bool × Fin (n + 2)} (hij : i ≠ j) : g₀ n - 2 * r ≤ ‖vert t i - vert t j‖ := by
  have hN₀ := g₀_le hij
  have hj := (norm_u_sub_le t j).trans ht
  have hi := (norm_u_sub_le t i).trans ht
  have : u n i - u n j = (vert t i - vert t j) - (vert t i - u n i) + (vert t j - u n j) := by
    abel
  have h := norm_add_le ((vert t i - vert t j) - (vert t i - u n i)) (vert t j - u n j)
  rw [← this] at h
  have h' := norm_sub_le (vert t i - vert t j) (vert t i - u n i)
  linarith

variable (n) in
/-- The matching constant. -/
noncomputable def A : ℝ := 2 + 8 / g₀ n

theorem A_pos : 0 < A n := by
  have := g₀_pos (n := n); unfold A; positivity

/-- **Vertex matching.** Every vertex of the target polygon is close to the image of a vertex of
the source polygon under an almost isometry `T`. -/
theorem exists_match {r : ℝ} (hr : Small n r) {s t : Fin (n * 2) → ℝ} (ht : ‖t‖ ≤ r)
    (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (h₁ : ∀ x, gauge (convexHull ℝ (range (vert s))) x ≤
      gauge (convexHull ℝ (range (vert t))) (T x))
    (h₂ : ∀ x, gauge (convexHull ℝ (range (vert t))) (T x) ≤
      μ * gauge (convexHull ℝ (range (vert s))) x)
    (i : Bool × Fin (n + 2)) :
    ∃ j, ‖T (vert s j) - vert t i‖ ≤ (μ - 1) * A n := by
  have hg := g₀_pos (n := n)
  have hr0 := hr.1
  have hr4 := hr.2.1
  set p := ψ n i (vert t i) with hpdef
  have hp1 : 1 / 2 ≤ p := by
    have := (abs_le.1 (abs_ψ_le i (vert t i - u n i))).1
    rw [map_sub, ψ_self] at this
    have := (norm_u_sub_le t i).trans ht
    linarith
  have hp2 : p ≤ 2 := by
    have := (abs_le.1 (abs_ψ_le i (vert t i - u n i))).2
    rw [map_sub, ψ_self] at this
    have := (norm_u_sub_le t i).trans ht
    linarith
  have hp : 0 < p := by linarith
  have hψk : (p⁻¹ • ψ n i) (vert t i) = 1 := by
    simp only [LinearMap.smul_apply, smul_eq_mul, ← hpdef]
    exact inv_mul_cancel₀ hp.ne'
  have hψ : ∀ j, (p⁻¹ • ψ n i) (vert t j) + g₀ n / 8 * ‖vert t j - vert t i‖ ≤ 1 := by
    intro j
    have h := ψ_vert_le hr ht i j
    have hn := norm_nonneg (vert t j - vert t i)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← hpdef] at h
    have : p⁻¹ * ψ n i (vert t j) = ψ n i (vert t j) / p := by rw [inv_mul_eq_div]
    rw [this, div_add' _ _ _ hp.ne', div_le_one hp]
    have := mul_le_mul_of_nonneg_left hp2 (by positivity : 0 ≤ g₀ n / 8 * ‖vert t j - vert t i‖)
    nlinarith
  obtain ⟨j, hj⟩ := exists_norm_sub_le_of_gauge (vert t) (vert s) (convexHull_vert_mem_nhds t)
    (convexHull_vert_mem_nhds s) T hμ h₁ h₂ (p⁻¹ • ψ n i) (by positivity : 0 < g₀ n / 8) hψk hψ
    (fun j => (norm_vert_le t j).trans (by linarith : 1 + ‖t‖ ≤ 2))
  refine ⟨j, hj.trans (le_of_eq ?_)⟩
  unfold A
  field_simp

end ScottishBook41.Fin
