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
import Funktor.P41.Octagon

/-!
# Almost isometries of the octagons match their vertices (Problem 41)

Let `s, t` be in the parameter box and let `T` be linear with
`gauge (P s) x ≤ gauge (P t) (T x) ≤ μ * gauge (P s) x`, `μ ≤ 1 + 1/1000`. Then there is a map
`τ : Fin 8 → Fin 8` with `‖T (vert s j) - vert t (τ j)‖ ≤ 42 * (μ - 1)` for every `j`: every vertex
of `P s` goes close to a vertex of `P t` (`exists_vertex_map`). Linearity of `T` on
`v₃ = -s₁ e₁ + s₀ e₂` and `v₄ = (6/5) e₁ + s₂ e₂` leaves only `τ = ±id` on the first four vertices
(`index_cases`; a finite check with integers at the base point, `check`, by `decide`), and then
`dist s t ≤ 200 * (μ - 1)` (`separated`).
-/

namespace ScottishBook41.Octagon

open Set

/-- The octagon with parameters `t`. -/
noncomputable abbrev P (t : Fin 3 → ℝ) : Set (Fin 2 → ℝ) := convexHull ℝ (range (vert t))

/-- Every vertex of `P t` is close to the image of a vertex of `P s`. -/
theorem exists_match {s t : Fin 3 → ℝ} (ht : InBox t) (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    {μ : ℝ} (hμ : 0 < μ) (h₁ : ∀ x, gauge (P s) x ≤ gauge (P t) (T x))
    (h₂ : ∀ x, gauge (P t) (T x) ≤ μ * gauge (P s) x) (k : Fin 8) :
    ∃ j, ‖T (vert s j) - vert t k‖ ≤ 42 * (μ - 1) := by
  obtain ⟨hp1, hp2⟩ := ψ₀_vert_self ht k
  set p := ψ₀ k (vert t k) with hpdef
  have hp : 0 < p := by linarith
  have hψk : (p⁻¹ • ψ₀ k) (vert t k) = 1 := by
    simp only [LinearMap.smul_apply, smul_eq_mul, ← hpdef]
    exact inv_mul_cancel₀ hp.ne'
  have hψ : ∀ j, (p⁻¹ • ψ₀ k) (vert t j) + 1 / 40 * ‖vert t j - vert t k‖ ≤ 1 := by
    intro j
    have h := sharp ht k j
    have hn := norm_nonneg (vert t j - vert t k)
    simp only [LinearMap.smul_apply, smul_eq_mul]
    rw [← hpdef] at h
    have : p⁻¹ * ψ₀ k (vert t j) = ψ₀ k (vert t j) / p := by rw [inv_mul_eq_div]
    rw [this, div_add' _ _ _ hp.ne', div_le_one hp]
    nlinarith
  obtain ⟨j, hj⟩ := exists_norm_sub_le_of_gauge (vert t) (vert s) (convexHull_vert_mem_nhds t)
    (convexHull_vert_mem_nhds s) T hμ h₁ h₂ (p⁻¹ • ψ₀ k) (by norm_num : (0 : ℝ) < 1 / 40) hψk hψ
    (norm_vert_le ht)
  refine ⟨j, hj.trans (le_of_eq ?_)⟩
  norm_num
  ring

/-- **Vertex matching.** For `μ ≤ 1 + 1/1000` every vertex of `P s` goes close to a vertex of
`P t`. -/
theorem exists_vertex_map {s t : Fin 3 → ℝ} (ht : InBox t) (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ))
    {μ : ℝ} (hμ : 0 < μ) (hμη : μ - 1 ≤ 1 / 1000) (h₁ : ∀ x, gauge (P s) x ≤ gauge (P t) (T x))
    (h₂ : ∀ x, gauge (P t) (T x) ≤ μ * gauge (P s) x) :
    ∃ τ : Fin 8 → Fin 8, ∀ j, ‖T (vert s j) - vert t (τ j)‖ ≤ 42 * (μ - 1) := by
  choose σ hσ using exists_match ht T hμ h₁ h₂
  have hinj : Function.Injective σ := by
    intro k k' hkk'
    by_contra hne
    have h := sep ht hne
    have h1 := hσ k
    have h2 := hσ k'
    rw [hkk'] at h1
    have : ‖vert t k - vert t k'‖ ≤ ‖T (vert s (σ k')) - vert t k'‖ +
        ‖T (vert s (σ k')) - vert t k‖ := by
      rw [norm_sub_rev (T (vert s (σ k'))) (vert t k), add_comm]
      exact norm_sub_le_norm_sub_add_norm_sub (vert t k) (T (vert s (σ k'))) (vert t k')
    linarith
  let e := Equiv.ofBijective σ (Finite.injective_iff_bijective.1 hinj)
  refine ⟨e.symm, fun j => ?_⟩
  have := hσ (e.symm j)
  have hj : σ (e.symm j) = j := e.apply_symm_apply j
  rwa [hj] at this

/- ### Excluding the wrong matchings (an integer computation at the base point) -/

/-- First coordinates of the base vertices, times `10`. -/
def Vx : Fin 8 → ℤ := ![10, 0, -8, 12, -10, 0, 8, -12]

/-- Second coordinates of the base vertices, times `10`. -/
def Vy : Fin 8 → ℤ := ![0, 10, 5, 15, 0, -10, -5, -15]

/-- Integer closeness test (scaled by `100`). -/
def near (x y : ℤ) : Bool := (x.natAbs < 25) && (y.natAbs < 25)

set_option maxRecDepth 100000 in
/-- At the base octagon, only `τ = id` and `τ = -id` are compatible with linearity on the first
four vertices. -/
theorem check : ∀ i0 i1 i2 i3 : Fin 8,
    near (10 * Vx i2 - (-8 * Vx i0 + 5 * Vx i1)) (10 * Vy i2 - (-8 * Vy i0 + 5 * Vy i1)) = true →
    near (10 * Vx i3 - (12 * Vx i0 + 15 * Vx i1)) (10 * Vy i3 - (12 * Vy i0 + 15 * Vy i1)) = true →
    (i0 = 0 ∧ i1 = 1 ∧ i2 = 2 ∧ i3 = 3) ∨ (i0 = 4 ∧ i1 = 5 ∧ i2 = 6 ∧ i3 = 7) := by
  decide

theorem vx_t₀ (i : Fin 8) : vx t₀ i = (Vx i : ℝ) / 10 := by
  fin_cases i <;> simp [vx, Vx, t₀] <;> norm_num

theorem vy_t₀ (i : Fin 8) : vy t₀ i = (Vy i : ℝ) / 10 := by
  fin_cases i <;> simp [vy, Vy, t₀] <;> norm_num

theorem vx_near {t : Fin 3 → ℝ} (ht : InBox t) (i : Fin 8) :
    |vx t i - vx t₀ i| ≤ 1 / 100 ∧ |vx t i| ≤ 2 := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ht.bounds
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> fin_cases i <;> simp [vx, t₀] <;> linarith

theorem vy_near {t : Fin 3 → ℝ} (ht : InBox t) (i : Fin 8) :
    |vy t i - vy t₀ i| ≤ 1 / 100 ∧ |vy t i| ≤ 2 := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := ht.bounds
  rw [abs_le, abs_le]
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> fin_cases i <;> simp [vy, t₀] <;> linarith

/-- Moving a linear relation `p ≈ σ₁ α + σ₀ β` to nearby data. -/
theorem lin_approx {p p₀ α α₀ β β₀ σ₁ σ₀ c₁ c₀ e r : ℝ} (h : |p - (σ₁ * α + σ₀ * β)| ≤ e)
    (hp : |p - p₀| ≤ r) (hα : |α - α₀| ≤ r) (hβ : |β - β₀| ≤ r) (hα2 : |α| ≤ 2) (hβ2 : |β| ≤ 2)
    (h₁ : |σ₁ - c₁| ≤ r) (h₀ : |σ₀ - c₀| ≤ r) (hc₁ : |c₁| ≤ 2) (hc₀ : |c₀| ≤ 2) :
    |p₀ - (c₁ * α₀ + c₀ * β₀)| ≤ e + 9 * r := by
  have hid : p₀ - (c₁ * α₀ + c₀ * β₀) = (p - (σ₁ * α + σ₀ * β)) - (p - p₀) + (σ₁ - c₁) * α +
      c₁ * (α - α₀) + (σ₀ - c₀) * β + c₀ * (β - β₀) := by ring
  have hr : 0 ≤ r := (abs_nonneg _).trans hp
  have t1 : |(σ₁ - c₁) * α| ≤ 2 * r := by
    rw [abs_mul]; nlinarith [abs_nonneg (σ₁ - c₁), abs_nonneg α]
  have t2 : |c₁ * (α - α₀)| ≤ 2 * r := by
    rw [abs_mul]; nlinarith [abs_nonneg c₁, abs_nonneg (α - α₀)]
  have t3 : |(σ₀ - c₀) * β| ≤ 2 * r := by
    rw [abs_mul]; nlinarith [abs_nonneg (σ₀ - c₀), abs_nonneg β]
  have t4 : |c₀ * (β - β₀)| ≤ 2 * r := by
    rw [abs_mul]; nlinarith [abs_nonneg c₀, abs_nonneg (β - β₀)]
  rw [hid]
  calc _ ≤ |p - (σ₁ * α + σ₀ * β)| + |p - p₀| + |(σ₁ - c₁) * α| + |c₁ * (α - α₀)| +
        |(σ₀ - c₀) * β| + |c₀ * (β - β₀)| := by
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        refine (abs_add_le _ _).trans ?_
        gcongr
        exact abs_sub _ _
    _ ≤ e + 9 * r := by linarith

/-- From a real bound `< 1/4` at the base to the integer test. -/
theorem natAbs_lt_of_abs_le {X : ℤ} {x e : ℝ} (hX : (X : ℝ) = 100 * x) (hx : |x| ≤ e)
    (he : e < 1 / 4) : X.natAbs < 25 := by
  have h : |(X : ℝ)| < 25 := by rw [hX, abs_mul]; norm_num; linarith
  rw [← Int.cast_abs] at h
  have h' : |X| < 25 := by exact_mod_cast h
  have := abs_lt.1 h'
  omega

/-- **Only `±id` survive.** If the images of the vertices `e₁, e₂` of `P s` are near the vertices
`a, b` of `P t` and the linear relations for `v₃, v₄` hold up to `1/20` and `1/10`, then
`(a, b, c, d) = ±(0, 1, 2, 3)` as indices. -/
theorem index_cases {s t : Fin 3 → ℝ} (hs : InBox s) (ht : InBox t) (a b c d : Fin 8)
    (hc : ‖vert t c - ((-s 1) • vert t a + s 0 • vert t b)‖ ≤ 1 / 20)
    (hd : ‖vert t d - ((6 / 5 : ℝ) • vert t a + s 2 • vert t b)‖ ≤ 1 / 10) :
    (a = 0 ∧ b = 1 ∧ c = 2 ∧ d = 3) ∨ (a = 4 ∧ b = 5 ∧ c = 6 ∧ d = 7) := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := hs.bounds
  have hs0 : |s 0 - 1 / 2| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith
  have hs1 : |-s 1 - -(4 / 5)| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith
  have hs2 : |s 2 - 3 / 2| ≤ 1 / 100 := by rw [abs_le]; constructor <;> linarith
  have h65 : |(6 / 5 : ℝ) - 6 / 5| ≤ 1 / 100 := by norm_num
  have coord : ∀ (x : Fin 2 → ℝ) (e : ℝ), ‖x‖ ≤ e → |x 0| ≤ e ∧ |x 1| ≤ e := fun x e h =>
    ⟨(show |x 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0).trans h,
     (show |x 1| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1).trans h⟩
  obtain ⟨hc0, hc1⟩ := coord _ _ hc
  obtain ⟨hd0, hd1⟩ := coord _ _ hd
  simp only [vert, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one] at hc0 hc1 hd0 hd1
  have A0 := lin_approx hc0 (vx_near ht c).1 (vx_near ht a).1 (vx_near ht b).1 (vx_near ht a).2
    (vx_near ht b).2 hs1 hs0 (by norm_num) (by norm_num)
  have A1 := lin_approx hc1 (vy_near ht c).1 (vy_near ht a).1 (vy_near ht b).1 (vy_near ht a).2
    (vy_near ht b).2 hs1 hs0 (by norm_num) (by norm_num)
  have B0 := lin_approx hd0 (vx_near ht d).1 (vx_near ht a).1 (vx_near ht b).1 (vx_near ht a).2
    (vx_near ht b).2 h65 hs2 (by norm_num) (by norm_num)
  have B1 := lin_approx hd1 (vy_near ht d).1 (vy_near ht a).1 (vy_near ht b).1 (vy_near ht a).2
    (vy_near ht b).2 h65 hs2 (by norm_num) (by norm_num)
  rw [vx_t₀, vx_t₀, vx_t₀] at A0
  rw [vy_t₀, vy_t₀, vy_t₀] at A1
  rw [vx_t₀, vx_t₀, vx_t₀] at B0
  rw [vy_t₀, vy_t₀, vy_t₀] at B1
  refine check a b c d ?_ ?_
  · simp only [near, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨natAbs_lt_of_abs_le (by push_cast; ring) A0 (by norm_num),
      natAbs_lt_of_abs_le (by push_cast; ring) A1 (by norm_num)⟩
  · simp only [near, Bool.and_eq_true, decide_eq_true_eq]
    exact ⟨natAbs_lt_of_abs_le (by push_cast; ring) B0 (by norm_num),
      natAbs_lt_of_abs_le (by push_cast; ring) B1 (by norm_num)⟩

/- ### The separation estimate -/

theorem norm_comb_le {E : Type*} [SeminormedAddCommGroup E] [NormedSpace ℝ E] {x y u v w : E}
    {α β ε : ℝ} (hx : ‖x - u‖ ≤ ε) (hy : ‖y - v‖ ≤ ε) (hz : ‖w - (α • x + β • y)‖ ≤ ε) :
    ‖w - (α • u + β • v)‖ ≤ (1 + |α| + |β|) * ε := by
  have hid : w - (α • u + β • v) = (w - (α • x + β • y)) + α • (x - u) + β • (y - v) := by
    simp only [smul_sub]; abel
  rw [hid]
  have h1 : ‖α • (x - u)‖ ≤ |α| * ε := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hx (abs_nonneg _)
  have h2 : ‖β • (y - v)‖ ≤ |β| * ε := by
    rw [norm_smul, Real.norm_eq_abs]; exact mul_le_mul_of_nonneg_left hy (abs_nonneg _)
  calc _ ≤ ‖w - (α • x + β • y)‖ + ‖α • (x - u)‖ + ‖β • (y - v)‖ := norm_add₃_le
    _ ≤ (1 + |α| + |β|) * ε := by linarith

theorem vert_two (s : Fin 3 → ℝ) : vert s 2 = (-s 1) • vert s 0 + s 0 • vert s 1 := by
  ext i; fin_cases i <;> simp [vert, vx, vy]

theorem vert_three (s : Fin 3 → ℝ) : vert s 3 = (6 / 5 : ℝ) • vert s 0 + s 2 • vert s 1 := by
  ext i; fin_cases i <;> simp [vert, vx, vy]

/-- **Separation of the octagon family.** For `s, t` in the box, every linear `T` with
`gauge (P s) x ≤ gauge (P t) (T x) ≤ μ * gauge (P s) x` has `dist s t ≤ 200 * (μ - 1)`. -/
theorem separated {s t : Fin 3 → ℝ} (hs : InBox s) (ht : InBox t)
    (T : (Fin 2 → ℝ) →ₗ[ℝ] (Fin 2 → ℝ)) {μ : ℝ} (hμ : 0 < μ)
    (h₁ : ∀ x, gauge (P s) x ≤ gauge (P t) (T x))
    (h₂ : ∀ x, gauge (P t) (T x) ≤ μ * gauge (P s) x) :
    dist s t ≤ 200 * (μ - 1) := by
  obtain ⟨a0, a1, b0, b1, c0, c1⟩ := hs.bounds
  obtain ⟨a0', a1', b0', b1', c0', c1'⟩ := ht.bounds
  rcases lt_or_ge (1 / 2000) (μ - 1) with hbig | hsmall
  · refine (dist_pi_le_iff (by linarith)).2 fun i => ?_
    rw [Real.dist_eq, abs_le]
    fin_cases i <;> simp <;> constructor <;> linarith
  have hμ1 : 0 ≤ μ - 1 := by
    obtain ⟨j, hj⟩ := exists_match ht T hμ h₁ h₂ 0
    linarith [norm_nonneg (T (vert s j) - vert t 0)]
  obtain ⟨τ, hτ⟩ := exists_vertex_map ht T hμ (by linarith) h₁ h₂
  set ε := 42 * (μ - 1) with hε
  have hc := norm_comb_le (α := -s 1) (β := s 0) (hτ 0) (hτ 1)
    (by rw [norm_sub_rev, ← map_smul, ← map_smul, ← map_add, ← vert_two]; exact hτ 2)
  have hd := norm_comb_le (α := 6 / 5) (β := s 2) (hτ 0) (hτ 1)
    (by rw [norm_sub_rev, ← map_smul, ← map_smul, ← map_add, ← vert_three]; exact hτ 3)
  have habs0 : |s 0| ≤ 51 / 100 := by rw [abs_le]; constructor <;> linarith
  have habs1 : |-s 1| ≤ 81 / 100 := by rw [abs_le]; constructor <;> linarith
  have habs2 : |s 2| ≤ 151 / 100 := by rw [abs_le]; constructor <;> linarith
  have habs65 : |(6 / 5 : ℝ)| ≤ 6 / 5 := by norm_num
  have hε0 : 0 ≤ ε := by positivity
  have hc' : ‖vert t (τ 2) - ((-s 1) • vert t (τ 0) + s 0 • vert t (τ 1))‖ ≤ 233 / 100 * ε :=
    hc.trans (by nlinarith)
  have hd' : ‖vert t (τ 3) - ((6 / 5 : ℝ) • vert t (τ 0) + s 2 • vert t (τ 1))‖ ≤ 372 / 100 * ε :=
    hd.trans (by nlinarith)
  have coord : ∀ (x : Fin 2 → ℝ) (e : ℝ), ‖x‖ ≤ e → |x 0| ≤ e ∧ |x 1| ≤ e := fun x e h =>
    ⟨(show |x 0| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 0).trans h,
     (show |x 1| ≤ ‖x‖ by simpa [Real.norm_eq_abs] using norm_le_pi_norm x 1).trans h⟩
  have hcases := index_cases hs ht (τ 0) (τ 1) (τ 2) (τ 3) (hc'.trans (by linarith))
    (hd'.trans (by linarith))
  obtain ⟨hc0, hc1⟩ := coord _ _ hc'
  obtain ⟨hd0, hd1⟩ := coord _ _ hd'
  refine (dist_pi_le_iff (by linarith)).2 fun i => ?_
  rw [Real.dist_eq]
  fin_cases i <;> rcases hcases with ⟨e0, e1, e2, e3⟩ | ⟨e0, e1, e2, e3⟩ <;>
    simp [e0, e1, e2, e3, vert, vx, vy, abs_le] at hc0 hc1 hd1 ⊢ <;>
    constructor <;> linarith [hc0.1, hc0.2, hc1.1, hc1.2, hd1.1, hd1.2]

end ScottishBook41.Octagon
