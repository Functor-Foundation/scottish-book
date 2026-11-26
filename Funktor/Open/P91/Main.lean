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
import FormalConjectures.ScottishBook.«91»

/-!
# Scottish Book Problem 91: self-dual non-Euclidean spaces in every dimension `≥ 2`

`Sp m` is the `ℓ²`-sum of the plane with the maximum norm and the Euclidean space of dimension
`m`. The map `T m` sends `x = ((u, v), w)` to the functional
`y ↦ (u + v) / 2 * u' + (u - v) / 2 * v' + ⟪w, w'⟫`; it is a linear isometry onto the dual
(`T`, `Tfun_le`, `le_Tfun`). The space is not Euclidean because the parallelogram law fails
(`not_euclid`).
-/

namespace Funktor.Open.P91

open ScottishBook91

/-- The `ℓ²`-sum of the plane with the maximum norm and the Euclidean space of dimension `m`. -/
abbrev Sp (m : ℕ) : Type := WithLp 2 ((ℝ × ℝ) × EuclideanSpace ℝ (Fin m))

theorem abs_add_abs_sub (a b : ℝ) : |a + b| + |a - b| = 2 * max |a| |b| := by
  rcases le_total 0 (a + b) with h1 | h1 <;> rcases le_total 0 (a - b) with h2 | h2
  · have ha : |a| = a := abs_of_nonneg (by linarith)
    have hb : |b| ≤ a := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg h1, abs_of_nonneg h2, ha, max_eq_left hb]
    ring
  · have hb : |b| = b := abs_of_nonneg (by linarith)
    have ha : |a| ≤ b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonneg h1, abs_of_nonpos h2, hb, max_eq_right ha]
    ring
  · have hb : |b| = -b := abs_of_nonpos (by linarith)
    have ha : |a| ≤ -b := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos h1, abs_of_nonneg h2, hb, max_eq_right ha]
    ring
  · have ha : |a| = -a := abs_of_nonpos (by linarith)
    have hb : |b| ≤ -a := abs_le.mpr ⟨by linarith, by linarith⟩
    rw [abs_of_nonpos h1, abs_of_nonpos h2, ha, max_eq_left hb]
    ring

theorem abs_bil_le (u v u' v' : ℝ) :
    |(u + v) / 2 * u' + (u - v) / 2 * v'| ≤ max |u| |v| * max |u'| |v'| := by
  have e : (u + v) / 2 * u' + (u - v) / 2 * v' = (u * (u' + v') + v * (u' - v')) / 2 := by ring
  have h1 := abs_add_abs_sub u' v'
  have h1' : max |u| |v| * |u' + v'| + max |u| |v| * |u' - v'| =
      2 * (max |u| |v| * max |u'| |v'|) := by
    rw [← mul_add, h1]
    ring
  have h2 : |u * (u' + v') + v * (u' - v')| ≤ |u| * |u' + v'| + |v| * |u' - v'| := by
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul]
  have k1 : |u| * |u' + v'| ≤ max |u| |v| * |u' + v'| :=
    mul_le_mul_of_nonneg_right (le_max_left _ _) (abs_nonneg _)
  have k2 : |v| * |u' - v'| ≤ max |u| |v| * |u' - v'| :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) (abs_nonneg _)
  rw [e, abs_div, abs_two, div_le_iff₀ (by norm_num : (0 : ℝ) < 2)]
  linarith

/-- The first coordinate functional. -/
noncomputable def P1 (m : ℕ) : Sp m →L[ℝ] ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).comp (WithLp.fstL 2 ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin m)))

/-- The second coordinate functional. -/
noncomputable def P2 (m : ℕ) : Sp m →L[ℝ] ℝ :=
  (ContinuousLinearMap.snd ℝ ℝ ℝ).comp (WithLp.fstL 2 ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin m)))

/-- The functional attached to a point. -/
noncomputable def Tfun (m : ℕ) (x : Sp m) : Sp m →L[ℝ] ℝ :=
  ((x.fst.1 + x.fst.2) / 2) • P1 m + ((x.fst.1 - x.fst.2) / 2) • P2 m +
    (innerSL ℝ x.snd).comp (WithLp.sndL 2 ℝ (ℝ × ℝ) (EuclideanSpace ℝ (Fin m)))

theorem Tfun_apply (m : ℕ) (x y : Sp m) :
    Tfun m x y = (x.fst.1 + x.fst.2) / 2 * y.fst.1 + (x.fst.1 - x.fst.2) / 2 * y.fst.2 +
      inner ℝ x.snd y.snd := by
  simp [Tfun, P1, P2]

theorem norm_sq (m : ℕ) (x : Sp m) :
    ‖x‖ ^ 2 = (max |x.fst.1| |x.fst.2|) ^ 2 + ‖x.snd‖ ^ 2 := by
  rw [WithLp.prod_norm_sq_eq_of_L2, Prod.norm_def, Real.norm_eq_abs, Real.norm_eq_abs]

theorem Tfun_le (m : ℕ) (x y : Sp m) : |Tfun m x y| ≤ ‖x‖ * ‖y‖ := by
  rw [Tfun_apply]
  have hb := abs_bil_le x.fst.1 x.fst.2 y.fst.1 y.fst.2
  have hi := abs_real_inner_le_norm x.snd y.snd
  have h1 := (abs_add_le ((x.fst.1 + x.fst.2) / 2 * y.fst.1 + (x.fst.1 - x.fst.2) / 2 * y.fst.2)
    (inner ℝ x.snd y.snd)).trans (add_le_add hb hi)
  have hx := norm_sq m x
  have hy := norm_sq m y
  have key : (max |x.fst.1| |x.fst.2| * max |y.fst.1| |y.fst.2| + ‖x.snd‖ * ‖y.snd‖) ^ 2 ≤
      (‖x‖ * ‖y‖) ^ 2 := by
    rw [mul_pow, hx, hy]
    nlinarith [sq_nonneg (max |x.fst.1| |x.fst.2| * ‖y.snd‖ - ‖x.snd‖ * max |y.fst.1| |y.fst.2|)]
  have := abs_le_of_sq_le_sq' key (by positivity)
  linarith [this.2]

theorem le_Tfun (m : ℕ) (x : Sp m) : ‖x‖ ≤ ‖Tfun m x‖ := by
  rcases eq_or_lt_of_le (norm_nonneg x) with hx0 | hx0
  · rw [← hx0]
    exact norm_nonneg _
  obtain ⟨s1, hs1, hs1'⟩ : ∃ s : ℝ, |s| = 1 ∧ (x.fst.1 + x.fst.2) * s = |x.fst.1 + x.fst.2| := by
    rcases le_total 0 (x.fst.1 + x.fst.2) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  obtain ⟨s2, hs2, hs2'⟩ : ∃ s : ℝ, |s| = 1 ∧ (x.fst.1 - x.fst.2) * s = |x.fst.1 - x.fst.2| := by
    rcases le_total 0 (x.fst.1 - x.fst.2) with h | h
    · exact ⟨1, by simp, by rw [abs_of_nonneg h, mul_one]⟩
    · exact ⟨-1, by simp, by rw [abs_of_nonpos h]; ring⟩
  have hM : 0 ≤ max |x.fst.1| |x.fst.2| := le_max_of_le_left (abs_nonneg _)
  obtain ⟨y, hy1, hy2, hy3⟩ : ∃ y : Sp m, y.fst.1 = s1 * max |x.fst.1| |x.fst.2| ∧
      y.fst.2 = s2 * max |x.fst.1| |x.fst.2| ∧ y.snd = x.snd :=
    ⟨WithLp.toLp 2 ((s1 * max |x.fst.1| |x.fst.2|, s2 * max |x.fst.1| |x.fst.2|), x.snd),
      rfl, rfl, rfl⟩
  have hxn := norm_sq m x
  have hyn : ‖y‖ ^ 2 = ‖x‖ ^ 2 := by
    rw [norm_sq m y, hy1, hy2, hy3, abs_mul, abs_mul, hs1, hs2, one_mul, abs_of_nonneg hM,
      max_self, hxn]
  have hyx : ‖y‖ ≤ ‖x‖ := (abs_le_of_sq_le_sq' hyn.le (norm_nonneg x)).2
  have hval : Tfun m x y = ‖x‖ ^ 2 := by
    have h2 := abs_add_abs_sub x.fst.1 x.fst.2
    rw [Tfun_apply, hy1, hy2, hy3, real_inner_self_eq_norm_sq, hxn]
    have e : (x.fst.1 + x.fst.2) / 2 * (s1 * max |x.fst.1| |x.fst.2|) +
        (x.fst.1 - x.fst.2) / 2 * (s2 * max |x.fst.1| |x.fst.2|) =
        ((x.fst.1 + x.fst.2) * s1 + (x.fst.1 - x.fst.2) * s2) / 2 * max |x.fst.1| |x.fst.2| := by
      ring
    rw [e, hs1', hs2', h2]
    ring
  have hle : Tfun m x y ≤ ‖Tfun m x‖ * ‖y‖ :=
    (le_abs_self _).trans ((Tfun m x).le_opNorm y)
  have h3 : ‖x‖ * ‖x‖ ≤ ‖Tfun m x‖ * ‖x‖ := by
    have := mul_le_mul_of_nonneg_left hyx (norm_nonneg (Tfun m x))
    nlinarith
  exact le_of_mul_le_mul_right h3 hx0

/-- The isometric embedding of the space into its dual. -/
noncomputable def T (m : ℕ) : Sp m →ₗᵢ[ℝ] (Sp m →L[ℝ] ℝ) where
  toFun := Tfun m
  map_add' x y := by
    ext z
    simp only [Tfun_apply, add_apply, WithLp.add_fst, WithLp.add_snd,
      Prod.fst_add, Prod.snd_add, inner_add_left]
    ring
  map_smul' c x := by
    ext z
    simp only [Tfun_apply, smul_apply, WithLp.smul_fst, WithLp.smul_snd,
      Prod.smul_fst, Prod.smul_snd, smul_eq_mul, real_inner_smul_left, RingHom.id_apply]
    ring
  norm_map' x := le_antisymm
    ((Tfun m x).opNorm_le_bound (norm_nonneg _) fun y ↦ by
      rw [Real.norm_eq_abs]
      exact Tfun_le m x y)
    (le_Tfun m x)

theorem finrank_Sp (m : ℕ) : Module.finrank ℝ (Sp m) = m + 2 := by
  rw [LinearEquiv.finrank_eq (WithLp.linearEquiv 2 ℝ ((ℝ × ℝ) × EuclideanSpace ℝ (Fin m)))]
  simp
  ring

set_option synthInstance.maxHeartbeats 400000 in
theorem finrank_dual (m : ℕ) : Module.finrank ℝ (Sp m) = Module.finrank ℝ (Sp m →L[ℝ] ℝ) := by
  rw [← LinearEquiv.finrank_eq (LinearMap.toContinuousLinearMap (𝕜 := ℝ) (E := Sp m) (F' := ℝ)),
    Subspace.dual_finrank_eq]

theorem not_euclid (m n : ℕ) : ¬ Nonempty (Sp m ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin n)) := by
  rintro ⟨e⟩
  obtain ⟨p, hp1, hp2, hp3⟩ : ∃ p : Sp m, p.fst.1 = 1 ∧ p.fst.2 = 0 ∧ p.snd = 0 :=
    ⟨WithLp.toLp 2 ((1, 0), 0), rfl, rfl, rfl⟩
  obtain ⟨q, hq1, hq2, hq3⟩ : ∃ q : Sp m, q.fst.1 = 0 ∧ q.fst.2 = 1 ∧ q.snd = 0 :=
    ⟨WithLp.toLp 2 ((0, 1), 0), rfl, rfl, rfl⟩
  have hp : ‖p‖ ^ 2 = 1 := by rw [norm_sq, hp1, hp2, hp3]; simp
  have hq : ‖q‖ ^ 2 = 1 := by rw [norm_sq, hq1, hq2, hq3]; simp
  have hs : ‖p + q‖ ^ 2 = 1 := by
    rw [norm_sq, WithLp.add_fst, WithLp.add_snd, Prod.fst_add, Prod.snd_add, hp1, hp2, hp3, hq1,
      hq2, hq3]
    simp
  have hd : ‖p - q‖ ^ 2 = 1 := by
    rw [norm_sq, WithLp.sub_fst, WithLp.sub_snd, Prod.fst_sub, Prod.snd_sub, hp1, hp2, hp3, hq1,
      hq2, hq3]
    simp
  have h := parallelogram_law_with_norm ℝ (e p) (e q)
  rw [← map_add, ← map_sub, e.norm_map, e.norm_map, e.norm_map, e.norm_map] at h
  nlinarith

theorem every_dimension : type_of% scottish_book_91.variants.every_dimension := by
  intro n hn
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  exact ⟨Sp m, inferInstance, inferInstance, inferInstance, finrank_Sp m,
    ⟨(T m).toLinearIsometryEquiv (finrank_dual m)⟩, not_euclid m _⟩

theorem main : type_of% scottish_book_91 := by
  intro h
  obtain ⟨X, i1, i2, i3, hd, hiso, hne⟩ := every_dimension 3 (by norm_num)
  exact hne (@h 3 X i1 i2 i3 hd hiso)

end Funktor.Open.P91
