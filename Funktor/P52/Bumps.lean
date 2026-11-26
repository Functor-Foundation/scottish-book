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
import Funktor.P52.Geometry

/-!
# Scottish Book Problem 52: bumps on the interval tree

Each node `s` carries a smooth bump `φ s` of height `width s`, supported in the right half
`(left s + width s / 2, left s + width s)` of its interval, hence away from all children.
For a set `T` of *active* nodes, `F T s` is the sum of the bumps of the active descendants of `s`.

Main facts:
* `F_eq`: `F T s = (bump of s if active) + ∑ₐ F T (s ++ [a])`;
* `tsum_children_le`: the children's part is `O((t - left s)²)`, since children accumulate only at
  `left s` and are tiny compared to their distance from it;
* `differentiable_F_of_children`: if all children's functions are differentiable, so is `F T s`.
-/

open Set Filter Topology Asymptotics

namespace Funktor.ScottishBook52

/-- A fixed smooth bump on `ℝ`: equal to `1` near `0`, supported in `(-1/4, 1/4)`. -/
noncomputable def bump : ContDiffBump (0 : ℝ) := ⟨1 / 8, 1 / 4, by norm_num, by norm_num⟩

/-- Centre of the right half of the interval of `s`. -/
noncomputable def mid (s : List ℕ) : ℝ := left s + 3 / 4 * width s

/-- The bump of node `s`: height `width s`, supported in `(left s + width s / 2, left s + width s)`. -/
noncomputable def φ (s : List ℕ) (t : ℝ) : ℝ := width s * bump ((t - mid s) / width s)

theorem φ_nonneg (s : List ℕ) (t : ℝ) : 0 ≤ φ s t :=
  mul_nonneg (width_pos s).le bump.nonneg

theorem φ_le (s : List ℕ) (t : ℝ) : φ s t ≤ width s :=
  mul_le_of_le_one_right (width_pos s).le bump.le_one

theorem φ_mid (s : List ℕ) : φ s (mid s) = width s := by
  have : bump 0 = 1 := bump.one_of_mem_closedBall (by simp [bump])
  simp [φ, this]

theorem φ_eq_zero (s : List ℕ) {t : ℝ} (ht : t ≤ left s + width s / 2 ∨ left s + width s ≤ t) :
    φ s t = 0 := by
  have hw := width_pos s
  have : bump ((t - mid s) / width s) = 0 := by
    apply bump.zero_of_le_dist
    rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hw, le_div_iff₀ hw]
    simp only [bump, mid]
    rcases ht with h | h
    · rw [abs_of_neg (by linarith)]; linarith
    · rw [abs_of_nonneg (by linarith)]; linarith
  simp [φ, this]

theorem contDiff_φ (s : List ℕ) : ContDiff ℝ 1 (φ s) :=
  contDiff_const.mul (bump.contDiff.comp ((contDiff_id.sub contDiff_const).div_const _))

theorem differentiable_φ (s : List ℕ) : Differentiable ℝ (φ s) :=
  (contDiff_φ s).differentiable one_ne_zero

/- ### The functions `F T s` -/

variable (T : Set (List ℕ))

open Classical in
/-- The bump of `s` if `s` is active, `0` otherwise. -/
noncomputable def term (s : List ℕ) (t : ℝ) : ℝ := if s ∈ T then φ s t else 0

theorem term_nonneg (s : List ℕ) (t : ℝ) : 0 ≤ term T s t := by
  unfold term; split_ifs
  · exact φ_nonneg s t
  · exact le_rfl

theorem term_le (s : List ℕ) (t : ℝ) : term T s t ≤ width s := by
  unfold term; split_ifs
  · exact φ_le s t
  · exact (width_pos s).le

theorem term_le_φ (s : List ℕ) (t : ℝ) : term T s t ≤ φ s t := by
  unfold term; split_ifs
  · exact le_rfl
  · exact φ_nonneg s t

theorem term_eq_zero (s : List ℕ) {t : ℝ} (ht : t ≤ left s + width s / 2 ∨ left s + width s ≤ t) :
    term T s t = 0 := by
  unfold term; split_ifs
  · exact φ_eq_zero s ht
  · rfl

theorem term_of_mem {s : List ℕ} (hs : s ∈ T) (t : ℝ) : term T s t = φ s t := by
  simp [term, hs]

theorem differentiable_term (s : List ℕ) : Differentiable ℝ (term T s) := by
  unfold term; split_ifs
  · exact differentiable_φ s
  · exact differentiable_const 0

/-- Sum of the bumps of the active descendants of `s`. -/
noncomputable def F (s : List ℕ) (t : ℝ) : ℝ := ∑' u, term T (s ++ u) t

theorem summable_term (s : List ℕ) (t : ℝ) : Summable fun u ↦ term T (s ++ u) t :=
  Summable.of_nonneg_of_le (fun _ ↦ term_nonneg T _ t)
    (fun u ↦ (term_le T _ t).trans_eq (width_append s u)) (summable_rho.mul_left _)

theorem F_nonneg (s : List ℕ) (t : ℝ) : 0 ≤ F T s t := tsum_nonneg fun _ ↦ term_nonneg T _ t

theorem F_le (s : List ℕ) (t : ℝ) : F T s t ≤ 2 * width s := by
  calc F T s t ≤ ∑' u, width s * ρ u :=
        (summable_term T s t).tsum_le_tsum (fun u ↦ (term_le T _ t).trans_eq (width_append s u))
          (summable_rho.mul_left _)
    _ = width s * ∑' u, ρ u := tsum_mul_left
    _ ≤ width s * 2 := mul_le_mul_of_nonneg_left tsum_rho_le (width_pos s).le
    _ = 2 * width s := mul_comm _ _

/-- `F T s` vanishes outside the interval of `s`. -/
theorem F_eq_zero (s : List ℕ) {t : ℝ} (ht : t ≤ left s ∨ left s + width s ≤ t) : F T s t = 0 := by
  refine (tsum_congr fun u ↦ term_eq_zero T _ ?_).trans tsum_zero
  have h1 := left_le_left_append s u
  have h2 := right_append_le s u
  have h3 := width_pos (s ++ u)
  rcases ht with h | h
  · left; linarith
  · right; linarith

theorem le_F (s u : List ℕ) (t : ℝ) : term T (s ++ u) t ≤ F T s t :=
  (summable_term T s t).le_tsum u fun _ _ ↦ term_nonneg T _ t

/-- The bump of `s` itself plus the children's functions. -/
theorem F_eq (s : List ℕ) (t : ℝ) : F T s t = term T s t + ∑' a, F T (s ++ [a]) t := by
  classical
  have hs := summable_term T s t
  rw [F, hs.tsum_eq_add_tsum_ite []]
  simp only [List.append_nil]
  congr 1
  set g : List ℕ → ℝ := fun u ↦ if u = [] then 0 else term T (s ++ u) t
  have hinj : Function.Injective fun p : ℕ × List ℕ ↦ p.1 :: p.2 := by
    intro p q h; simp only [List.cons.injEq] at h; exact Prod.ext h.1 h.2
  have hsupp : Function.support g ⊆ Set.range fun p : ℕ × List ℕ ↦ p.1 :: p.2 := by
    intro u hu
    rcases u with _ | ⟨a, v⟩
    · simp [g] at hu
    · exact ⟨(a, v), rfl⟩
  rw [← hinj.tsum_eq hsupp]
  have hg : ∀ p : ℕ × List ℕ, g (p.1 :: p.2) = term T ((s ++ [p.1]) ++ p.2) t := by
    intro p; simp [g]
  simp_rw [hg]
  have hsum : Summable fun p : ℕ × List ℕ ↦ term T ((s ++ [p.1]) ++ p.2) t := by
    have := hs.comp_injective hinj
    refine this.congr fun p ↦ ?_
    simp
  rw [hsum.tsum_prod]
  rfl

/-- Children `a` with `t` in their interval satisfy `2⁻¹ ^ a ≤ 4 (t - left s) / width s`. -/
theorem F_child_le (s : List ℕ) (a : ℕ) (t : ℝ) :
    F T (s ++ [a]) t ≤ 8 * (t - left s) ^ 2 / width s * (2 : ℝ)⁻¹ ^ (a + 1) := by
  have hw := width_pos s
  by_cases ht : t ≤ left (s ++ [a])
  · rw [F_eq_zero T _ (Or.inl ht)]; positivity
  rw [not_le] at ht
  rw [left_append_singleton] at ht
  have hd : width s * (2 : ℝ)⁻¹ ^ (a + 2) ≤ t - left s := by linarith
  have hd0 : 0 ≤ width s * (2 : ℝ)⁻¹ ^ (a + 2) := by positivity
  have hsq : (width s * (2 : ℝ)⁻¹ ^ (a + 2)) ^ 2 ≤ (t - left s) ^ 2 := pow_le_pow_left₀ hd0 hd 2
  calc F T (s ++ [a]) t ≤ 2 * width (s ++ [a]) := F_le T _ t
    _ = 2 * (width s * (8 : ℝ)⁻¹ ^ (a + 1)) := by rw [width_append_singleton]
    _ = 8 * (width s * (2 : ℝ)⁻¹ ^ (a + 2)) ^ 2 / width s * (2 : ℝ)⁻¹ ^ (a + 1) := by
        have key : (8 : ℝ)⁻¹ ^ (a + 1) = 4 * ((2 : ℝ)⁻¹ ^ (a + 2)) ^ 2 * (2 : ℝ)⁻¹ ^ (a + 1) := by
          rw [show (8 : ℝ)⁻¹ = 2⁻¹ ^ 3 by norm_num, ← pow_mul, ← pow_mul]
          ring
        rw [key]
        field_simp
        norm_num
    _ ≤ 8 * (t - left s) ^ 2 / width s * (2 : ℝ)⁻¹ ^ (a + 1) := by gcongr

theorem hasSum_half_succ : HasSum (fun a : ℕ ↦ (2 : ℝ)⁻¹ ^ (a + 1)) 1 := by
  have := (hasSum_geometric_of_lt_one (r := (2 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left 2⁻¹
  have e1 : (fun a : ℕ ↦ (2 : ℝ)⁻¹ ^ (a + 1)) = fun i ↦ 2⁻¹ * 2⁻¹ ^ i := by
    funext a; rw [pow_succ]; ring
  have e2 : (1 : ℝ) = 2⁻¹ * (1 - 2⁻¹)⁻¹ := by norm_num
  rw [e1, e2]; exact this

theorem summable_F_children (s : List ℕ) (t : ℝ) : Summable fun a ↦ F T (s ++ [a]) t :=
  Summable.of_nonneg_of_le (fun _ ↦ F_nonneg T _ t) (fun a ↦ F_child_le T s a t)
    (hasSum_half_succ.summable.mul_left _)

/-- The children's part is `O((t - left s)²)`. -/
theorem tsum_children_le (s : List ℕ) (t : ℝ) :
    ∑' a, F T (s ++ [a]) t ≤ 8 * (t - left s) ^ 2 / width s := by
  have hg := hasSum_half_succ
  calc ∑' a, F T (s ++ [a]) t ≤ ∑' a, 8 * (t - left s) ^ 2 / width s * (2 : ℝ)⁻¹ ^ (a + 1) :=
        (summable_F_children T s t).tsum_le_tsum (F_child_le T s · t) (hg.summable.mul_left _)
    _ = 8 * (t - left s) ^ 2 / width s := by rw [tsum_mul_left, hg.tsum_eq, mul_one]

/-- **Inductive step.** If the functions of all children are differentiable, so is `F T s`. -/
theorem differentiable_F_of_children (s : List ℕ)
    (h : ∀ a, Differentiable ℝ (F T (s ++ [a]))) : Differentiable ℝ (F T s) := by
  have hF : F T s = fun t ↦ term T s t + ∑' a, F T (s ++ [a]) t := funext (F_eq T s)
  rw [hF]
  refine (differentiable_term T s).add fun t ↦ ?_
  set G : ℝ → ℝ := fun t ↦ ∑' a, F T (s ++ [a]) t
  have hw := width_pos s
  rcases lt_trichotomy t (left s) with ht | rfl | ht
  · -- left of the interval: `G = 0` nearby
    have : G =ᶠ[𝓝 t] fun _ ↦ 0 := by
      filter_upwards [Iio_mem_nhds ht] with u hu
      refine (tsum_congr fun a ↦ F_eq_zero T _ (Or.inl ?_)).trans tsum_zero
      exact (le_of_lt hu).trans (left_le_left_append s [a])
    exact (differentiableAt_const (0 : ℝ)).congr_of_eventuallyEq this
  · -- at the accumulation point: derivative `0`
    have hG0 : G (left s) = 0 := by
      refine (tsum_congr fun a ↦ F_eq_zero T _ (Or.inl ?_)).trans tsum_zero
      exact left_le_left_append s [a]
    have hd : HasDerivAt G 0 (left s) := by
      rw [hasDerivAt_iff_isLittleO]
      simp only [hG0, sub_zero, smul_zero]
      have hO : G =O[𝓝 (left s)] fun u ↦ ‖u - left s‖ ^ 2 := by
        refine IsBigO.of_bound (8 / width s) (Eventually.of_forall fun u ↦ ?_)
        have h0 : 0 ≤ G u := tsum_nonneg fun a ↦ F_nonneg T _ u
        rw [Real.norm_of_nonneg h0, Real.norm_of_nonneg (by positivity), Real.norm_eq_abs,
          sq_abs]
        calc G u ≤ 8 * (u - left s) ^ 2 / width s := tsum_children_le T s u
          _ = 8 / width s * (u - left s) ^ 2 := by ring
      exact hO.trans_isLittleO (isLittleO_pow_sub_sub (left s) one_lt_two)
    exact hd.differentiableAt
  · -- right of the accumulation point: locally a finite sum
    obtain ⟨A, hA⟩ : ∃ A : ℕ, width s * (2 : ℝ)⁻¹ ^ (A + 2) < t - left s := by
      obtain ⟨A, hA⟩ := exists_pow_lt_of_lt_one (div_pos (sub_pos.2 ht) hw : 0 < (t - left s) / width s)
        (by norm_num : (2 : ℝ)⁻¹ < 1)
      refine ⟨A, ?_⟩
      have : (2 : ℝ)⁻¹ ^ (A + 2) ≤ (2 : ℝ)⁻¹ ^ A :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      rw [lt_div_iff₀ hw] at hA
      have := mul_le_mul_of_nonneg_left this hw.le
      linarith
    have hloc : G =ᶠ[𝓝 t] fun u ↦ ∑ a ∈ Finset.range (A + 1), F T (s ++ [a]) u := by
      filter_upwards [Ioi_mem_nhds (show left s + width s * (2 : ℝ)⁻¹ ^ (A + 2) < t by linarith)]
        with u hu
      refine tsum_eq_sum fun a ha ↦ F_eq_zero T _ (Or.inr ?_)
      simp only [Finset.mem_range, not_lt] at ha
      have h1 := child_right_le s a
      have h2 : (2 : ℝ)⁻¹ ^ (a + 1) ≤ (2 : ℝ)⁻¹ ^ (A + 2) :=
        pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
      have h3 := mul_le_mul_of_nonneg_left h2 hw.le
      simp only [mem_Ioi] at hu
      linarith
    refine DifferentiableAt.congr_of_eventuallyEq ?_ hloc
    exact (Differentiable.fun_sum fun a _ ↦ h a) t

end Funktor.ScottishBook52
