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
import Funktor.P52.Bumps
import FormalConjecturesForMathlib.MeasureTheory.Constructions.Polish.WellFoundedTrees

/-!
# Scottish Book Problem 52: branches decide differentiability

Let `T` be a set of nodes closed under taking parents. Then the function `F T []` is
* differentiable everywhere if `T` has no infinite branch (`differentiable_F_nil`);
* not differentiable at the limit point of every infinite branch of `T`
  (`not_differentiableAt_branchPoint`).
-/

open Set Filter Topology Asymptotics
open MeasureTheory (seqRes seqRes_zero seqRes_succ)

namespace Funktor.ScottishBook52

variable {T : Set (List ℕ)}

/-- If a node is inactive, so are all its descendants. -/
theorem append_not_mem (hT : ∀ s a, s ++ [a] ∈ T → s ∈ T) {s : List ℕ} (hs : s ∉ T)
    (u : List ℕ) : s ++ u ∉ T := by
  induction u using List.reverseRecOn with
  | nil => simpa using hs
  | append_singleton u a ih =>
    intro h
    rw [← List.append_assoc] at h
    exact ih (hT _ _ h)

theorem F_eq_zero_of_not_mem (hT : ∀ s a, s ++ [a] ∈ T → s ∈ T) {s : List ℕ} (hs : s ∉ T) :
    F T s = 0 := by
  funext t
  refine (tsum_congr fun u ↦ ?_).trans tsum_zero
  simp [term, append_not_mem hT hs u]

/-- **No infinite branch ⇒ differentiable everywhere.** -/
theorem differentiable_F_nil (hT : ∀ s a, s ++ [a] ∈ T → s ∈ T)
    (hN : ¬ ∃ y : ℕ → ℕ, ∀ k, seqRes y k ∈ T) : Differentiable ℝ (F T []) := by
  by_contra h0
  have step : ∀ s, ¬ Differentiable ℝ (F T s) → s ∈ T ∧ ∃ a, ¬ Differentiable ℝ (F T (s ++ [a])) := by
    intro s hs
    refine ⟨?_, ?_⟩
    · by_contra hsT
      rw [F_eq_zero_of_not_mem hT hsT] at hs
      exact hs (differentiable_const 0)
    · by_contra hc
      push Not at hc
      exact hs (differentiable_F_of_children T s hc)
  let next : {s // ¬ Differentiable ℝ (F T s)} → {s // ¬ Differentiable ℝ (F T s)} :=
    fun s ↦ ⟨s.1 ++ [(step s.1 s.2).2.choose], (step s.1 s.2).2.choose_spec⟩
  let g : ℕ → {s // ¬ Differentiable ℝ (F T s)} := fun n ↦ next^[n] ⟨[], h0⟩
  let y : ℕ → ℕ := fun n ↦ (step (g n).1 (g n).2).2.choose
  have hg : ∀ n, (g n).1 = seqRes y n := by
    intro n
    induction n with
    | zero => rfl
    | succ n ih =>
      have : g (n + 1) = next (g n) := Function.iterate_succ_apply' _ _ _
      rw [this, seqRes_succ, ← ih]
  refine hN ⟨y, fun k ↦ ?_⟩
  rw [← hg k]
  exact (step (g k).1 (g k).2).1

/- ### Infinite branches -/

/-- Children are ordered from right to left. -/
theorem child_right_le_child_left (s : List ℕ) {a b : ℕ} (hab : a < b) :
    left (s ++ [b]) + width (s ++ [b]) ≤ left (s ++ [a]) := by
  have h1 := child_right_le s b
  have h2 : (2 : ℝ)⁻¹ ^ (b + 1) ≤ (2 : ℝ)⁻¹ ^ (a + 2) :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
  have h3 := mul_le_mul_of_nonneg_left h2 (width_pos s).le
  rw [left_append_singleton s a]
  linarith

section Branch

variable (y : ℕ → ℕ)

theorem left_pref_mono : Monotone fun k ↦ left (seqRes y k) :=
  monotone_nat_of_le_succ fun k ↦ by
    simp only [seqRes_succ]; exact left_le_left_append _ _

theorem right_pref_anti : Antitone fun k ↦ left (seqRes y k) + width (seqRes y k) :=
  antitone_nat_of_succ_le fun k ↦ by
    simp only [seqRes_succ]; exact right_append_le _ _

theorem left_le_right_pref (k m : ℕ) :
    left (seqRes y m) ≤ left (seqRes y k) + width (seqRes y k) := by
  calc left (seqRes y m) ≤ left (seqRes y (max k m)) := left_pref_mono y (le_max_right k m)
    _ ≤ left (seqRes y (max k m)) + width (seqRes y (max k m)) := by
        linarith [width_pos (seqRes y (max k m))]
    _ ≤ left (seqRes y k) + width (seqRes y k) := right_pref_anti y (le_max_left k m)

theorem width_pref_le (k : ℕ) : width (seqRes y k) ≤ (8 : ℝ)⁻¹ ^ k := by
  induction k with
  | zero => simp [seqRes_zero, width_nil]; norm_num
  | succ k ih =>
    rw [seqRes_succ, width_append_singleton, pow_succ (8 : ℝ)⁻¹ k]
    have : (8 : ℝ)⁻¹ ^ (y k + 1) ≤ 8⁻¹ := by
      rw [pow_succ]
      exact mul_le_of_le_one_left (by norm_num) (pow_le_one₀ (by norm_num) (by norm_num))
    exact mul_le_mul ih this (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8⁻¹) _)
      (pow_nonneg (by norm_num : (0 : ℝ) ≤ 8⁻¹) _)

theorem tendsto_width_pref : Tendsto (fun k ↦ width (seqRes y k)) atTop (𝓝 0) :=
  squeeze_zero (fun k ↦ (width_pos _).le) (width_pref_le y)
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num))

/-- The limit point of the branch `y`. -/
noncomputable def branchPoint : ℝ := ⨆ k, left (seqRes y k)

theorem bddAbove_left_pref : BddAbove (range fun k ↦ left (seqRes y k)) :=
  ⟨_, forall_mem_range.2 fun m ↦ left_le_right_pref y 0 m⟩

theorem left_le_branchPoint (k : ℕ) : left (seqRes y k) ≤ branchPoint y :=
  le_ciSup (bddAbove_left_pref y) k

theorem branchPoint_le_right (k : ℕ) : branchPoint y ≤ left (seqRes y k) + width (seqRes y k) :=
  ciSup_le fun m ↦ left_le_right_pref y k m

theorem branchPoint_mem_Ioo : branchPoint y ∈ Ioo (0 : ℝ) 1 := by
  have h1 := left_le_branchPoint y 0
  have h2 := branchPoint_le_right y 0
  simp only [seqRes_zero, left_nil, width_nil] at h1 h2
  constructor <;> linarith

theorem F_pref_succ (k : ℕ) :
    F T (seqRes y k) (branchPoint y) = F T (seqRes y (k + 1)) (branchPoint y) := by
  set p := branchPoint y
  have hl := left_le_branchPoint y (k + 1)
  have hr := branchPoint_le_right y (k + 1)
  rw [seqRes_succ] at hl hr
  rw [F_eq, seqRes_succ]
  have h0 : term T (seqRes y k) p = 0 := by
    refine term_eq_zero T _ (Or.inl ?_)
    have := child_right_le_three_eighths (seqRes y k) (y k)
    linarith [width_pos (seqRes y k)]
  rw [h0, zero_add]
  refine tsum_eq_single (y k) fun a ha ↦ F_eq_zero T _ ?_
  rcases lt_or_gt_of_ne ha with h | h
  · left; exact hr.trans (child_right_le_child_left _ h)
  · right; exact (child_right_le_child_left _ h).trans hl

theorem F_nil_branchPoint_eq (k : ℕ) :
    F T [] (branchPoint y) = F T (seqRes y k) (branchPoint y) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [ih, F_pref_succ]

theorem F_nil_branchPoint : F T [] (branchPoint y) = 0 := by
  refine le_antisymm ?_ (F_nonneg T _ _)
  refine ge_of_tendsto' (by simpa using (tendsto_width_pref y).const_mul 2) fun k ↦ ?_
  rw [F_nil_branchPoint_eq y k]
  exact F_le T _ _

/-- **An infinite branch gives a point of non-differentiability.** -/
theorem not_differentiableAt_branchPoint (hy : ∀ k, seqRes y k ∈ T) :
    ¬ DifferentiableAt ℝ (F T []) (branchPoint y) := by
  intro hd
  set p := branchPoint y
  have hmin : IsLocalMin (F T []) p :=
    Eventually.of_forall fun t ↦ by rw [F_nil_branchPoint]; exact F_nonneg T _ t
  have h0 := hmin.hasDerivAt_eq_zero hd.hasDerivAt
  have ho := hasDerivAt_iff_isLittleO.1 hd.hasDerivAt
  rw [h0] at ho
  have hp0 : F T [] p = 0 := F_nil_branchPoint y
  simp only [hp0, sub_zero, smul_zero] at ho
  have hev := ho.def (by norm_num : (0 : ℝ) < 1 / 2)
  -- the centres of the bumps along the branch tend to `p`
  have hmid : ∀ k, 3 / 8 * width (seqRes y k) ≤ mid (seqRes y k) - p ∧
      mid (seqRes y k) - p ≤ 3 / 4 * width (seqRes y k) := by
    intro k
    have hl := left_le_branchPoint y k
    have hr := branchPoint_le_right y (k + 1)
    rw [seqRes_succ] at hr
    have := child_right_le_three_eighths (seqRes y k) (y k)
    simp only [mid]
    constructor <;> linarith
  have ht : Tendsto (fun k ↦ mid (seqRes y k)) atTop (𝓝 p) := by
    have : Tendsto (fun k ↦ mid (seqRes y k) - p) atTop (𝓝 0) :=
      squeeze_zero (fun k ↦ by linarith [(hmid k).1, width_pos (seqRes y k)])
        (fun k ↦ (hmid k).2) (by simpa using (tendsto_width_pref y).const_mul (3 / 4))
    simpa using this.add_const p
  obtain ⟨k, hk⟩ := (ht.eventually hev).exists
  have hlow : width (seqRes y k) ≤ F T [] (mid (seqRes y k)) := by
    have := le_F T [] (seqRes y k) (mid (seqRes y k))
    rwa [List.nil_append, term_of_mem T (hy k), φ_mid] at this
  have hpos : 0 ≤ mid (seqRes y k) - p := by linarith [(hmid k).1, width_pos (seqRes y k)]
  rw [Real.norm_of_nonneg (F_nonneg T _ _), Real.norm_of_nonneg hpos] at hk
  linarith [(hmid k).2, width_pos (seqRes y k)]

end Branch

end Funktor.ScottishBook52
