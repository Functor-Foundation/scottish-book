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
import Mathlib

/-!
# Scottish Book Problem 52: the interval tree

Nodes of the tree are finite sequences `s : List ℕ`; the children of `s` are `s ++ [a]`.
To each node we attach an interval `J s = [left s, left s + width s]`:
`J [] = [1/4, 3/4]`, and the child `s ++ [a]` starts at `left s + width s / 2 ^ (a + 2)` and has
width `width s / 8 ^ (a + 1)`. Children lie in the left `3/8` of the parent and accumulate only at
`left s`. The total relative width `∑ u, ρ u` of all descendants is at most `2`.
-/

open Finset

namespace Funktor.ScottishBook52

/-- One step down the tree: from `(left, width)` of a node to that of its child `a`. -/
noncomputable def step (p : ℝ × ℝ) (a : ℕ) : ℝ × ℝ :=
  (p.1 + p.2 * (2 : ℝ)⁻¹ ^ (a + 2), p.2 * (8 : ℝ)⁻¹ ^ (a + 1))

/-- `(left, width)` of the interval of a node. -/
noncomputable def node (s : List ℕ) : ℝ × ℝ := s.foldl step (1 / 4, 1 / 2)

/-- Left endpoint of the interval of `s`. -/
noncomputable def left (s : List ℕ) : ℝ := (node s).1

/-- Width of the interval of `s`. -/
noncomputable def width (s : List ℕ) : ℝ := (node s).2

/-- Relative width of a descendant: `ρ u = ∏ 8⁻¹ ^ (uᵢ + 1)`. -/
noncomputable def ρ (u : List ℕ) : ℝ := (u.map fun a ↦ (8 : ℝ)⁻¹ ^ (a + 1)).prod

theorem ρ_nil : ρ [] = 1 := rfl

theorem ρ_cons (a : ℕ) (u : List ℕ) : ρ (a :: u) = (8 : ℝ)⁻¹ ^ (a + 1) * ρ u := by
  simp [ρ]

theorem ρ_nonneg (u : List ℕ) : 0 ≤ ρ u := by
  induction u with
  | nil => simp [ρ_nil]
  | cons a u ih => rw [ρ_cons]; positivity

theorem ρ_le_one (u : List ℕ) : ρ u ≤ 1 := by
  induction u with
  | nil => simp [ρ_nil]
  | cons a u ih =>
    rw [ρ_cons]
    have h1 : (8 : ℝ)⁻¹ ^ (a + 1) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    calc (8 : ℝ)⁻¹ ^ (a + 1) * ρ u ≤ 1 * 1 :=
          mul_le_mul h1 ih (ρ_nonneg u) zero_le_one
      _ = 1 := by norm_num

theorem node_append (s u : List ℕ) : node (s ++ u) = u.foldl step (node s) := by
  simp [node, List.foldl_append]

theorem node_append_singleton (s : List ℕ) (a : ℕ) : node (s ++ [a]) = step (node s) a := by
  simp [node_append]

theorem left_append_singleton (s : List ℕ) (a : ℕ) :
    left (s ++ [a]) = left s + width s * (2 : ℝ)⁻¹ ^ (a + 2) := by
  simp [left, width, node_append_singleton, step]

theorem width_append_singleton (s : List ℕ) (a : ℕ) :
    width (s ++ [a]) = width s * (8 : ℝ)⁻¹ ^ (a + 1) := by
  simp [width, node_append_singleton, step]

/-- The width of a descendant `p` steps below a node of width `p.2`. -/
theorem foldl_step_snd (u : List ℕ) (p : ℝ × ℝ) : (u.foldl step p).2 = p.2 * ρ u := by
  induction u generalizing p with
  | nil => simp [ρ_nil]
  | cons a u ih =>
    rw [List.foldl_cons, ih, ρ_cons]
    simp [step]; ring

/-- Descendants stay inside the parent interval. -/
theorem foldl_step_mem (u : List ℕ) (p : ℝ × ℝ) (hp : 0 ≤ p.2) :
    p.1 ≤ (u.foldl step p).1 ∧ (u.foldl step p).1 + (u.foldl step p).2 ≤ p.1 + p.2 := by
  induction u generalizing p with
  | nil => simp
  | cons a u ih =>
    rw [List.foldl_cons]
    have h2 : (2 : ℝ)⁻¹ ^ (a + 2) ≤ 1 / 4 := by
      calc (2 : ℝ)⁻¹ ^ (a + 2) = (2 : ℝ)⁻¹ ^ a * (1 / 4) := by ring
        _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = 1 / 4 := by norm_num
    have h8 : (8 : ℝ)⁻¹ ^ (a + 1) ≤ 1 / 8 := by
      calc (8 : ℝ)⁻¹ ^ (a + 1) = (8 : ℝ)⁻¹ ^ a * (1 / 8) := by ring
        _ ≤ 1 * (1 / 8) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = 1 / 8 := by norm_num
    have hq : 0 ≤ (step p a).2 := by simp only [step]; positivity
    obtain ⟨ih1, ih2⟩ := ih (step p a) hq
    simp only [step] at ih1 ih2 ⊢
    constructor
    · nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (a + 2)]
    · nlinarith [mul_le_mul_of_nonneg_left h2 hp, mul_le_mul_of_nonneg_left h8 hp]

theorem width_pos (s : List ℕ) : 0 < width s := by
  induction s using List.reverseRecOn with
  | nil => simp [width, node]
  | append_singleton s a ih => rw [width_append_singleton]; positivity

theorem width_append (s u : List ℕ) : width (s ++ u) = width s * ρ u := by
  simp [width, node_append, foldl_step_snd]

theorem left_le_left_append (s u : List ℕ) : left s ≤ left (s ++ u) := by
  simpa [left, width, node_append] using
    (foldl_step_mem u (node s) (width_pos s).le).1

theorem right_append_le (s u : List ℕ) :
    left (s ++ u) + width (s ++ u) ≤ left s + width s := by
  simpa [left, width, node_append] using
    (foldl_step_mem u (node s) (width_pos s).le).2

theorem left_nil : left [] = 1 / 4 := by simp [left, node]

theorem width_nil : width [] = 1 / 2 := by simp [width, node]

/-- All intervals lie in `[1/4, 3/4]`. -/
theorem quarter_le_left (s : List ℕ) : 1 / 4 ≤ left s := by
  simpa [left_nil] using left_le_left_append [] s

theorem right_le_three_quarters (s : List ℕ) : left s + width s ≤ 3 / 4 := by
  have := right_append_le [] s
  simp only [List.nil_append, left_nil, width_nil] at this
  linarith

/-- The child `a` lies in `[left s + width s / 2 ^ (a + 2), left s + width s / 2 ^ (a + 1)]`. -/
theorem child_right_le (s : List ℕ) (a : ℕ) :
    left (s ++ [a]) + width (s ++ [a]) ≤ left s + width s * (2 : ℝ)⁻¹ ^ (a + 1) := by
  rw [left_append_singleton, width_append_singleton]
  have hw := (width_pos s).le
  have : (2 : ℝ)⁻¹ ^ (a + 2) + (8 : ℝ)⁻¹ ^ (a + 1) ≤ (2 : ℝ)⁻¹ ^ (a + 1) := by
    have h8 : (8 : ℝ)⁻¹ ^ (a + 1) ≤ (2 : ℝ)⁻¹ ^ (a + 2) := by
      calc (8 : ℝ)⁻¹ ^ (a + 1) = ((2 : ℝ)⁻¹ ^ (a + 2)) * ((4 : ℝ)⁻¹ ^ a * (1 / 2)) := by
            rw [show (8 : ℝ)⁻¹ = 2⁻¹ * 4⁻¹ by norm_num, mul_pow,
              show (2 : ℝ)⁻¹ ^ (a + 2) = 2⁻¹ ^ (a + 1) * 2⁻¹ by ring]
            ring
        _ ≤ (2 : ℝ)⁻¹ ^ (a + 2) * (1 * (1 / 2)) := by
            gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ ≤ (2 : ℝ)⁻¹ ^ (a + 2) := by nlinarith [pow_nonneg (show (0 : ℝ) ≤ 2⁻¹ by norm_num) (a + 2)]
    calc (2 : ℝ)⁻¹ ^ (a + 2) + (8 : ℝ)⁻¹ ^ (a + 1) ≤ 2 * (2 : ℝ)⁻¹ ^ (a + 2) := by linarith
      _ = (2 : ℝ)⁻¹ ^ (a + 1) := by ring
  nlinarith [mul_le_mul_of_nonneg_left this hw]

/-- Children lie in the left `3/8` of the parent interval. -/
theorem child_right_le_three_eighths (s : List ℕ) (a : ℕ) :
    left (s ++ [a]) + width (s ++ [a]) ≤ left s + width s * (3 / 8) := by
  have h := child_right_le s a
  have : (2 : ℝ)⁻¹ ^ (a + 1) ≤ 1 / 2 := by
    calc (2 : ℝ)⁻¹ ^ (a + 1) = (2 : ℝ)⁻¹ ^ a * (1 / 2) := by ring
      _ ≤ 1 * (1 / 2) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 2 := by norm_num
  -- in fact `≤ 1/4 + 1/8`
  have h2 : left (s ++ [a]) + width (s ++ [a]) ≤ left s + width s * ((2 : ℝ)⁻¹ ^ (a + 2) + 1 / 8) := by
    rw [left_append_singleton, width_append_singleton]
    have h8 : (8 : ℝ)⁻¹ ^ (a + 1) ≤ 1 / 8 := by
      calc (8 : ℝ)⁻¹ ^ (a + 1) = (8 : ℝ)⁻¹ ^ a * (1 / 8) := by ring
        _ ≤ 1 * (1 / 8) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
        _ = 1 / 8 := by norm_num
    nlinarith [mul_le_mul_of_nonneg_left h8 (width_pos s).le]
  have h4 : (2 : ℝ)⁻¹ ^ (a + 2) ≤ 1 / 4 := by
    calc (2 : ℝ)⁻¹ ^ (a + 2) = (2 : ℝ)⁻¹ ^ a * (1 / 4) := by ring
      _ ≤ 1 * (1 / 4) := by gcongr; exact pow_le_one₀ (by norm_num) (by norm_num)
      _ = 1 / 4 := by norm_num
  nlinarith [mul_le_mul_of_nonneg_left h4 (width_pos s).le]

/- ### The total relative width -/

/-- `∑ a, 8⁻¹ ^ (a + 1) = 1/7`. -/
theorem hasSum_eighth : HasSum (fun a : ℕ ↦ (8 : ℝ)⁻¹ ^ (a + 1)) (1 / 7) := by
  have := (hasSum_geometric_of_lt_one (r := (8 : ℝ)⁻¹) (by norm_num) (by norm_num)).mul_left 8⁻¹
  have e1 : (fun a : ℕ ↦ (8 : ℝ)⁻¹ ^ (a + 1)) = fun i ↦ 8⁻¹ * 8⁻¹ ^ i := by
    funext a; rw [pow_succ]; ring
  have e2 : (1 / 7 : ℝ) = 8⁻¹ * (1 - 8⁻¹)⁻¹ := by norm_num
  rw [e1, e2]; exact this

theorem sum_rho_le_aux (n : ℕ) :
    ∀ S : Finset (List ℕ), (∀ u ∈ S, u.length ≤ n) → ∑ u ∈ S, ρ u ≤ 2 := by
  induction n with
  | zero =>
    intro S hS
    have : S ⊆ {[]} := fun u hu ↦ by
      simpa [List.length_eq_zero_iff] using hS u hu
    calc ∑ u ∈ S, ρ u ≤ ∑ u ∈ ({[]} : Finset (List ℕ)), ρ u :=
          Finset.sum_le_sum_of_subset_of_nonneg this (fun u _ _ ↦ ρ_nonneg u)
      _ ≤ 2 := by simp [ρ_nil]
  | succ n ih =>
    intro S hS
    classical
    set A : Finset ℕ := S.biUnion fun u ↦ u.head?.toFinset
    set T : Finset (List ℕ) := S.image List.tail
    have hsub : S ⊆ insert [] ((A ×ˢ T).image fun p ↦ p.1 :: p.2) := by
      intro u hu
      rcases u with _ | ⟨a, t⟩
      · exact Finset.mem_insert_self _ _
      · refine Finset.mem_insert_of_mem (Finset.mem_image.2 ⟨(a, t), ?_, rfl⟩)
        refine Finset.mem_product.2 ⟨?_, ?_⟩
        · exact Finset.mem_biUnion.2 ⟨_, hu, by simp⟩
        · exact Finset.mem_image.2 ⟨_, hu, rfl⟩
    have hT : ∀ t ∈ T, t.length ≤ n := by
      intro t ht
      obtain ⟨u, hu, rfl⟩ := Finset.mem_image.1 ht
      have := hS u hu
      simp only [List.length_tail]; omega
    have hinj : Set.InjOn (fun p : ℕ × List ℕ ↦ p.1 :: p.2) ↑(A ×ˢ T) := by
      intro p _ q _ h
      simp only [List.cons.injEq] at h
      exact Prod.ext h.1 h.2
    have hA : ∑ a ∈ A, (8 : ℝ)⁻¹ ^ (a + 1) ≤ 1 / 7 :=
      hasSum_eighth.summable.sum_le_tsum _ (fun _ _ ↦ by positivity) |>.trans_eq
        hasSum_eighth.tsum_eq
    calc ∑ u ∈ S, ρ u ≤ ∑ u ∈ insert [] ((A ×ˢ T).image fun p ↦ p.1 :: p.2), ρ u :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub (fun u _ _ ↦ ρ_nonneg u)
      _ = ρ [] + ∑ u ∈ (A ×ˢ T).image (fun p ↦ p.1 :: p.2), ρ u :=
          Finset.sum_insert (by simp)
      _ = 1 + (∑ a ∈ A, (8 : ℝ)⁻¹ ^ (a + 1)) * ∑ t ∈ T, ρ t := by
          rw [Finset.sum_image hinj, Finset.sum_product, Finset.sum_mul, ρ_nil]
          simp [ρ_cons, Finset.mul_sum]
      _ ≤ 1 + (1 / 7) * 2 := by
          gcongr
          · exact Finset.sum_nonneg fun t _ ↦ ρ_nonneg t
          · exact ih T hT
      _ ≤ 2 := by norm_num

theorem sum_rho_le (S : Finset (List ℕ)) : ∑ u ∈ S, ρ u ≤ 2 :=
  sum_rho_le_aux (S.sup List.length) S fun _ hu ↦ Finset.le_sup hu

theorem summable_rho : Summable ρ := summable_of_sum_le ρ_nonneg sum_rho_le

theorem tsum_rho_le : ∑' u, ρ u ≤ 2 := summable_rho.tsum_le_of_sum_le sum_rho_le

end Funktor.ScottishBook52
