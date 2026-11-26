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
import FormalConjectures.ScottishBook.«165»

/-!
# Scottish Book Problem 165 in dimension one

`dimension_one`: if the points `p n` are dense in `[-1, 1]` and the images of the first three
points are not in monotone order, then the bi-Lipschitz constants of `p n ↦ q n` are unbounded,
for every injective choice of the images.
-/

namespace Funktor.Open.P165

open ScottishBook165 Set

variable {E : Type} [MetricSpace E]

theorem finite_ratios (p q : ℕ → E) (n : ℕ) :
    {r | ∃ i < n, ∃ j < n, i ≠ j ∧ r = dist (q i) (q j) / dist (p i) (p j)}.Finite := by
  refine ((Finset.range n ×ˢ Finset.range n).image
    fun ij : ℕ × ℕ ↦ dist (q ij.1) (q ij.2) / dist (p ij.1) (p ij.2)).finite_toSet.subset ?_
  rintro r ⟨i, hi, j, hj, -, rfl⟩
  simp only [Finset.coe_image, Set.mem_image, Finset.mem_coe, Finset.mem_product,
    Finset.mem_range]
  exact ⟨(i, j), ⟨hi, hj⟩, rfl⟩

theorem lip_nonneg (p q : ℕ → E) (n : ℕ) : 0 ≤ lip p q n := by
  refine Real.sSup_nonneg ?_
  rintro r ⟨i, -, j, -, -, rfl⟩
  positivity

theorem le_lip (p q : ℕ → E) {n i j : ℕ} (hi : i < n) (hj : j < n) (hij : i ≠ j) :
    dist (q i) (q j) / dist (p i) (p j) ≤ lip p q n :=
  le_csSup (finite_ratios p q n).bddAbove ⟨i, hi, j, hj, hij, rfl⟩

theorem dist_le_of_cost_le (p q : ℕ → E) (hp : Function.Injective p) {C : ℝ}
    (hC : ∀ n, cost p q n ≤ C) (i j : ℕ) : dist (q i) (q j) ≤ C * dist (p i) (p j) := by
  have hC0 : 0 ≤ C := by
    have := hC 0
    have h1 := lip_nonneg p q 0
    have h2 := lip_nonneg q p 0
    unfold cost at this
    linarith
  rcases eq_or_ne i j with rfl | hij
  · simp
  · have hpos : 0 < dist (p i) (p j) := dist_pos.mpr fun h ↦ hij (hp h)
    have h1 := le_lip p q (Nat.lt_succ_of_le (le_max_left i j))
      (Nat.lt_succ_of_le (le_max_right i j)) hij
    have h2 := lip_nonneg q p (max i j + 1)
    have h3 := hC (max i j + 1)
    unfold cost at h3
    rw [← div_le_iff₀ hpos]
    linarith

theorem cost_symm (p q : ℕ → E) (n : ℕ) : cost q p n = cost p q n := by
  unfold cost
  ring

theorem dimension_one : type_of% scottish_book_165.variants.dimension_one := by
  rintro p q hp hpI hdense hq h01 h12 hup hdown ⟨C, hC⟩
  have hqp := dist_le_of_cost_le p q hp hC
  have hpq := dist_le_of_cost_le q p hq (fun n ↦ by rw [cost_symm]; exact hC n)
  have hC0 : 0 ≤ C := by
    have := hC 0
    have h1 := lip_nonneg p q 0
    have h2 := lip_nonneg q p 0
    unfold cost at this
    linarith
  -- the map on the dense set and its Lipschitz extension
  have hg : ∀ i, Function.extend p q 0 (p i) = q i := fun i ↦ hp.extend_apply q 0 i
  have hlip : LipschitzOnWith ⟨C, hC0⟩ (Function.extend p q 0) (range p) := by
    refine LipschitzOnWith.of_dist_le_mul ?_
    rintro _ ⟨i, rfl⟩ _ ⟨j, rfl⟩
    rw [hg, hg]
    exact hqp i j
  obtain ⟨g, hglip, hgeq⟩ := hlip.extend_real
  have hgp : ∀ i, g (p i) = q i := fun i ↦ by rw [← hgeq (mem_range_self i), hg]
  have hcont : Continuous g := hglip.continuous
  -- the lower bound passes to the closure
  have hclosed : IsClosed {z : ℝ × ℝ | dist z.1 z.2 ≤ C * dist (g z.1) (g z.2)} :=
    isClosed_le (continuous_fst.dist continuous_snd)
      (continuous_const.mul ((hcont.comp continuous_fst).dist (hcont.comp continuous_snd)))
  have hsub : range p ×ˢ range p ⊆ {z : ℝ × ℝ | dist z.1 z.2 ≤ C * dist (g z.1) (g z.2)} := by
    rintro ⟨x, y⟩ ⟨⟨i, rfl⟩, ⟨j, rfl⟩⟩
    simp only [mem_ofPred_eq, hgp]
    exact hpq i j
  have hcl := closure_minimal hsub hclosed
  rw [closure_prod_eq] at hcl
  have hinj : InjOn g (Icc (-1 : ℝ) 1) := by
    intro x hx y hy hxy
    have := hcl (mk_mem_prod (hdense hx) (hdense hy))
    simp only [mem_ofPred_eq, hxy, dist_self, mul_zero] at this
    exact dist_le_zero.mp this
  rcases hcont.continuousOn.strictMonoOn_of_injOn_Icc' (by norm_num : (-1 : ℝ) ≤ 1) hinj
    with hm | ha
  · have a1 := hm (hpI 0) (hpI 1) h01
    have a2 := hm (hpI 1) (hpI 2) h12
    rw [hgp, hgp] at a1 a2
    exact hup ⟨a1, a2⟩
  · have a1 := ha (hpI 0) (hpI 1) h01
    have a2 := ha (hpI 1) (hpI 2) h12
    rw [hgp, hgp] at a1 a2
    exact hdown ⟨a2, a1⟩

end Funktor.Open.P165
