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
import FormalConjectures.ScottishBook.«72»

/-!
# Scottish Book Problem 72: compact convex hulls give the condition `(F₀)`

If the convex hull of every compact set is compact, then for `xₙ → 0` and `∑ |tₙ| < ∞` the series
`∑ tₙ xₙ` converges: finite sums `∑_{n ∈ T} tₙ xₙ` lie in `(∑_{n ∈ T} |tₙ|) • C`, where `C` is the
(compact, hence bounded) convex hull of `{0} ∪ {± xₙ}`.
-/

namespace Funktor.Open.P72

open ScottishBook72 Filter Topology Finset Pointwise

variable {E : Type} [AddCommGroup E] [Module ℝ E]

/-- A finite combination of points of a convex symmetric-type set lies in a multiple of it. -/
theorem sum_mem_smul (C : Set E) (hC : Convex ℝ C) (x : ℕ → E) (t : ℕ → ℝ)
    (h0 : (0 : E) ∈ C) (hx : ∀ n, x n ∈ C) (hx' : ∀ n, -x n ∈ C) (T : Finset ℕ) :
    ∑ n ∈ T, t n • x n ∈ (∑ n ∈ T, |t n|) • C := by
  rcases eq_or_lt_of_le (Finset.sum_nonneg fun n (_ : n ∈ T) ↦ abs_nonneg (t n)) with h | h
  · have hz : ∀ n ∈ T, t n = 0 := fun n hn ↦
      abs_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg fun n _ ↦ abs_nonneg (t n)).mp h.symm n hn)
    have hs0 : ∑ n ∈ T, t n • x n = 0 :=
      Finset.sum_eq_zero fun n hn ↦ by rw [hz n hn, zero_smul]
    rw [hs0, ← h]
    exact Set.mem_smul_set.mpr ⟨0, h0, zero_smul ℝ 0⟩
  · set τ := ∑ n ∈ T, |t n| with hτ
    refine Set.mem_smul_set.mpr ⟨∑ n ∈ T, (|t n| / τ) • (if 0 ≤ t n then x n else -x n), ?_, ?_⟩
    · refine hC.sum_mem (fun n _ ↦ div_nonneg (abs_nonneg _) h.le) ?_ fun n _ ↦ ?_
      · rw [← Finset.sum_div, div_self h.ne']
      · split_ifs
        · exact hx n
        · exact hx' n
    · simp only [Finset.smul_sum, smul_smul]
      refine Finset.sum_congr rfl fun n _ ↦ ?_
      rw [mul_div_cancel₀ _ h.ne']
      split_ifs with hn
      · rw [abs_of_nonneg hn]
      · rw [abs_of_neg (not_le.mp hn), neg_smul, smul_neg, neg_neg]

theorem main : type_of% scottish_book_72 := by
  intro E _ _ _ _ _ _ _ _ hE x t hx ht
  -- the compact set `{0} ∪ {± xₙ}` and its convex hull
  have hx' : Tendsto (fun n ↦ -x n) atTop (𝓝 0) := by simpa using hx.neg
  have hZ : IsCompact (insert (0 : E) (Set.range x) ∪ insert (0 : E) (Set.range fun n ↦ -x n)) :=
    hx.isCompact_insert_range.union hx'.isCompact_insert_range
  have hC := hE _ hZ
  set C := convexHull ℝ (insert (0 : E) (Set.range x) ∪ insert (0 : E) (Set.range fun n ↦ -x n))
    with hCdef
  have h0 : (0 : E) ∈ C := subset_convexHull ℝ _ (Or.inl (Set.mem_insert _ _))
  have hxC : ∀ n, x n ∈ C := fun n ↦
    subset_convexHull ℝ _ (Or.inl (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
  have hxC' : ∀ n, -x n ∈ C := fun n ↦
    subset_convexHull ℝ _ (Or.inr (Set.mem_insert_of_mem _ (Set.mem_range_self n)))
  have hbdd : Bornology.IsVonNBounded ℝ C := hC.totallyBounded.isVonNBounded ℝ
  -- the series is summable
  have hsum : Summable fun n ↦ t n • x n := by
    rw [summable_iff_vanishing]
    intro e he
    obtain ⟨r, hr, hre⟩ := (hbdd he).exists_pos
    obtain ⟨s, hs⟩ := summable_iff_vanishing.mp ht (Set.Iio r⁻¹) (Iio_mem_nhds (inv_pos.mpr hr))
    refine ⟨s, fun T hT ↦ ?_⟩
    obtain ⟨c, hc, hceq⟩ :=
      Set.mem_smul_set.mp (sum_mem_smul C (convex_convexHull ℝ _) x t h0 hxC hxC' T)
    have hτ0 : 0 ≤ ∑ n ∈ T, |t n| := Finset.sum_nonneg fun n _ ↦ abs_nonneg (t n)
    rcases eq_or_lt_of_le hτ0 with h | h
    · rw [← hceq, ← h, zero_smul]
      exact mem_of_mem_nhds he
    · have hlt : ∑ n ∈ T, |t n| < r⁻¹ := hs T hT
      have hle : r ≤ ‖(∑ n ∈ T, |t n|)⁻¹‖ := by
        rw [Real.norm_eq_abs, abs_of_pos (inv_pos.mpr h)]
        exact (le_inv_comm₀ hr h).mpr hlt.le
      obtain ⟨y, hy, hyc⟩ := Set.mem_smul_set.mp (hre _ hle hc)
      rw [← hceq, ← hyc, smul_smul, mul_inv_cancel₀ h.ne', one_smul]
      exact hy
  exact ⟨_, hsum.hasSum.tendsto_sum_nat⟩

theorem real : type_of% scottish_book_72.variants.real := by
  intro Z hZ
  rcases Z.eq_empty_or_nonempty with rfl | hne
  · simp
  · have h : convexHull ℝ Z = Set.Icc (sInf Z) (sSup Z) := by
      apply Set.Subset.antisymm
      · exact convexHull_min (fun z hz ↦ ⟨csInf_le hZ.bddBelow hz, le_csSup hZ.bddAbove hz⟩)
          (convex_Icc _ _)
      · obtain ⟨z, hz⟩ := id hne
        rw [← segment_eq_Icc ((csInf_le hZ.bddBelow hz).trans (le_csSup hZ.bddAbove hz))]
        exact segment_subset_convexHull (hZ.sInf_mem hne) (hZ.sSup_mem hne)
    rw [h]
    exact isCompact_Icc

end Funktor.Open.P72
