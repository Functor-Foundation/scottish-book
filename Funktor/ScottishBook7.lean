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
import FormalConjectures.ScottishBook.«7»

/-!
# Scottish Book Problem 7: closed convex infinite-dimensional sets need not be homeomorphic

Proof of `ScottishBook7.scottish_book_7`. In the Banach space `E = ℕ →ᵇ ℝ` (bounded sequences,
sup norm) take `C = E` and `D = {x | ∀ n, |x n| ≤ 2⁻ⁿ}`. Both are closed, convex and span
infinite-dimensional spaces. `D` is compact: it is the image of the compact cube
`∏ [-2⁻ⁿ, 2⁻ⁿ]` (product topology) under a continuous map, namely clamping each coordinate to
`[-2⁻ⁿ, 2⁻ⁿ]`; continuity holds because coordinates beyond `N` contribute at most `2 · 2⁻ᴺ` to
the sup distance. `E` is not compact, so `C` and `D` are not homeomorphic.
-/

namespace Funktor.ScottishBook7

open BoundedContinuousFunction Set

/-- The weights `2⁻ⁿ`. -/
noncomputable def c (n : ℕ) : ℝ := (1 / 2) ^ n

lemma c_pos (n : ℕ) : 0 < c n := by unfold c; positivity

lemma c_le_one (n : ℕ) : c n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)

lemma c_anti {m n : ℕ} (h : m ≤ n) : c n ≤ c m := pow_le_pow_of_le_one (by norm_num) (by norm_num) h

/-- Clamping `t` to `[-c n, c n]`. -/
noncomputable def clamp (n : ℕ) (t : ℝ) : ℝ := max (-c n) (min (c n) t)

lemma abs_clamp_le (n : ℕ) (t : ℝ) : |clamp n t| ≤ c n := by
  unfold clamp
  rw [abs_le]
  exact ⟨le_max_left _ _, max_le (by linarith [c_pos n]) (min_le_left _ _)⟩

lemma clamp_of_mem {n : ℕ} {t : ℝ} (h : t ∈ Icc (-c n) (c n)) : clamp n t = t := by
  unfold clamp
  rw [min_eq_right h.2, max_eq_right h.1]

lemma abs_clamp_sub_le (n : ℕ) (s t : ℝ) : |clamp n s - clamp n t| ≤ |s - t| := by
  have h := abs_le.mp (le_refl |s - t|)
  rw [abs_le]
  constructor <;> · simp only [clamp, max_def, min_def]; split_ifs <;> linarith

/-- Clamping all coordinates gives a bounded sequence. -/
noncomputable def Φ (t : ℕ → ℝ) : ℕ →ᵇ ℝ :=
  ofNormedAddCommGroupDiscrete (fun n ↦ clamp n (t n)) 1 fun n ↦ by
    rw [Real.norm_eq_abs]
    exact (abs_clamp_le n (t n)).trans (c_le_one n)

@[simp] lemma Φ_apply (t : ℕ → ℝ) (n : ℕ) : Φ t n = clamp n (t n) := rfl

lemma continuous_Φ : Continuous Φ := by
  refine continuous_iff_continuousAt.mpr fun t ↦ Metric.tendsto_nhds.mpr fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ :=
    exists_pow_lt_of_lt_one (by positivity : 0 < ε / 4) (by norm_num : (1 / 2 : ℝ) < 1)
  have hev : ∀ᶠ s in nhds t, ∀ n ∈ Finset.range N, dist (s n) (t n) < ε / 2 :=
    (Finset.eventually_all _).mpr fun n _ ↦
      ((continuous_apply n).tendsto t).eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hev] with s hs
  refine lt_of_le_of_lt (b := ε / 2) ((dist_le (by positivity)).mpr fun n ↦ ?_) (by linarith)
  rw [Φ_apply, Φ_apply, Real.dist_eq]
  by_cases hn : n < N
  · exact (abs_clamp_sub_le n _ _).trans (le_of_lt (by simpa [Real.dist_eq] using hs n (by simpa)))
  · have h1 := abs_clamp_le n (s n)
    have h2 := abs_clamp_le n (t n)
    have h3 : c n ≤ c N := c_anti (not_lt.mp hn)
    have h4 : c N < ε / 4 := hN
    calc |clamp n (s n) - clamp n (t n)| ≤ |clamp n (s n)| + |clamp n (t n)| := abs_sub _ _
      _ ≤ ε / 2 := by linarith

/-- The cube `∏ [-c n, c n]` in the product topology. -/
def Q : Set (ℕ → ℝ) := univ.pi fun n ↦ Icc (-c n) (c n)

lemma convex_Q : Convex ℝ Q := convex_pi fun _ _ ↦ convex_Icc _ _

lemma Φ_of_mem {t : ℕ → ℝ} (ht : t ∈ Q) (n : ℕ) : Φ t n = t n := clamp_of_mem (ht n (mem_univ n))

/-- The compact "Hilbert cube" in `ℕ →ᵇ ℝ`. -/
noncomputable def D : Set (ℕ →ᵇ ℝ) := Φ '' Q

lemma isCompact_D : IsCompact D :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).image continuous_Φ

lemma convex_D : Convex ℝ D := by
  rintro _ ⟨s, hs, rfl⟩ _ ⟨t, ht, rfl⟩ a b ha hb hab
  have hm := convex_Q hs ht ha hb hab
  refine ⟨a • s + b • t, hm, ?_⟩
  ext n
  simp only [Φ_of_mem hm, coe_add, coe_smul, Pi.add_apply, Pi.smul_apply, smul_eq_mul,
    Φ_of_mem hs, Φ_of_mem ht]

/-- The points `c k · e_k` of the cube. -/
noncomputable def x (k : ℕ) : ℕ →ᵇ ℝ := Φ (Pi.single k (c k))

lemma single_mem_Q (k : ℕ) : (Pi.single k (c k) : ℕ → ℝ) ∈ Q := by
  intro n _
  by_cases h : n = k
  · subst h; simp [neg_le_self (c_pos n).le]
  · simp [h, (c_pos n).le]

lemma x_apply (k n : ℕ) : x k n = (Pi.single k (c k) : ℕ → ℝ) n := Φ_of_mem (single_mem_Q k) n

lemma linearIndependent_x : LinearIndependent ℝ x := by
  rw [linearIndependent_iff']
  intro s g hg i hi
  have h := congrArg (evalCLM ℝ i) hg
  rw [map_sum, map_zero] at h
  simp only [map_smul, evalCLM_apply, x_apply, smul_eq_mul] at h
  rw [Finset.sum_eq_single i (fun j _ hji ↦ by simp [Ne.symm hji])
    (fun h' ↦ absurd hi h')] at h
  simpa [(c_pos i).ne'] using h

lemma zero_mem_D : (0 : ℕ →ᵇ ℝ) ∈ D :=
  ⟨0, fun n _ ↦ ⟨by simp [(c_pos n).le], (c_pos n).le⟩, by
    ext n
    simp [Φ_apply, clamp, (c_pos n).le]⟩

lemma not_finiteDimensional_D : ¬ FiniteDimensional ℝ (vectorSpan ℝ D) := by
  intro hfin
  have hmem : ∀ k, x k ∈ vectorSpan ℝ D := fun k ↦ by
    have hxD : x k ∈ D := ⟨_, single_mem_Q k, rfl⟩
    simpa using vsub_mem_vectorSpan ℝ hxD zero_mem_D
  have hli : LinearIndependent ℝ fun k ↦ (⟨x k, hmem k⟩ : vectorSpan ℝ D) :=
    LinearIndependent.of_comp (vectorSpan ℝ D).subtype linearIndependent_x
  have := hli.finite
  exact not_finite ℕ

theorem scottish_book_7 : type_of% ScottishBook7.scottish_book_7 := by
  intro h
  have hD := isCompact_D
  have hnot := not_finiteDimensional_D
  have huniv : ¬ FiniteDimensional ℝ (vectorSpan ℝ (univ : Set (ℕ →ᵇ ℝ))) := fun hfin ↦
    hnot (Submodule.finiteDimensional_of_le (vectorSpan_mono ℝ (subset_univ D)))
  obtain ⟨e⟩ := h (ℕ →ᵇ ℝ) univ D convex_univ isClosed_univ huniv convex_D hD.isClosed hnot
  have : Nontrivial (ℕ →ᵇ ℝ) := ⟨⟨x 0, 0, fun h0 ↦ by
    have := congrArg (fun f : ℕ →ᵇ ℝ ↦ f 0) h0
    simp [x_apply, (c_pos 0).ne'] at this⟩⟩
  have : CompactSpace D := isCompact_iff_compactSpace.mp hD
  exact noncompact_univ (ℕ →ᵇ ℝ) (isCompact_iff_compactSpace.mpr e.symm.compactSpace)

/-- The printed 2015 wording (without "closed") follows from the main statement. -/
theorem scottish_book_7_variants_not_closed :
    type_of% ScottishBook7.scottish_book_7.variants.not_closed := fun h ↦
  scottish_book_7 fun E _ _ _ C D hC _ hCf hD _ hDf ↦ h E C D hC hCf hD hDf

end Funktor.ScottishBook7
