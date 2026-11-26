/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import FormalConjecturesForMathlib.Analysis.Normed.Steinitz
public import FormalConjecturesForMathlib.Logic.Equiv.PrefixChain

/-!
# The Lévy–Steinitz construction

Let `x : ℕ → E` (finite-dimensional `E`) have sums `a` and `b` along two rearrangements `σ`, `τ`.
Steps of the proof :
* S2b `exists_block`: beyond any finite set there is a finite block of small terms with sum close to
  `b - a` (the difference of two long initial segments).
* `exists_list_finset_of_norm_le`: the Steinitz lemma in the form used here (a finite set of terms
  of norm at most `δ` listed so that every partial sum is within `2 d δ` of the matching fraction
  of the total), with the rounding estimate `norm_floor_div_sub_smul_le`.
* S2c `exists_approx`: every point `a + c (b - a)`, `c ≥ 0`, is approximated by sums over finite
  supersets of any given finite set: an initial segment, `⌊c⌋` blocks, and a prefix of one more
  block ordered by the Steinitz lemma (`exists_frac`, whose core is
  `exists_subset_norm_sum_sub_smul_le`: a subset of a finite set of small terms with sum close to
  a given fraction of the total).
* S2d `exists_step`: one step of the recursion (the list lemmas
  `nodup_append_of_toFinset_eq_sdiff`, `mem_append_iff_of_toFinset_eq_sdiff`,
  `sum_map_append_of_toFinset_eq_sdiff` describe the extension, `norm_sum_sdiff_toFinset_le`
  bounds the sum of the added terms and `norm_sum_append_take_sub_le` its partial sums).
* S2e `exists_perm_of_approx`: the assembly of the steps into a permutation of `ℕ`. The start
  `exists_list_start` and the step at scale `1 / 2 ^ n` (`exists_step_one_div_two_pow`) feed the
  general `exists_perm_of_chain` (a rearrangement from a chain of extensions), whose convergence
  along the chain of lists is `tendsto_of_prefix_chain`.

## References

* P. Lévy (1905) and E. Steinitz, J. Reine Angew. Math. 143 (1913), 128–175: in finite dimensions
  the set of sums of rearrangements of a series is an affine subspace (Lévy–Steinitz theorem).
-/

@[expose] public section

namespace LevySteinitz

open Finset Filter Topology Module

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The first `N` indices of the rearrangement `σ`. -/
def seg (σ : Equiv.Perm ℕ) (N : ℕ) : Finset ℕ := (range N).image σ

omit [NormedSpace ℝ E] in
lemma sum_seg (x : ℕ → E) (σ : Equiv.Perm ℕ) (N : ℕ) :
    ∑ j ∈ seg σ N, x j = ∑ i ∈ range N, x (σ i) :=
  Finset.sum_image fun _ _ _ _ h ↦ σ.injective h

lemma seg_mono (σ : Equiv.Perm ℕ) {N N' : ℕ} (h : N ≤ N') : seg σ N ⊆ seg σ N' :=
  Finset.image_subset_image (Finset.range_subset_range.2 h)

lemma exists_seg_superset (σ : Equiv.Perm ℕ) (G : Finset ℕ) (N₀ : ℕ) :
    ∃ N ≥ N₀, G ⊆ seg σ N := by
  refine ⟨max N₀ (G.sup σ.symm + 1), le_max_left _ _, fun j hj ↦ ?_⟩
  refine Finset.mem_image.2 ⟨σ.symm j, Finset.mem_range.2 ?_, σ.apply_symm_apply j⟩
  have := Finset.le_sup (f := σ.symm) hj
  omega

omit [NormedSpace ℝ E] in
/-- The terms of a series with a convergent rearrangement tend to zero. -/
lemma tendsto_terms {x : ℕ → E} {σ : Equiv.Perm ℕ} {a : E}
    (hσ : Tendsto (fun N ↦ ∑ i ∈ range N, x (σ i)) atTop (𝓝 a)) : Tendsto x atTop (𝓝 0) := by
  have h1 : Tendsto (fun N ↦ x (σ N)) atTop (𝓝 0) := by
    have h2 := (hσ.comp (tendsto_add_atTop_nat 1)).sub hσ
    rw [sub_self] at h2
    refine h2.congr fun N ↦ ?_
    simp [Function.comp, Finset.sum_range_succ]
  have h3 : Tendsto σ.symm atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]
    exact σ.symm.injective.tendsto_cofinite
  have := h1.comp h3
  convert this using 1
  funext j
  simp

omit [NormedSpace ℝ E] in
/-- Indices of terms of norm at least `δ`. -/
lemma finite_large {x : ℕ → E} (h : Tendsto x atTop (𝓝 0)) {δ : ℝ} (hδ : 0 < δ) :
    {j | δ ≤ ‖x j‖}.Finite := by
  have : ∀ᶠ j in atTop, ‖x j‖ < δ := by
    have := (tendsto_norm_zero.comp h).eventually (gt_mem_nhds hδ)
    simpa using this
  rw [← Nat.cofinite_eq_atTop] at this
  have := Filter.eventually_cofinite.1 this
  simpa [not_lt] using this

omit [NormedSpace ℝ E] in
/-- **Blocks (S2b).** Beyond any finite set there is a finite block of terms of norm `< ε` whose
sum is within `ε` of `b - a`. -/
lemma exists_block {x : ℕ → E} {σ τ : Equiv.Perm ℕ} {a b : E}
    (hσ : Tendsto (fun N ↦ ∑ i ∈ range N, x (σ i)) atTop (𝓝 a))
    (hτ : Tendsto (fun N ↦ ∑ i ∈ range N, x (τ i)) atTop (𝓝 b))
    (F : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : Finset ℕ, Disjoint D F ∧ (∀ j ∈ D, ‖x j‖ < ε) ∧ ‖∑ j ∈ D, x j - (b - a)‖ < ε := by
  obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hσ (ε / 2) (by positivity)
  obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.1 hτ (ε / 2) (by positivity)
  set L := (finite_large (tendsto_terms hσ) hε).toFinset
  obtain ⟨N, hN, hGN⟩ := exists_seg_superset σ (F ∪ L) N₀
  obtain ⟨M, hM, hNM⟩ := exists_seg_superset τ (seg σ N) M₀
  refine ⟨seg τ M \ seg σ N, ?_, fun j hj ↦ ?_, ?_⟩
  · exact Finset.disjoint_of_subset_right (Finset.subset_union_left.trans hGN)
      Finset.sdiff_disjoint
  · have hjN := (Finset.mem_sdiff.1 hj).2
    by_contra hge
    exact hjN (hGN (Finset.mem_union_right _ (by simpa [L] using not_lt.1 hge)))
  · rw [Finset.sum_sdiff_eq_sub hNM, sum_seg, sum_seg]
    have h1 := hN₀ N hN
    have h2 := hM₀ M hM
    rw [dist_eq_norm] at h1 h2
    calc ‖∑ i ∈ range M, x (τ i) - ∑ i ∈ range N, x (σ i) - (b - a)‖
        = ‖(∑ i ∈ range M, x (τ i) - b) - (∑ i ∈ range N, x (σ i) - a)‖ := by congr 1; abel
      _ ≤ ‖∑ i ∈ range M, x (τ i) - b‖ + ‖∑ i ∈ range N, x (σ i) - a‖ := norm_sub_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h2 h1
      _ = ε := add_halves ε

omit [NormedSpace ℝ E] in
/-- If every term has norm at most `δ`, the average `‖∑ j ∈ G, x j‖ / #G` is at most `δ`. -/
lemma norm_sum_div_card_le {α : Type*} {G : Finset α} {x : α → E} {δ : ℝ} (hδ : 0 ≤ δ)
    (hG : ∀ j ∈ G, ‖x j‖ ≤ δ) : ‖∑ j ∈ G, x j‖ / G.card ≤ δ := by
  rcases Nat.eq_zero_or_pos G.card with hm | hm
  · rw [hm, Nat.cast_zero, div_zero]; exact hδ
  · rw [div_le_iff₀ (by exact_mod_cast hm)]
    calc ‖∑ j ∈ G, x j‖ ≤ ∑ j ∈ G, ‖x j‖ := norm_sum_le _ _
      _ ≤ ∑ _j ∈ G, δ := Finset.sum_le_sum hG
      _ = δ * G.card := by rw [Finset.sum_const, nsmul_eq_mul, mul_comm]

/-- **Steinitz order of small terms.** A finite set of terms of norm at most `δ` can be listed so
that the partial sum of the first `k` terms is within `2 d δ` of `(k / #G)` times the total. -/
lemma exists_list_finset_of_norm_le [FiniteDimensional ℝ E] {α : Type*} [DecidableEq α]
    (G : Finset α) (x : α → E) {δ : ℝ} (hδ : 0 ≤ δ) (hG : ∀ j ∈ G, ‖x j‖ ≤ δ) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = G ∧ ∀ k ≤ l.length,
      ‖((l.take k).map x).sum - ((k : ℝ) / G.card) • ∑ j ∈ G, x j‖ ≤ finrank ℝ E * (2 * δ) := by
  obtain ⟨l, hnd, hlG, hl⟩ := Steinitz.exists_list_finset G x hδ hG
  refine ⟨l, hnd, hlG, fun k hk ↦ (hl k hk).trans ?_⟩
  rw [two_mul]
  gcongr
  exact norm_sum_div_card_le hδ hG

/-- Rounding `r m` down to an integer moves `r • S` by at most `η` when `‖S‖ ≤ m η`. -/
lemma norm_floor_div_sub_smul_le {r : ℝ} (hr : 0 ≤ r) (S : E) {m : ℕ} {η : ℝ} (hη : 0 ≤ η)
    (hS : ‖S‖ ≤ m * η) : ‖((⌊r * m⌋₊ : ℝ) / m - r) • S‖ ≤ η := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have : S = 0 := norm_le_zero_iff.1 (by simpa using hS)
    simp [this, hη]
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hk1 : (⌊r * m⌋₊ : ℝ) ≤ r * m := Nat.floor_le (by positivity)
  have hk2 : r * m < ⌊r * m⌋₊ + 1 := Nat.lt_floor_add_one _
  have habs : |(⌊r * m⌋₊ : ℝ) / m - r| ≤ 1 / m := by
    rw [show (⌊r * m⌋₊ : ℝ) / m - r = ((⌊r * m⌋₊ : ℝ) - r * m) / m by field_simp, abs_div,
      abs_of_pos hm']
    refine div_le_div_of_nonneg_right ?_ hm'.le
    rw [abs_le]
    constructor <;> linarith
  rw [norm_smul, Real.norm_eq_abs]
  calc |(⌊r * m⌋₊ : ℝ) / m - r| * ‖S‖ ≤ 1 / m * (m * η) :=
        mul_le_mul habs hS (norm_nonneg _) (by positivity)
    _ = η := by field_simp

/-- If `v` is within `A` of `t • S` with `0 ≤ t ≤ 1`, then `‖v‖ ≤ A + ‖S‖`. -/
lemma norm_le_of_norm_sub_smul_le {v S : E} {t A : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1)
    (h : ‖v - t • S‖ ≤ A) : ‖v‖ ≤ A + ‖S‖ := by
  have h1 := norm_le_insert' v (t • S)
  have h2 : ‖t • S‖ ≤ ‖S‖ := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg ht0]
    exact mul_le_of_le_one_left (norm_nonneg _) ht1
  linarith

/-- **Fractions of a finite set of small terms.** If every term of a finite set `D` has norm at
most `η` and `0 ≤ r ≤ 1`, some subset of `D` (a prefix in a Steinitz order) has sum within
`(2 d + 1) η` of `r` times the total, where `d = finrank ℝ E`. -/
lemma exists_subset_norm_sum_sub_smul_le [FiniteDimensional ℝ E] {α : Type*} [DecidableEq α]
    (D : Finset α) (x : α → E) {η : ℝ} (hη : 0 ≤ η) (hD : ∀ j ∈ D, ‖x j‖ ≤ η) {r : ℝ}
    (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ P ⊆ D, ‖∑ j ∈ P, x j - r • ∑ j ∈ D, x j‖ ≤ (2 * finrank ℝ E + 1) * η := by
  obtain ⟨l, hnd, hlD, hl⟩ := exists_list_finset_of_norm_le D x hη hD
  set S := ∑ j ∈ D, x j
  set k := ⌊r * D.card⌋₊
  have hkl : k ≤ l.length := by
    rw [← List.toFinset_card_of_nodup hnd, hlD]
    exact Nat.floor_le_of_le (mul_le_of_le_one_left (Nat.cast_nonneg _) hr1)
  refine ⟨(l.take k).toFinset, fun j hj ↦ ?_, ?_⟩
  · rw [← hlD]
    exact List.mem_toFinset.2 (List.mem_of_mem_take (List.mem_toFinset.1 hj))
  rw [List.sum_toFinset _ (hnd.sublist (List.take_sublist _ _))]
  have h2 : ‖((k : ℝ) / D.card - r) • S‖ ≤ η :=
    norm_floor_div_sub_smul_le hr0 S hη ((norm_sum_le_of_le D hD).trans (by simp))
  calc ‖((l.take k).map x).sum - r • S‖
      = ‖(((l.take k).map x).sum - ((k : ℝ) / D.card) • S) + ((k : ℝ) / D.card - r) • S‖ := by
        congr 1; rw [sub_smul]; abel
    _ ≤ finrank ℝ E * (2 * η) + η := (norm_add_le _ _).trans (add_le_add (hl k hkl) h2)
    _ = (2 * finrank ℝ E + 1) * η := by ring

/-- **Fractions of a block.** Beyond any finite set there is a finite set whose sum is within `ε`
of `r (b - a)`, `0 ≤ r ≤ 1`: a prefix of a block in a Steinitz order. -/
lemma exists_frac [FiniteDimensional ℝ E] {x : ℕ → E} {σ τ : Equiv.Perm ℕ} {a b : E}
    (hσ : Tendsto (fun N ↦ ∑ i ∈ range N, x (σ i)) atTop (𝓝 a))
    (hτ : Tendsto (fun N ↦ ∑ i ∈ range N, x (τ i)) atTop (𝓝 b))
    (F : Finset ℕ) {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r ≤ 1) :
    ∃ P : Finset ℕ, Disjoint P F ∧ ‖∑ j ∈ P, x j - r • (b - a)‖ < ε := by
  set η := ε / (2 * (finrank ℝ E : ℝ) + 3)
  have hη : 0 < η := by positivity
  obtain ⟨D, hDF, hDsmall, hDsum⟩ := exists_block hσ hτ F hη
  obtain ⟨P, hPD, hP⟩ := exists_subset_norm_sum_sub_smul_le D x hη.le
    (fun j hj ↦ (hDsmall j hj).le) hr0 hr1
  refine ⟨P, Finset.disjoint_of_subset_left hPD hDF, ?_⟩
  have h3 : ‖r • ∑ j ∈ D, x j - r • (b - a)‖ ≤ η := by
    rw [← smul_sub, norm_smul, Real.norm_eq_abs, abs_of_nonneg hr0]
    exact (mul_le_of_le_one_left (norm_nonneg _) hr1).trans hDsum.le
  have hε' : ε = (2 * (finrank ℝ E : ℝ) + 3) * η := by
    simp only [η]
    field_simp
  calc ‖∑ j ∈ P, x j - r • (b - a)‖
      ≤ ‖∑ j ∈ P, x j - r • ∑ j ∈ D, x j‖ + ‖r • ∑ j ∈ D, x j - r • (b - a)‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ (2 * finrank ℝ E + 1) * η + η := add_le_add hP h3
    _ < ε := by rw [hε']; linarith

omit [NormedSpace ℝ E] in
lemma exists_mult {x : ℕ → E} {σ τ : Equiv.Perm ℕ} {a b : E}
    (hσ : Tendsto (fun N ↦ ∑ i ∈ range N, x (σ i)) atTop (𝓝 a))
    (hτ : Tendsto (fun N ↦ ∑ i ∈ range N, x (τ i)) atTop (𝓝 b)) :
    ∀ q : ℕ, ∀ (F : Finset ℕ) (ε : ℝ), 0 < ε →
      ∃ B : Finset ℕ, F ⊆ B ∧ ‖∑ j ∈ B, x j - (a + q • (b - a))‖ < ε := by
  intro q
  induction q with
  | zero =>
    intro F ε hε
    obtain ⟨N₀, hN₀⟩ := Metric.tendsto_atTop.1 hσ ε hε
    obtain ⟨N, hN, hFN⟩ := exists_seg_superset σ F N₀
    refine ⟨seg σ N, hFN, ?_⟩
    rw [sum_seg, zero_smul, add_zero, ← dist_eq_norm]
    exact hN₀ N hN
  | succ q ih =>
    intro F ε hε
    obtain ⟨B, hFB, hB⟩ := ih F (ε / 2) (by positivity)
    obtain ⟨D, hDB, -, hD⟩ := exists_block hσ hτ B (by positivity : (0 : ℝ) < ε / 2)
    refine ⟨B ∪ D, hFB.trans Finset.subset_union_left, ?_⟩
    rw [Finset.sum_union hDB.symm]
    calc ‖∑ j ∈ B, x j + ∑ j ∈ D, x j - (a + (q + 1) • (b - a))‖
        = ‖(∑ j ∈ B, x j - (a + q • (b - a))) + (∑ j ∈ D, x j - (b - a))‖ := by
          congr 1; rw [succ_nsmul]; abel
      _ ≤ ‖∑ j ∈ B, x j - (a + q • (b - a))‖ + ‖∑ j ∈ D, x j - (b - a)‖ := norm_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add hB hD
      _ = ε := add_halves ε

/-- **Approximation (S2c).** Every point `a + c (b - a)`, `c ≥ 0`, is within `ε` of the sum over
some finite superset of any given finite set. -/
lemma exists_approx [FiniteDimensional ℝ E] {x : ℕ → E} {σ τ : Equiv.Perm ℕ} {a b : E}
    (hσ : Tendsto (fun N ↦ ∑ i ∈ range N, x (σ i)) atTop (𝓝 a))
    (hτ : Tendsto (fun N ↦ ∑ i ∈ range N, x (τ i)) atTop (𝓝 b))
    {c : ℝ} (hc : 0 ≤ c) (F : Finset ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ B : Finset ℕ, F ⊆ B ∧ ‖∑ j ∈ B, x j - (a + c • (b - a))‖ < ε := by
  set q := ⌊c⌋₊
  set r := c - q
  have hr0 : 0 ≤ r := sub_nonneg.2 (Nat.floor_le hc)
  have hr1 : r ≤ 1 := by have := Nat.lt_floor_add_one c; simp only [r]; linarith
  obtain ⟨B, hFB, hB⟩ := exists_mult hσ hτ q F (ε / 2) (by positivity)
  obtain ⟨P, hPB, hP⟩ := exists_frac hσ hτ B (by positivity : (0 : ℝ) < ε / 2) hr0 hr1
  refine ⟨B ∪ P, hFB.trans Finset.subset_union_left, ?_⟩
  rw [Finset.sum_union hPB.symm]
  have hc' : c • (b - a) = q • (b - a) + r • (b - a) := by
    rw [← Nat.cast_smul_eq_nsmul ℝ, ← add_smul]
    congr 1
    simp only [r]
    ring
  calc ‖∑ j ∈ B, x j + ∑ j ∈ P, x j - (a + c • (b - a))‖
      = ‖(∑ j ∈ B, x j - (a + q • (b - a))) + (∑ j ∈ P, x j - r • (b - a))‖ := by
        congr 1; rw [hc']; abel
    _ ≤ ‖∑ j ∈ B, x j - (a + q • (b - a))‖ + ‖∑ j ∈ P, x j - r • (b - a)‖ := norm_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add hB hP
    _ = ε := add_halves ε

/-- Appending to a nodup list `C` a nodup listing of `B \ C` gives a nodup list. -/
lemma nodup_append_of_toFinset_eq_sdiff {α : Type*} [DecidableEq α] {C l : List α}
    {B : Finset α} (hC : C.Nodup) (hl : l.Nodup) (hlB : l.toFinset = B \ C.toFinset) :
    (C ++ l).Nodup := by
  refine List.nodup_append.2 ⟨hC, hl, ?_⟩
  rintro a ha b hb rfl
  have : a ∈ B \ C.toFinset := by rw [← hlB]; exact List.mem_toFinset.2 hb
  exact (Finset.mem_sdiff.1 this).2 (List.mem_toFinset.2 ha)

/-- Appending to `C ⊆ B` a listing of `B \ C` gives a listing of `B`. -/
lemma mem_append_iff_of_toFinset_eq_sdiff {α : Type*} [DecidableEq α] {C l : List α}
    {B : Finset α} (hCB : C.toFinset ⊆ B) (hlB : l.toFinset = B \ C.toFinset) (j : α) :
    j ∈ C ++ l ↔ j ∈ B := by
  have h : j ∈ C → j ∈ B := fun h ↦ hCB (List.mem_toFinset.2 h)
  rw [List.mem_append, ← List.mem_toFinset (l := l), hlB, Finset.mem_sdiff, List.mem_toFinset]
  tauto

/-- Appending to a nodup list `C ⊆ B` a nodup listing of `B \ C` gives a list whose sum is the sum
over `B`. -/
lemma sum_map_append_of_toFinset_eq_sdiff {α M : Type*} [DecidableEq α] [AddCommMonoid M]
    (x : α → M) {C l : List α} {B : Finset α} (hC : C.Nodup) (hl : l.Nodup)
    (hCB : C.toFinset ⊆ B) (hlB : l.toFinset = B \ C.toFinset) :
    ((C ++ l).map x).sum = ∑ j ∈ B, x j := by
  rw [List.map_append, List.sum_append, ← List.sum_toFinset _ hC, ← List.sum_toFinset _ hl, hlB,
    add_comm, Finset.sum_sdiff hCB]

omit [NormedSpace ℝ E] in
/-- If the sums over a nodup list `C` and over a finite set `B ⊇ C` are both close to `z`, the
sum over `B \ C` is small. -/
lemma norm_sum_sdiff_toFinset_le {α : Type*} [DecidableEq α] {x : α → E} {C : List α}
    {B : Finset α} (hC : C.Nodup) (hCB : C.toFinset ⊆ B) (z : E) :
    ‖∑ j ∈ B \ C.toFinset, x j‖ ≤ ‖∑ j ∈ B, x j - z‖ + ‖(C.map x).sum - z‖ := by
  rw [show ∑ j ∈ B \ C.toFinset, x j = (∑ j ∈ B, x j - z) - ((C.map x).sum - z) by
    rw [← List.sum_toFinset _ hC, ← Finset.sum_sdiff hCB]; abel]
  exact norm_sub_le _ _

/-- If `l` lists a finite set `G` and its `k`-th partial sum is within `A` of the fraction
`k / |G|` of the total, then appending the first `k` terms of `l` to a list `C` with sum within `ε`
of `z` gives a sum within `ε + A + ‖∑ G‖` of `z`. -/
lemma norm_sum_append_take_sub_le {α : Type*} [DecidableEq α] {x : α → E} {C l : List α}
    {G : Finset α} {z : E} {ε A : ℝ} {k : ℕ} (hCz : ‖(C.map x).sum - z‖ ≤ ε) (hl : l.Nodup)
    (hlG : l.toFinset = G) (hk : k ≤ l.length)
    (hA : ‖((l.take k).map x).sum - ((k : ℝ) / G.card) • ∑ j ∈ G, x j‖ ≤ A) :
    ‖((C ++ l.take k).map x).sum - z‖ ≤ ε + (A + ‖∑ j ∈ G, x j‖) := by
  have hlen : l.length = G.card := by rw [← List.toFinset_card_of_nodup hl, hlG]
  have hk1 : (k : ℝ) / G.card ≤ 1 :=
    div_le_one_of_le₀ (by exact_mod_cast hlen ▸ hk) (Nat.cast_nonneg _)
  rw [List.map_append, List.sum_append]
  calc ‖(C.map x).sum + ((l.take k).map x).sum - z‖
      = ‖((C.map x).sum - z) + ((l.take k).map x).sum‖ := by congr 1; abel
    _ ≤ ‖(C.map x).sum - z‖ + ‖((l.take k).map x).sum‖ := norm_add_le _ _
    _ ≤ ε + (A + ‖∑ j ∈ G, x j‖) :=
      add_le_add hCz (norm_le_of_norm_sub_smul_le (by positivity) hk1 hA)

/-- **One step of the construction (S2d).** A nodup list `C` whose sum is within `δ` of `z` and
which contains every index of a term of norm `≥ δ` extends to `C ++ L` with sum within `δ / 2`,
containing `n` and every index of a term of norm `≥ δ / 2`, and with every intermediate partial sum
within `(2d + 3) δ` of `z`. -/
lemma exists_step [FiniteDimensional ℝ E] {x : ℕ → E} {z : E} (hx : Tendsto x atTop (𝓝 0))
    (happrox : ∀ F : Finset ℕ, ∀ ε > 0, ∃ B : Finset ℕ, F ⊆ B ∧ ‖∑ j ∈ B, x j - z‖ < ε)
    (C : List ℕ) (hC : C.Nodup) {δ : ℝ} (hδ : 0 < δ) (hCz : ‖(C.map x).sum - z‖ < δ)
    (hlarge : ∀ j, δ ≤ ‖x j‖ → j ∈ C) (n : ℕ) :
    ∃ L : List ℕ, (C ++ L).Nodup ∧ ‖((C ++ L).map x).sum - z‖ < δ / 2 ∧
      (∀ j, δ / 2 ≤ ‖x j‖ → j ∈ C ++ L) ∧ n ∈ C ++ L ∧
      ∀ k ≤ L.length, ‖((C ++ L.take k).map x).sum - z‖ ≤ (2 * finrank ℝ E + 3) * δ := by
  set F := C.toFinset ∪ {n} ∪ (finite_large hx (by positivity : (0 : ℝ) < δ / 2)).toFinset
  obtain ⟨B, hFB, hB⟩ := happrox F (δ / 2) (by positivity)
  have hCB : C.toFinset ⊆ B := fun j hj ↦ hFB (by simp [F, hj])
  have hGsmall : ∀ j ∈ B \ C.toFinset, ‖x j‖ ≤ δ := fun j hj ↦ by
    by_contra hge
    exact (Finset.mem_sdiff.1 hj).2 (List.mem_toFinset.2 (hlarge j (not_le.1 hge).le))
  obtain ⟨l, hnd, hlG, hl⟩ := exists_list_finset_of_norm_le _ x hδ.le hGsmall
  have hmem := mem_append_iff_of_toFinset_eq_sdiff hCB hlG
  have hSG := norm_sum_sdiff_toFinset_le (x := x) hC hCB z
  refine ⟨l, nodup_append_of_toFinset_eq_sdiff hC hnd hlG, ?_,
    fun j hj ↦ (hmem j).2 (hFB (by simp [F, hj])), (hmem n).2 (hFB (by simp [F])),
    fun k hk ↦ (norm_sum_append_take_sub_le hCz.le hnd hlG hk (hl k hk)).trans ?_⟩
  · rwa [sum_map_append_of_toFinset_eq_sdiff x hC hnd hCB hlG]
  · linarith

/-- Iterating a list-extending step that keeps an invariant. -/
def iter (P : ℕ → List ℕ → Prop) (C₀ : List ℕ) (h₀ : P 0 C₀)
    (L : (n : ℕ) → (C : List ℕ) → P n C → List ℕ) (hL : ∀ n C h, P (n + 1) (C ++ L n C h)) :
    (n : ℕ) → {C : List ℕ // P n C}
  | 0 => ⟨C₀, h₀⟩
  | n + 1 => ⟨(iter P C₀ h₀ L hL n).1 ++ L n _ (iter P C₀ h₀ L hL n).2, hL _ _ _⟩

lemma iter_prefix (P : ℕ → List ℕ → Prop) (C₀ : List ℕ) (h₀ : P 0 C₀)
    (L : (n : ℕ) → (C : List ℕ) → P n C → List ℕ) (hL : ∀ n C h, P (n + 1) (C ++ L n C h))
    {n m : ℕ} (hnm : n ≤ m) : (iter P C₀ h₀ L hL n).1 <+: (iter P C₀ h₀ L hL m).1 := by
  induction m with
  | zero =>
    rw [Nat.le_zero.1 hnm]
  | succ m ih =>
    rcases Nat.lt_or_ge n (m + 1) with h | h
    · exact (ih (Nat.lt_succ_iff.1 h)).trans (List.prefix_append _ _)
    · rw [le_antisymm hnm h]

/-- A monotone unbounded sequence of naturals: every `N ≥ f n₀` lies in `[f n, f (n + 1))` for
some `n ≥ n₀`. -/
lemma exists_le_lt_succ {f : ℕ → ℕ} (hf : Monotone f) (hunb : ∀ N, ∃ n, N < f n) {n₀ N : ℕ}
    (hN : f n₀ ≤ N) : ∃ n, n₀ ≤ n ∧ f n ≤ N ∧ N < f (n + 1) := by
  classical
  have hex : ∃ n, N < f (n + 1) := let ⟨n, hn⟩ := hunb N; ⟨n, hn.trans_le (hf n.le_succ)⟩
  refine ⟨Nat.find hex, ?_, ?_, Nat.find_spec hex⟩
  · by_contra h
    have := hf (show Nat.find hex + 1 ≤ n₀ by omega)
    have := Nat.find_spec hex
    omega
  · rcases Nat.eq_zero_or_pos (Nat.find hex) with h0 | hpos
    · rw [h0]; exact (hf (Nat.zero_le n₀)).trans hN
    · obtain ⟨n', hn'⟩ : ∃ n', Nat.find hex = n' + 1 := ⟨Nat.find hex - 1, by omega⟩
      rw [hn']
      exact not_lt.1 (Nat.find_min hex (show n' < Nat.find hex by omega))

omit [NormedSpace ℝ E] in
/-- **Convergence along a chain of lists.** Let `π` be the permutation listing a chain of lists
`s n` with unbounded lengths. If the partial sums of `s (n + 1)` beyond `s n` stay within `e n` of
`z` and `e n → 0`, the series rearranged by `π` sums to `z`. -/
lemma tendsto_of_prefix_chain {x : ℕ → E} {z : E} {s : ℕ → List ℕ} {π : Equiv.Perm ℕ}
    (hπ : ∀ n j (hj : j < (s n).length), π j = (s n)[j])
    (hmono : Monotone fun n ↦ (s n).length) (hunb : ∀ N, ∃ n, N < (s n).length)
    {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hs : ∀ n N, (s n).length ≤ N → N ≤ (s (n + 1)).length →
      ‖(((s (n + 1)).take N).map x).sum - z‖ ≤ e n) :
    Tendsto (fun N ↦ ∑ i ∈ range N, x (π i)) atTop (𝓝 z) := by
  refine Metric.tendsto_atTop.2 fun ε hε ↦ ?_
  obtain ⟨n₀, hn₀⟩ := eventually_atTop.1 (he.eventually (gt_mem_nhds hε))
  refine ⟨(s n₀).length, fun N hN ↦ ?_⟩
  obtain ⟨n, hn, h1, h2⟩ := exists_le_lt_succ hmono hunb hN
  rw [dist_eq_norm, Equiv.Perm.sum_range_of_prefix_chain hπ x (n + 1) h2.le]
  exact (hs n N h1 h2.le).trans_lt (hn₀ n hn)

omit [NormedSpace ℝ E] in
/-- The start of the construction: a nodup list whose sum is within `δ` of `z` and which contains
every index of a term of norm `≥ δ`. -/
lemma exists_list_start {x : ℕ → E} {z : E} (hx : Tendsto x atTop (𝓝 0))
    (happrox : ∀ F : Finset ℕ, ∀ ε > 0, ∃ B : Finset ℕ, F ⊆ B ∧ ‖∑ j ∈ B, x j - z‖ < ε)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : List ℕ, C.Nodup ∧ ‖(C.map x).sum - z‖ < δ ∧ ∀ j, δ ≤ ‖x j‖ → j ∈ C := by
  obtain ⟨B, hFB, hB⟩ := happrox (finite_large hx hδ).toFinset δ hδ
  refine ⟨B.toList, B.nodup_toList, ?_, fun j hj ↦ ?_⟩
  · rwa [← List.sum_toFinset _ B.nodup_toList, Finset.toList_toFinset]
  · rw [Finset.mem_toList]
    exact hFB (by simpa using hj)

/-- **One step at scale `1 / 2 ^ n`.** The step `exists_step` with `δ = 1 / 2 ^ n`, which also
keeps every index `< n + 1` in the list once every index `< n` is in it. -/
lemma exists_step_one_div_two_pow [FiniteDimensional ℝ E] {x : ℕ → E} {z : E}
    (hx : Tendsto x atTop (𝓝 0))
    (happrox : ∀ F : Finset ℕ, ∀ ε > 0, ∃ B : Finset ℕ, F ⊆ B ∧ ‖∑ j ∈ B, x j - z‖ < ε)
    {n : ℕ} {C : List ℕ} (hC : C.Nodup) (hCz : ‖(C.map x).sum - z‖ < 1 / 2 ^ n)
    (hlarge : ∀ j, 1 / 2 ^ n ≤ ‖x j‖ → j ∈ C) (hlt : ∀ k < n, k ∈ C) :
    ∃ L : List ℕ, ((C ++ L).Nodup ∧ ‖((C ++ L).map x).sum - z‖ < 1 / 2 ^ (n + 1) ∧
      (∀ j, 1 / 2 ^ (n + 1) ≤ ‖x j‖ → j ∈ C ++ L) ∧ ∀ k < n + 1, k ∈ C ++ L) ∧
      ∀ k ≤ L.length, ‖((C ++ L.take k).map x).sum - z‖ ≤
        (2 * finrank ℝ E + 3) * (1 / 2 ^ n) := by
  obtain ⟨L, h1, h2, h3, h4, h5⟩ := exists_step hx happrox C hC
    (by positivity : (0 : ℝ) < 1 / 2 ^ n) hCz hlarge n
  have hhalf : (1 : ℝ) / 2 ^ n / 2 = 1 / 2 ^ (n + 1) := by rw [pow_succ]; field_simp
  refine ⟨L, ⟨h1, hhalf ▸ h2, fun j hj ↦ h3 j (hhalf ▸ hj), fun k hk ↦ ?_⟩, h5⟩
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with hk' | rfl
  · exact List.mem_append_left _ (hlt k hk')
  · exact h4

omit [NormedSpace ℝ E] in
/-- **Rearrangement from a chain of extensions.** Let `P n` be an invariant of lists implying
`Nodup` and membership of every index `< n`. If some list satisfies `P 0` and every list `C`
satisfying `P n` extends to `C ++ L` satisfying `P (n + 1)` with all intermediate partial sums
within `e n` of `z`, where `e n → 0`, then some rearrangement of the series sums to `z`. -/
lemma exists_perm_of_chain {x : ℕ → E} {z : E} (P : ℕ → List ℕ → Prop)
    (hnd : ∀ n C, P n C → C.Nodup) (hcov : ∀ n C, P n C → ∀ k < n, k ∈ C) {C₀ : List ℕ}
    (h₀ : P 0 C₀) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hstep : ∀ n C, P n C → ∃ L : List ℕ, P (n + 1) (C ++ L) ∧
      ∀ k ≤ L.length, ‖((C ++ L.take k).map x).sum - z‖ ≤ e n) :
    ∃ π : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ i ∈ range N, x (π i)) atTop (𝓝 z) := by
  choose L hL using hstep
  set s := iter P C₀ h₀ L (fun n C h ↦ (hL n C h).1)
  have hlen : ∀ n, n ≤ (s n).1.length :=
    Equiv.Perm.le_length_of_prefix_chain (fun n ↦ hnd n _ (s n).2) (fun n ↦ hcov n _ (s n).2)
  obtain ⟨π, hπ⟩ := Equiv.Perm.exists_of_prefix_chain (fun n ↦ (s n).1)
    (fun n ↦ hnd n _ (s n).2) (fun n ↦ iter_prefix _ _ _ _ _ (Nat.le_succ n))
    (fun n ↦ hcov n _ (s n).2)
  refine ⟨π, tendsto_of_prefix_chain hπ (fun n m h ↦ (iter_prefix _ _ _ _ _ h).length_le)
    (fun N ↦ ⟨N + 1, Nat.lt_of_lt_of_le (Nat.lt_succ_self N) (hlen _)⟩) he
    fun n N h1 h2 ↦ ?_⟩
  have hsplit : (s (n + 1)).1 = (s n).1 ++ L n (s n).1 (s n).2 := rfl
  obtain ⟨k, rfl⟩ : ∃ k, N = (s n).1.length + k := ⟨N - (s n).1.length, by omega⟩
  have hk : k ≤ (L n (s n).1 (s n).2).length := by
    rw [hsplit, List.length_append] at h2
    omega
  rw [hsplit, List.take_length_add_append]
  exact (hL n (s n).1 (s n).2).2 k hk

/-- **Assembly (S2e).** If every finite set of indices extends to a finite set whose sum is
arbitrarily close to `z`, and the terms tend to zero, some rearrangement sums to `z`. -/
theorem exists_perm_of_approx [FiniteDimensional ℝ E] {x : ℕ → E} {z : E}
    (hx : Tendsto x atTop (𝓝 0))
    (happrox : ∀ F : Finset ℕ, ∀ ε > 0, ∃ B : Finset ℕ, F ⊆ B ∧ ‖∑ j ∈ B, x j - z‖ < ε) :
    ∃ π : Equiv.Perm ℕ, Tendsto (fun N ↦ ∑ i ∈ range N, x (π i)) atTop (𝓝 z) := by
  set K : ℝ := 2 * (finrank ℝ E : ℝ) + 3
  let Good : ℕ → List ℕ → Prop := fun n C ↦ C.Nodup ∧ ‖(C.map x).sum - z‖ < 1 / 2 ^ n ∧
    (∀ j, 1 / 2 ^ n ≤ ‖x j‖ → j ∈ C) ∧ ∀ k < n, k ∈ C
  obtain ⟨C₀, h1, h2, h3⟩ := exists_list_start hx happrox one_pos
  have he : Tendsto (fun n : ℕ ↦ K * (1 / 2 ^ n)) atTop (𝓝 0) := by
    rw [← mul_zero K]
    refine Tendsto.const_mul K ?_
    simp_rw [← one_div_pow]
    exact tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)
  exact exists_perm_of_chain Good (fun _ _ h ↦ h.1) (fun _ _ h ↦ h.2.2.2) (C₀ := C₀)
    ⟨h1, by simpa using h2, by simpa using h3, by simp⟩ he
    fun n C h ↦ exists_step_one_div_two_pow hx happrox h.1 h.2.1 h.2.2.1 h.2.2.2

end LevySteinitz
