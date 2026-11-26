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
import Funktor.ScottishBook146Density

/-!
# Scottish Book Problem 146: no rate in the density theorem

Proof of `ScottishBook146.scottish_book_146.variants.no_rate` (Mycielski, Mauldin 2015, p. 246).
The construction is our own.

Put `ρₖ = 1 − εₖ` (positive and non-decreasing) and `pₖ = 1 − ρₖ / ρₖ₊₁ ∈ [0, 1)`. The coordinates
of Cantor space are split into the blocks `Sₖ = {Nat.pair k i : i ∈ ℕ}`, and `Dₖ` is an event of
measure `pₖ` depending only on block `Sₖ` (the binary expansion of `pₖ` read in that block). The
set `A = ⋂ₖ Dₖᶜ` works: if `X` depends only on the first `k` coordinates, independence of the blocks
gives `μ(X ∩ ⋂_{k ≤ j < M} Dⱼᶜ) = μ(X) ρₖ / ρ_M`, hence `μ(A ∩ V(s)) ≤ 2 ^ (-n) ρₙ` for every word
`s` of length `n`, and `μ(A) = ρ₀ = 1 − ε₀`.
-/

open MeasureTheory ProbabilityTheory Filter Topology Set ScottishBook146 CantorSpace
open scoped ENNReal

namespace Funktor.ScottishBook146

/- ### Events of prescribed measure -/

/-- The `i`-th binary digit of `p` as a boolean. -/
noncomputable def bit (p : ℝ) (i : ℕ) : Bool := decide ((Real.digits p 2 i : ℕ) = 1)

/-- The word `c₀ ⋯ c_{i-1} 0` of length `i + 1`, where `cⱼ` are the binary digits of `p`. -/
noncomputable def digitWord (p : ℝ) (i : ℕ) : Fin (i + 1) → Bool :=
  fun j ↦ if (j : ℕ) < i then bit p j else false

/-- The `i`-th piece of `below p`. -/
noncomputable def piece (p : ℝ) (i : ℕ) : Set (ℕ → Bool) :=
  if bit p i then dyadicCylinder (digitWord p i) else ∅

/-- The points whose digit sequence is lexicographically smaller than the binary digits of `p`
(`Real.digits`), as a union of cylinders; up to a null set, the points with `0.y₀y₁⋯ < p`. -/
noncomputable def below (p : ℝ) : Set (ℕ → Bool) := ⋃ i, piece p i

theorem measurableSet_piece (p : ℝ) (i : ℕ) : MeasurableSet (piece p i) := by
  unfold piece
  split_ifs
  · exact measurableSet_dyadicCylinder _
  · exact MeasurableSet.empty

theorem measurableSet_below (p : ℝ) : MeasurableSet (below p) :=
  MeasurableSet.iUnion (measurableSet_piece p)

theorem mem_cyl_digitWord {p : ℝ} {i : ℕ} {y : ℕ → Bool}
    (h : y ∈ dyadicCylinder (digitWord p i)) : y i = false ∧ ∀ j < i, y j = bit p j := by
  refine ⟨by simpa [digitWord] using h ⟨i, Nat.lt_succ_self i⟩, fun j hj ↦ ?_⟩
  simpa [digitWord, hj] using h ⟨j, by omega⟩

theorem pairwise_disjoint_piece (p : ℝ) : Pairwise (Function.onFun Disjoint (piece p)) := by
  intro i i' hii'
  wlog h : i < i' generalizing i i'
  · exact (this hii'.symm (lt_of_le_of_ne (not_lt.1 h) hii'.symm)).symm
  simp only [Function.onFun, piece]
  by_cases hi : bit p i
  · by_cases hi' : bit p i'
    · simp only [hi, hi', if_true]
      refine Set.disjoint_left.2 fun y hy hy' ↦ ?_
      have h1 := (mem_cyl_digitWord hy).1
      have h2 := (mem_cyl_digitWord hy').2 i h
      rw [h1, hi] at h2
      exact Bool.false_ne_true h2
    · simp [hi']
  · simp [hi]

theorem measure_piece (p : ℝ) (i : ℕ) :
    cantorMeasure (piece p i) = ENNReal.ofReal (Real.ofDigitsTerm (Real.digits p 2) i) := by
  have hlt := (Real.digits p 2 i).isLt
  simp only [piece, bit, Real.ofDigitsTerm]
  by_cases hd : (Real.digits p 2 i : ℕ) = 1
  · simp only [hd, decide_true, if_true, measure_dyadicCylinder]
    rw [Nat.cast_one, Nat.cast_ofNat, one_mul, ENNReal.ofReal_inv_of_pos (by positivity),
      ENNReal.ofReal_pow (by norm_num), ENNReal.inv_pow]
    simp
  · have h0 : (Real.digits p 2 i : ℕ) = 0 := by omega
    simp [h0]

theorem measure_below {p : ℝ} (hp : p ∈ Ico (0 : ℝ) 1) :
    cantorMeasure (below p) = ENNReal.ofReal p := by
  have hs := Real.hasSum_ofDigitsTerm_digits p (b := 2) (by norm_num) hp
  rw [below, measure_iUnion (pairwise_disjoint_piece p) (measurableSet_piece p),
    tsum_congr (measure_piece p),
    ← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ Real.ofDigitsTerm_nonneg) hs.summable, hs.tsum_eq]

/- ### The construction -/

section Construction

variable (ε : ℕ → ℝ)

/-- `ρₖ = 1 − εₖ`. -/
noncomputable def ρ (k : ℕ) : ℝ := 1 - ε k

/-- `pₖ = 1 − ρₖ / ρₖ₊₁`, the measure of `Dₖ`. -/
noncomputable def prob (k : ℕ) : ℝ := 1 - ρ ε k / ρ ε (k + 1)

/-- The event `Dₖ` of measure `pₖ`, depending only on the coordinates of block `k`. -/
noncomputable def D (k : ℕ) : Set (ℕ → Bool) := block k ⁻¹' below (prob ε k)

/-- `X ∩ ⋂_{k ≤ j < M} Dⱼᶜ`. -/
noncomputable def Y (X : Set (ℕ → Bool)) (k M : ℕ) : Set (ℕ → Bool) :=
  X ∩ ⋂ j ∈ Finset.Ico k M, (D ε j)ᶜ

/-- The coordinates below `k` together with the blocks `k, …, M − 1`. -/
def T (k M : ℕ) : Set ℕ := {i | i < k ∨ (k ≤ (Nat.unpair i).1 ∧ (Nat.unpair i).1 < M)}

theorem measurableSet_D (k : ℕ) : MeasurableSet (D ε k) :=
  measurable_block k (measurableSet_below _)

theorem measurableSet_D_coordsσ (k : ℕ) :
    MeasurableSet[coordsσ (range (Nat.pair k))] (D ε k) :=
  measurable_block_coordsσ k (measurableSet_below _)

theorem range_pair_subset_T {k M j : ℕ} (hk : k ≤ j) (hM : j < M) :
    range (Nat.pair j) ⊆ T k M := by
  rintro _ ⟨i, rfl⟩
  right
  simp [hk, hM]

theorem Iio_subset_T (k M : ℕ) : Iio k ⊆ T k M := fun _ hi ↦ Or.inl hi

theorem T_mono (k M : ℕ) : T k M ⊆ T k (M + 1) := by
  rintro i (hi | ⟨h1, h2⟩)
  · exact Or.inl hi
  · exact Or.inr ⟨h1, by omega⟩

theorem disjoint_T {k M : ℕ} (h : k ≤ M) : Disjoint (T k M) (range (Nat.pair M)) := by
  refine Set.disjoint_left.2 ?_
  rintro _ (hi | ⟨-, h2⟩) ⟨t, rfl⟩
  · exact absurd (h.trans (Nat.left_le_pair M t)) (not_le.2 hi)
  · simp at h2

variable {ε}

theorem ρ_pos (hlt : ∀ k, ε k < 1) (k : ℕ) : 0 < ρ ε k := by
  have := hlt k
  simp only [ρ]
  linarith

theorem ρ_le_succ (hmono : Antitone ε) (k : ℕ) : ρ ε k ≤ ρ ε (k + 1) := by
  have := hmono (Nat.le_succ k)
  simp only [ρ]
  linarith

theorem prob_mem (hlt : ∀ k, ε k < 1) (hmono : Antitone ε) (k : ℕ) :
    prob ε k ∈ Ico (0 : ℝ) 1 := by
  have h1 := ρ_pos hlt k
  have h2 := ρ_pos hlt (k + 1)
  have h3 : ρ ε k / ρ ε (k + 1) ≤ 1 := (div_le_one h2).2 (ρ_le_succ hmono k)
  have h4 : 0 < ρ ε k / ρ ε (k + 1) := div_pos h1 h2
  simp only [prob, Set.mem_Ico]
  constructor <;> linarith

theorem measure_compl_D (hlt : ∀ k, ε k < 1) (hmono : Antitone ε) (k : ℕ) :
    cantorMeasure (D ε k)ᶜ = ENNReal.ofReal (ρ ε k / ρ ε (k + 1)) := by
  rw [prob_compl_eq_one_sub (measurableSet_D ε k), D,
    ← Measure.map_apply (measurable_block k) (measurableSet_below _),
    show cantorMeasure.map (block k) = cantorMeasure from map_block k,
    measure_below (prob_mem hlt hmono k), prob, ENNReal.ofReal_sub _ (div_nonneg
      (ρ_pos hlt k).le (ρ_pos hlt (k + 1)).le), ENNReal.ofReal_one]
  have hle : ENNReal.ofReal (ρ ε k / ρ ε (k + 1)) ≤ 1 :=
    ENNReal.ofReal_le_one.2 ((div_le_one (ρ_pos hlt _)).2 (ρ_le_succ hmono k))
  rw [ENNReal.sub_sub_cancel ENNReal.one_ne_top hle]

/-- Independence of the blocks: `μ(X ∩ ⋂_{k ≤ j < M} Dⱼᶜ) = μ(X) ρₖ / ρ_M` when `X` depends only
on the first `k` coordinates. -/
theorem measure_Y (hlt : ∀ k, ε k < 1) (hmono : Antitone ε) {X : Set (ℕ → Bool)} {k : ℕ}
    (hX : MeasurableSet[coordsσ (Iio k)] X) (M : ℕ) (hM : k ≤ M) :
    MeasurableSet[coordsσ (T k M)] (Y ε X k M) ∧
      cantorMeasure (Y ε X k M) = cantorMeasure X * ENNReal.ofReal (ρ ε k / ρ ε M) := by
  induction M, hM using Nat.le_induction with
  | base =>
    have hY : Y ε X k k = X := by simp [Y]
    rw [hY, div_self (ρ_pos hlt k).ne', ENNReal.ofReal_one, mul_one]
    exact ⟨coordsσ_mono (Iio_subset_T k k) _ hX, rfl⟩
  | succ M hkM ih =>
    have hY : Y ε X k (M + 1) = Y ε X k M ∩ (D ε M)ᶜ := by
      ext x
      simp only [Y, Nat.Ico_succ_right_eq_insert_Ico hkM, Finset.mem_insert, Set.mem_inter_iff,
        Set.mem_iInter]
      constructor
      · rintro ⟨hx, h⟩
        exact ⟨⟨hx, fun j hj ↦ h j (Or.inr hj)⟩, h M (Or.inl rfl)⟩
      · rintro ⟨⟨hx, h⟩, hM⟩
        exact ⟨hx, fun j hj ↦ hj.elim (fun e ↦ e ▸ hM) (h j)⟩
    have hD : MeasurableSet[coordsσ (range (Nat.pair M))] (D ε M)ᶜ :=
      (measurableSet_D_coordsσ ε M).compl
    refine ⟨?_, ?_⟩
    · rw [hY]
      exact (coordsσ_mono (T_mono k M) _ ih.1).inter
        (coordsσ_mono (range_pair_subset_T hkM (Nat.lt_succ_self M)) _ hD)
    · rw [hY, (Indep_iff _ _ cantorMeasure).1 (indep_coordsσ (disjoint_T hkM)) _ _ ih.1 hD, ih.2,
        measure_compl_D hlt hmono M, mul_assoc, ← ENNReal.ofReal_mul (div_nonneg
          (ρ_pos hlt k).le (ρ_pos hlt M).le)]
      congr 2
      field_simp [(ρ_pos hlt M).ne']

end Construction

/- ### The set `A` -/

theorem no_rate (ε : ℕ → ℝ) (h₀ : ε 0 < 1) (hmono : Antitone ε)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    ∃ A : Set (ℕ → Bool), MeasurableSet A ∧ cantorMeasure A = ENNReal.ofReal (1 - ε 0) ∧
      ∀ n, goodWords n (ε n) A = ∅ := by
  have hlt : ∀ k, ε k < 1 := fun k ↦ (hmono (Nat.zero_le k)).trans_lt h₀
  have hρ : Tendsto (ρ ε) atTop (𝓝 1) := by
    have e : ρ ε = fun k ↦ 1 - ε k := rfl
    rw [e]
    simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub hlim
  /- `μ(X) ρₖ / ρ_M → μ(X) ρₖ`. -/
  have hconv : ∀ (c : ℝ≥0∞) (k : ℕ), c ≠ ⊤ → Tendsto (fun M ↦ c * ENNReal.ofReal (ρ ε k / ρ ε M))
      atTop (𝓝 (c * ENNReal.ofReal (ρ ε k))) := by
    intro c k hc
    have h := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := ρ ε k)).div hρ one_ne_zero)
    rw [div_one] at h
    exact ENNReal.Tendsto.const_mul h (Or.inr hc)
  refine ⟨⋂ j, (D ε j)ᶜ, MeasurableSet.iInter fun j ↦ (measurableSet_D ε j).compl, ?_, ?_⟩
  · have hmeas : ∀ M, MeasurableSet (Y ε univ 0 M) := fun M ↦
      MeasurableSet.univ.inter (Finset.measurableSet_biInter _ fun j _ ↦
        (measurableSet_D ε j).compl)
    have hanti : Antitone (Y ε univ 0) := by
      intro M M' h x hx
      simp only [Y, Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
      exact ⟨hx.1, fun j hj ↦ hx.2 j (Finset.Ico_subset_Ico le_rfl h hj)⟩
    have h1 := tendsto_measure_iInter_atTop (μ := cantorMeasure)
      (fun M ↦ (hmeas M).nullMeasurableSet) hanti ⟨0, measure_ne_top _ _⟩
    have h2 : Tendsto (fun M ↦ cantorMeasure (Y ε univ 0 M)) atTop
        (𝓝 (ENNReal.ofReal (ρ ε 0))) := by
      have h := hconv 1 0 ENNReal.one_ne_top
      rw [one_mul] at h
      refine h.congr fun M ↦ ?_
      rw [(measure_Y hlt hmono (k := 0) MeasurableSet.univ M (Nat.zero_le M)).2, measure_univ]
    have hI : ⋂ M, Y ε univ 0 M = ⋂ j, (D ε j)ᶜ := by
      ext x
      simp only [Y, Set.mem_iInter, Set.mem_inter_iff, Set.mem_univ, true_and, Finset.mem_Ico]
      exact ⟨fun h j ↦ h (j + 1) j ⟨Nat.zero_le j, Nat.lt_succ_self j⟩, fun h _ j _ ↦ h j⟩
    rw [← hI, tendsto_nhds_unique h1 h2]
    rfl
  · intro n
    ext s
    simp only [goodWords, Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty,
      iff_false, not_lt]
    have hV : MeasurableSet[coordsσ (Iio n)] (dyadicCylinder s) := by
      refine measurableSet_coordsσ_of_prefixFiltration (n := n) ?_
      rw [dyadicCylinder_eq]
      exact ⟨{s}, measurableSet_singleton s, rfl⟩
    have hle : cantorMeasure ((⋂ j, (D ε j)ᶜ) ∩ dyadicCylinder s) ≤
        2⁻¹ ^ n * ENNReal.ofReal (ρ ε n) := by
      have h := hconv (cantorMeasure (dyadicCylinder s)) n (measure_ne_top _ _)
      rw [measure_dyadicCylinder] at h
      refine ge_of_tendsto h (eventually_atTop.2 ⟨n, fun M hM ↦ ?_⟩)
      rw [← measure_dyadicCylinder s, ← (measure_Y hlt hmono hV M hM).2]
      refine measure_mono fun x hx ↦ ?_
      simp only [Y, Set.mem_inter_iff, Set.mem_iInter] at hx ⊢
      exact ⟨hx.2, fun j _ ↦ hx.1 j⟩
    have hr := ENNReal.toReal_mono (by finiteness) hle
    rw [ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_inv, ENNReal.toReal_ofNat,
      ENNReal.toReal_ofReal (ρ_pos hlt n).le] at hr
    calc (2 : ℝ) ^ n * (cantorMeasure ((⋂ j, (D ε j)ᶜ) ∩ dyadicCylinder s)).toReal
        ≤ 2 ^ n * (2⁻¹ ^ n * ρ ε n) := by gcongr
      _ = 1 - ε n := by rw [← mul_assoc, ← mul_pow]; norm_num [ρ]

end Funktor.ScottishBook146

/-- **Scottish Book 146, variant `no_rate`.** -/
theorem Funktor.scottish_book_146_no_rate (ε : ℕ → ℝ) (h₀ : ε 0 < 1) (hmono : Antitone ε)
    (hlim : Tendsto ε atTop (𝓝 0)) :
    type_of% (ScottishBook146.scottish_book_146.variants.no_rate ε h₀ hmono hlim) :=
  Funktor.ScottishBook146.no_rate ε h₀ hmono hlim
