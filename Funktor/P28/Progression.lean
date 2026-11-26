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
import Funktor.P28.Sparse

/-!
# Every arithmetic progression is a rearrangement set

Fact (1) stated in Scottish Book Problem 28: for all `α d : ℝ` some series has
`R = {α x + d : x ∈ ℤ}`. Our example (constructed for this formalization; we have not compared it
with Mazur's 1929 note or with [BE54]) is built on the lemmas of the proof of the theorem of
Bagemihl and Erdős: the terms of `progSeries α` come in blocks of eight,
`α (P + 1), -α P, -α (P + 1), α P, 0, 0, 0, 0` with `P = 2 ^ (8k + 3) ^ 2` in block `k`.
* Every block sums to `0`, and the first two terms of a block sum to `α`, so `0` and `α` are
  initially accessible, hence so is every integer multiple of `α` (they form a group,
  `accessibleSubgroup`); the series has infinitely many zero terms, so each of them is a `C₁`-sum
  of a rearrangement (Lemma 3 of Bagemihl–Erdős, `mem_rearrSums_of_initAcc`).
* Conversely, in a `C₁`-convergent rearrangement the term at place `n` is at most `n` in absolute
  value for large `n`, while the nonzero term with index `i` is at least `|α| 2 ^ i ^ 2`. So (for
  `α ≠ 0`; for `α = 0` all terms vanish) only `O(√J)` nonzero terms stand before place `2 ^ J`, and
  by pigeonhole some dyadic window `(2 ^ j, 2 ^ (j + 1))` far out contains only zeros: the
  rearrangement has long gaps of zeros (with `η = 1`), its `C₁`-sum is
  initially accessible (`initAcc_of_hasGaps`), and every finite subsum is an integer multiple
  of `α`.
Adding the term `d` at index `0` (an absolutely convergent series) translates `R` by `d`.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- The integer pattern of the example: in block `k` (indices `8 k, …, 8 k + 7`) the terms
`P + 1, -P, -(P + 1), P, 0, 0, 0, 0` with `P = 2 ^ (8 k + 3) ^ 2`. -/
def progPat (i : ℕ) : ℤ :=
  if i % 8 = 0 then 2 ^ ((8 * (i / 8) + 3) ^ 2) + 1
  else if i % 8 = 1 then -2 ^ ((8 * (i / 8) + 3) ^ 2)
  else if i % 8 = 2 then -(2 ^ ((8 * (i / 8) + 3) ^ 2) + 1)
  else if i % 8 = 3 then 2 ^ ((8 * (i / 8) + 3) ^ 2)
  else 0

/-- The series whose rearrangement set is `{α x : x ∈ ℤ}`. -/
noncomputable def progSeries (α : ℝ) (i : ℕ) : ℝ := α * progPat i

lemma progPat_block (k r : ℕ) (hr : r < 8) :
    progPat (8 * k + r) =
      if r = 0 then 2 ^ ((8 * k + 3) ^ 2) + 1
      else if r = 1 then -2 ^ ((8 * k + 3) ^ 2)
      else if r = 2 then -(2 ^ ((8 * k + 3) ^ 2) + 1)
      else if r = 3 then 2 ^ ((8 * k + 3) ^ 2)
      else 0 := by
  have h1 : (8 * k + r) / 8 = k := by omega
  have h2 : (8 * k + r) % 8 = r := by omega
  simp only [progPat, h1, h2]

lemma sum_progPat_block (k : ℕ) : ∑ r ∈ range 8, progPat (8 * k + r) = 0 := by
  simp only [sum_range_succ, sum_range_zero]
  rw [progPat_block k 0 (by norm_num), progPat_block k 1 (by norm_num),
    progPat_block k 2 (by norm_num), progPat_block k 3 (by norm_num),
    progPat_block k 4 (by norm_num), progPat_block k 5 (by norm_num),
    progPat_block k 6 (by norm_num), progPat_block k 7 (by norm_num)]
  norm_num

lemma sum_range_progPat (n : ℕ) : ∑ i ∈ range (8 * n), progPat i = 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [show 8 * (n + 1) = 8 * n + 8 by ring, sum_range_add, ih, sum_progPat_block, add_zero]

lemma sum_range_progPat_add_two (n : ℕ) : ∑ i ∈ range (8 * n + 2), progPat i = 1 := by
  have e0 : progPat (8 * n) = 2 ^ ((8 * n + 3) ^ 2) + 1 := by
    simpa using progPat_block n 0 (by norm_num)
  rw [sum_range_succ, sum_range_succ, sum_range_progPat, e0, progPat_block n 1 (by norm_num)]
  norm_num

/-- A nonzero term of the pattern with index `i` is at least `2 ^ i ^ 2` in absolute value. -/
lemma two_pow_le_abs_progPat {i : ℕ} (h : progPat i ≠ 0) : (2 : ℤ) ^ (i ^ 2) ≤ |progPat i| := by
  obtain ⟨k, r, hr, rfl⟩ : ∃ k r, r < 8 ∧ i = 8 * k + r :=
    ⟨i / 8, i % 8, Nat.mod_lt _ (by norm_num), (Nat.div_add_mod i 8).symm⟩
  rw [progPat_block k r hr] at h ⊢
  have hP : (2 : ℤ) ^ ((8 * k + r) ^ 2) ≤ 2 ^ ((8 * k + 3) ^ 2) → (0 : ℤ) < 2 ^ ((8 * k + 3) ^ 2) →
      (2 : ℤ) ^ ((8 * k + r) ^ 2) ≤ |(if r = 0 then 2 ^ ((8 * k + 3) ^ 2) + 1
      else if r = 1 then -2 ^ ((8 * k + 3) ^ 2)
      else if r = 2 then -(2 ^ ((8 * k + 3) ^ 2) + 1)
      else if r = 3 then 2 ^ ((8 * k + 3) ^ 2)
      else 0 : ℤ)| := by
    intro hle hpos
    split_ifs at h ⊢ with h0 h1 h2 h3
    · rw [abs_of_pos (by linarith)]; linarith
    · rw [abs_neg, abs_of_pos hpos]; exact hle
    · rw [abs_neg, abs_of_pos (by linarith)]; linarith
    · rw [abs_of_pos hpos]; exact hle
    · exact absurd rfl h
  refine hP (pow_le_pow_right₀ (by norm_num) ?_) (by positivity)
  have hr3 : r ≤ 3 := by
    by_contra hr3
    simp only [show r ≠ 0 by omega, show r ≠ 1 by omega, show r ≠ 2 by omega,
      show r ≠ 3 by omega, if_false] at h
    exact h rfl
  exact Nat.pow_le_pow_left (by omega) 2

lemma abs_progSeries_ge (α : ℝ) {i : ℕ} (h : progSeries α i ≠ 0) :
    |α| * 2 ^ (i ^ 2) ≤ |progSeries α i| := by
  have hp : progPat i ≠ 0 := fun hp ↦ h (by simp [progSeries, hp])
  have h2 : ((2 : ℤ) ^ (i ^ 2) : ℝ) ≤ ((|progPat i| : ℤ) : ℝ) := by
    exact_mod_cast two_pow_le_abs_progPat hp
  push_cast at h2
  rw [progSeries, abs_mul]
  exact mul_le_mul_of_nonneg_left h2 (abs_nonneg α)

lemma sum_progSeries (α : ℝ) (F : Finset ℕ) :
    ∑ i ∈ F, progSeries α i = α * ((∑ i ∈ F, progPat i : ℤ) : ℝ) := by
  simp [progSeries, mul_sum]

lemma infinite_zero_progSeries (α : ℝ) : {i | progSeries α i = 0}.Infinite := by
  refine Set.infinite_of_injective_forall_mem (f := fun k : ℕ ↦ 8 * k + 4)
    (fun a b h ↦ by simpa using h) fun k ↦ ?_
  simp [progSeries, progPat_block k 4 (by norm_num)]

/-- In a `C₁`-convergent series the term at place `n` is at most `n` in absolute value for
large `n`. -/
lemma exists_abs_le_of_tendsto_cesaroMean {x : ℕ → ℝ} {σ : ℝ}
    (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) : ∃ n₀, ∀ n ≥ n₀, |x n| ≤ n := by
  have h1 := tendsto_partialSum_div h
  have h2 : ∀ᶠ N : ℕ in atTop, |(∑ n ∈ range (N + 1), x n) / N| < 1 / 2 := by
    have := h1.eventually (Metric.ball_mem_nhds 0 (by norm_num : (0 : ℝ) < 1 / 2))
    filter_upwards [this] with N hN
    rwa [Real.dist_eq, sub_zero] at hN
  obtain ⟨n₁, hn₁⟩ := eventually_atTop.1 (h2.and (eventually_ge_atTop 1))
  refine ⟨n₁ + 1, fun n hn ↦ ?_⟩
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  obtain ⟨ha, ha1⟩ := hn₁ m (by omega)
  obtain ⟨hb, -⟩ := hn₁ (m + 1) (by omega)
  have hm0 : (0 : ℝ) < m := by exact_mod_cast ha1
  rw [abs_div, Nat.abs_cast, div_lt_iff₀ hm0] at ha
  rw [abs_div, Nat.abs_cast, div_lt_iff₀ (by positivity)] at hb
  have e : x (m + 1) = (∑ n ∈ range (m + 1 + 1), x n) - ∑ n ∈ range (m + 1), x n := by
    rw [sum_range_succ (n := m + 1)]; ring
  rw [e]
  have ha' := abs_lt.1 ha
  have hb' := abs_lt.1 hb
  push_cast at hb' ⊢
  rw [abs_le]
  constructor <;> linarith [ha'.1, ha'.2, hb'.1, hb'.2]

/-- Every `C₁`-convergent rearrangement of `progSeries α` has long gaps of zeros. -/
theorem hasGaps_progSeries (α : ℝ) {π : Equiv.Perm ℕ} {σ : ℝ}
    (h : Tendsto (cesaroMean (progSeries α ∘ π)) atTop (𝓝 σ)) : HasGaps (progSeries α ∘ π) := by
  refine ⟨1, one_pos, fun N₀ ↦ ?_⟩
  obtain ⟨n₀, hn₀⟩ := exists_abs_le_of_tendsto_cesaroMean h
  by_contra hcon
  push Not at hcon
  set j₀ := N₀ + n₀ with hj₀
  have hwin : ∀ j, j₀ ≤ j → ∃ k, 2 ^ j < k ∧ k < 2 ^ (j + 1) ∧ progSeries α (π k) ≠ 0 := by
    intro j hj
    have h1 : j₀ < 2 ^ j₀ := j₀.lt_two_pow_self
    have h2 : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj
    obtain ⟨k, hk1, hk2, hk3⟩ := hcon (2 ^ j) (by omega) (2 ^ (j + 1)) (by push_cast; ring_nf; rfl)
    exact ⟨k, hk1, hk2, hk3⟩
  have hα : α ≠ 0 := by
    rintro rfl
    obtain ⟨k, -, -, hk⟩ := hwin j₀ le_rfl
    exact hk (by simp [progSeries])
  obtain ⟨c, hc⟩ : ∃ c : ℕ, 1 / |α| < 2 ^ c := pow_unbounded_of_one_lt _ one_lt_two
  have hc' : 1 < |α| * 2 ^ c := by
    rwa [div_lt_iff₀ (abs_pos.2 hα), mul_comm] at hc
  choose! k hk using hwin
  set T := j₀ + c + 2 with hT
  have hmaps : ∀ j ∈ Ico j₀ (T ^ 2), π (k j) ∈ range (T + 1) := by
    intro j hj
    rw [mem_Ico] at hj
    obtain ⟨hk1, hk2, hk3⟩ := hk j hj.1
    have hn : n₀ ≤ k j := by
      have : j₀ < 2 ^ j₀ := j₀.lt_two_pow_self
      have : 2 ^ j₀ ≤ 2 ^ j := Nat.pow_le_pow_right (by norm_num) hj.1
      omega
    have hle := hn₀ (k j) hn
    have hge := abs_progSeries_ge α hk3
    simp only [Function.comp_apply] at hle
    have hlt : |α| * 2 ^ (π (k j) ^ 2) < 2 ^ (j + 1) := by
      have : ((k j : ℕ) : ℝ) < 2 ^ (j + 1) := by exact_mod_cast hk2
      linarith
    have hpow : (2 : ℝ) ^ (π (k j) ^ 2) < 2 ^ (j + 1 + c) := by
      have h3 : (2 : ℝ) ^ (π (k j) ^ 2) < |α| * 2 ^ c * 2 ^ (π (k j) ^ 2) := by
        have : (0 : ℝ) < 2 ^ (π (k j) ^ 2) := by positivity
        nlinarith
      calc (2 : ℝ) ^ (π (k j) ^ 2) < |α| * 2 ^ c * 2 ^ (π (k j) ^ 2) := h3
        _ = |α| * 2 ^ (π (k j) ^ 2) * 2 ^ c := by ring
        _ < 2 ^ (j + 1) * 2 ^ c := by
          exact mul_lt_mul_of_pos_right hlt (by positivity)
        _ = 2 ^ (j + 1 + c) := by rw [← pow_add]
    have hexp : π (k j) ^ 2 < j + 1 + c := (pow_lt_pow_iff_right₀ (by norm_num)).1 hpow
    rw [mem_range]
    by_contra hge'
    push Not at hge'
    have : (T + 1) ^ 2 ≤ π (k j) ^ 2 := Nat.pow_le_pow_left hge' 2
    nlinarith
  have hinj : Set.InjOn (fun j ↦ π (k j)) (Ico j₀ (T ^ 2) : Set ℕ) := by
    intro j₁ hj₁ j₂ hj₂ he
    simp only [coe_Ico, Set.mem_Ico] at hj₁ hj₂
    have he' : k j₁ = k j₂ := π.injective he
    obtain ⟨a1, a2, -⟩ := hk j₁ hj₁.1
    obtain ⟨b1, b2, -⟩ := hk j₂ hj₂.1
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
    · have : 2 ^ (j₁ + 1) ≤ 2 ^ j₂ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
    · have : 2 ^ (j₂ + 1) ≤ 2 ^ j₁ := Nat.pow_le_pow_right (by norm_num) hlt
      omega
  have hcard := card_le_card_of_injOn _ hmaps hinj
  rw [Nat.card_Ico, card_range] at hcard
  have hT2 : 2 ≤ T := by omega
  have : T * (j₀ + 2) ≤ T ^ 2 := by rw [sq]; exact Nat.mul_le_mul_left _ (by omega)
  have : j₀ + T + 2 ≤ T ^ 2 := by nlinarith
  omega

/-- An initially accessible number of `progSeries α` is an integer multiple of `α`. -/
theorem mem_range_of_initAcc_progSeries {α σ : ℝ} (h : InitAcc (progSeries α) σ) :
    σ ∈ Set.range fun x : ℤ ↦ α * x := by
  have key : ∀ ε > 0, ∃ m : ℤ, |α * m - σ| < ε := fun ε hε ↦ by
    obtain ⟨F, -, hF⟩ := h ε hε 0
    exact ⟨_, by rwa [sum_progSeries] at hF⟩
  rcases eq_or_ne α 0 with rfl | hα
  · refine ⟨0, ?_⟩
    by_contra hσ
    obtain ⟨m, hm⟩ := key |σ| (abs_pos.2 (Ne.symm (by simpa using hσ)))
    simp at hm
  · obtain ⟨m₀, hm₀⟩ := key (|α| / 2) (by positivity)
    refine ⟨m₀, ?_⟩
    by_contra hne
    have hpos : 0 < |α * m₀ - σ| := abs_pos.2 (sub_ne_zero.2 hne)
    obtain ⟨m, hm⟩ := key (min |α * m₀ - σ| (|α| / 2)) (lt_min hpos (by positivity))
    have h1 := lt_of_lt_of_le hm (min_le_left _ _)
    have h2 := lt_of_lt_of_le hm (min_le_right _ _)
    have hmm : m = m₀ := by
      have h3 : |α| * |((m - m₀ : ℤ) : ℝ)| < |α| * 1 := by
        rw [← abs_mul]
        push_cast
        calc |α * (m - m₀)| = |(α * m - σ) - (α * m₀ - σ)| := by ring_nf
          _ ≤ |α * m - σ| + |α * m₀ - σ| := abs_sub _ _
          _ < |α| / 2 + |α| / 2 := add_lt_add h2 hm₀
          _ = |α| * 1 := by ring
      have h4 := lt_of_mul_lt_mul_left h3 (abs_nonneg α)
      have h5 : |m - m₀| < 1 := by
        rw [← Int.cast_abs] at h4
        exact_mod_cast h4
      have := Int.abs_lt_one_iff.1 h5
      omega
    subst hmm
    exact lt_irrefl _ h1

/-- The rearrangement set of `progSeries α` is `{α x : x ∈ ℤ}`. -/
theorem rearrSums_progSeries (α : ℝ) :
    rearrSums (progSeries α) = Set.range fun x : ℤ ↦ α * x := by
  ext σ
  constructor
  · rintro ⟨π, hπ⟩
    exact mem_range_of_initAcc_progSeries (initAcc_of_hasGaps hπ (hasGaps_progSeries α hπ))
  · rintro ⟨m, rfl⟩
    have h0 : InitAcc (progSeries α) 0 := fun ε hε n ↦
      ⟨range (8 * n), range_subset_range.2 (by omega), by
        rw [sum_progSeries, sum_range_progPat]; simpa using hε⟩
    have h1 : α ∈ accessibleSubgroup (progSeries α) h0 := fun ε hε n ↦
      ⟨range (8 * n + 2), range_subset_range.2 (by omega), by
        rw [sum_progSeries, sum_range_progPat_add_two]; simpa using hε⟩
    have hm : α * m ∈ accessibleSubgroup (progSeries α) h0 := by
      have := zsmul_mem h1 m
      rwa [zsmul_eq_mul, mul_comm] at this
    exact mem_rearrSums_of_initAcc (infinite_zero_progSeries α) hm

/-- **Fact (1) of Scottish Book Problem 28.** Every arithmetic progression `{α x + d : x ∈ ℤ}` is
the rearrangement set of some series. -/
theorem exists_rearrSums_eq_range (α d : ℝ) :
    ∃ a : ℕ → ℝ, rearrSums a = Set.range fun x : ℤ ↦ α * x + d := by
  refine ⟨progSeries α + fun i ↦ if i = 0 then d else 0, ?_⟩
  rw [rearrSums_add_of_summable (hasSum_ite_eq 0 d).summable, (hasSum_ite_eq 0 d).tsum_eq,
    rearrSums_progSeries, ← Set.range_comp]
  rfl

end Funktor.P28
