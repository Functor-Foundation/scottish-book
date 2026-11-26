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

public import Mathlib.Algebra.Order.Ring.Star
public import Mathlib.Algebra.Order.Star.Real

/-!
# Limits of `F N / N` along blocks of integers

* `tendsto_div_natCast_of_forall_abs_le`: if for every `ε > 0` eventually `|f k| ≤ ε k + C`,
  then `f k / k → 0`;
* `partialSups_le_sup_of_monotone`: past `i₀`, a running maximum is bounded by its value at `i₀`
  and a monotone majorant;
* `abs_sub_le_mul_sub_of_forall_ge`: telescoping of increments bounded by `c (b (j + 1) - b j)`;
* `tendsto_partialSups_div_natCast`: if `f k / k → 0`, the running maximum `partialSups f k` is
  also `o(k)`;
* `StrictMono.exists_block`: for a strictly increasing `q : ℕ → ℕ`, every `N > q j₀` lies in a block
  `(q j, q (j + 1)]` with `j ≥ j₀`;
* `tendsto_div_natCast_of_blocks`: a criterion of Stolz type. If `ℕ` is cut into blocks
  `(q j, q (j + 1)]`, the increments of `F` over the blocks are `o(q (j + 1) - q j)` and the
  oscillation of `F` inside a block is `o(q j)`, then `F N / N → 0`.

The last two are used for Cesàro means of rearranged series (Scottish Book Problem 28), where a
rearrangement changes the partial sums only inside blocks.
-/

@[expose] public section

open Finset Filter Topology

/- ### Auxiliary lemmas -/

/-- If for every `ε > 0` the sequence `|f k|` is eventually at most `ε k + C` for some constant `C`,
then `f k / k → 0`. -/
theorem tendsto_div_natCast_of_forall_abs_le {f : ℕ → ℝ}
    (h : ∀ ε > 0, ∃ C, ∀ᶠ k : ℕ in atTop, |f k| ≤ ε * k + C) :
    Tendsto (fun k : ℕ ↦ f k / k) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨C, hC⟩ := h (ε / 2) (half_pos hε)
  obtain ⟨k₀, hk₀⟩ := (hC.and (eventually_gt_atTop ⌈2 * |C| / ε⌉₊)).exists_forall_of_atTop
  refine ⟨k₀, fun k hk ↦ ?_⟩
  obtain ⟨h1, h2⟩ := hk₀ k hk
  have hk : 2 * |C| / ε < k := (Nat.le_ceil _).trans_lt (by exact_mod_cast h2)
  have hkpos : (0 : ℝ) < k := lt_of_le_of_lt (by positivity) hk
  rw [div_lt_iff₀ hε] at hk
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hkpos, div_lt_iff₀ hkpos]
  nlinarith [le_abs_self C]

/-- If `f i ≤ g i` for all `i ≥ i₀` and `g` is monotone, then the running maximum of `f` at `k` is
at most `partialSups f i₀ ⊔ g k`. -/
theorem partialSups_le_sup_of_monotone {α : Type*} [SemilatticeSup α] {f g : ℕ → α} {i₀ : ℕ}
    (h : ∀ i ≥ i₀, f i ≤ g i) (hg : Monotone g) (k : ℕ) :
    partialSups f k ≤ partialSups f i₀ ⊔ g k := by
  refine partialSups_le f k _ fun i hik ↦ ?_
  rcases le_or_gt i i₀ with hi | hi
  · exact (le_partialSups_of_le f hi).trans le_sup_left
  · exact ((h i hi.le).trans (hg hik)).trans le_sup_right

/-- **Telescoping.** If `|a (j + 1) - a j| ≤ c (b (j + 1) - b j)` for all `j ≥ j₀`, then
`|a j - a j₀| ≤ c (b j - b j₀)` for all `j ≥ j₀`. -/
theorem abs_sub_le_mul_sub_of_forall_ge {a b : ℕ → ℝ} {c : ℝ} {j₀ : ℕ}
    (h : ∀ j ≥ j₀, |a (j + 1) - a j| ≤ c * (b (j + 1) - b j)) :
    ∀ j ≥ j₀, |a j - a j₀| ≤ c * (b j - b j₀) := by
  intro j hj
  induction j, hj using Nat.le_induction with
  | base => simp
  | succ j hj ih =>
    calc |a (j + 1) - a j₀| ≤ |a (j + 1) - a j| + |a j - a j₀| := abs_sub_le _ _ _
      _ ≤ c * (b (j + 1) - b j) + c * (b j - b j₀) := add_le_add (h j hj) ih
      _ = c * (b (j + 1) - b j₀) := by ring

/- ### Running maxima and blocks -/

/-- The running maximum of an `o(k)` sequence is `o(k)`. -/
theorem tendsto_partialSups_div_natCast {f : ℕ → ℝ}
    (hf : Tendsto (fun k : ℕ ↦ f k / k) atTop (𝓝 0)) :
    Tendsto (fun k : ℕ ↦ partialSups f k / k) atTop (𝓝 0) := by
  refine tendsto_div_natCast_of_forall_abs_le fun ε hε ↦ ?_
  obtain ⟨i₀, hi₀⟩ :=
    ((hf.eventually (gt_mem_nhds hε)).and (eventually_gt_atTop 0)).exists_forall_of_atTop
  have hle : ∀ i ≥ i₀, f i ≤ ε * i := fun i hi ↦
    ((div_lt_iff₀ (by exact_mod_cast (hi₀ i hi).2)).1 (hi₀ i hi).1).le
  refine ⟨|partialSups f i₀| + |f 0|, Eventually.of_forall fun k ↦ abs_le.2 ⟨?_, ?_⟩⟩
  · linarith [le_partialSups_of_le f (Nat.zero_le k), neg_abs_le (f 0),
      abs_nonneg (partialSups f i₀), mul_nonneg hε.le (Nat.cast_nonneg k)]
  · refine (partialSups_le_sup_of_monotone hle (fun a b hab ↦ ?_) k).trans (sup_le ?_ ?_)
    · exact mul_le_mul_of_nonneg_left (by exact_mod_cast hab) hε.le
    · linarith [le_abs_self (partialSups f i₀), abs_nonneg (f 0),
        mul_nonneg hε.le (Nat.cast_nonneg k)]
    · linarith [abs_nonneg (partialSups f i₀), abs_nonneg (f 0)]

/-- For a strictly increasing `q : ℕ → ℕ`, every `N > q j₀` lies in a block `(q j, q (j + 1)]`
with `j ≥ j₀`. -/
lemma StrictMono.exists_block {q : ℕ → ℕ} (hq : StrictMono q) {j₀ N : ℕ} (hN : q j₀ < N) :
    ∃ j ≥ j₀, q j < N ∧ N ≤ q (j + 1) := by
  have hex : ∃ j, N ≤ q (j + 1) := ⟨N, (hq.id_le N).trans (hq.monotone (Nat.le_succ N))⟩
  classical
  set j := Nat.find hex with hj
  have h1 : N ≤ q (j + 1) := Nat.find_spec hex
  have h2 : q j < N := by
    rcases Nat.eq_zero_or_pos j with h0 | hpos
    · rw [h0]
      exact (hq.monotone (Nat.zero_le j₀)).trans_lt hN
    · have := Nat.find_min hex (show j - 1 < j by omega)
      rw [show j - 1 + 1 = j by omega] at this
      exact not_le.1 this
  refine ⟨j, ?_, h2, h1⟩
  by_contra hlt
  push Not at hlt
  exact absurd ((hq.monotone (show j + 1 ≤ j₀ by omega)).trans_lt hN) (not_lt.2 h1)

/-- **A criterion of Stolz type on blocks.** If the increments of `F` over the blocks
`(q j, q (j + 1)]` are `o(q (j + 1) - q j)` and the oscillation of `F` inside a block is `o(q j)`,
then `F N / N → 0`. -/
theorem tendsto_div_natCast_of_blocks {q : ℕ → ℕ} (hq : StrictMono q) {F : ℕ → ℝ}
    (h1 : ∀ ε > 0, ∀ᶠ j in atTop,
      |F (q (j + 1)) - F (q j)| ≤ ε * ((q (j + 1) : ℝ) - q j))
    (h2 : ∀ ε > 0, ∀ᶠ j in atTop, ∀ N, q j < N → N ≤ q (j + 1) → |F N - F (q j)| ≤ ε * q j) :
    Tendsto (fun N : ℕ ↦ F N / N) atTop (𝓝 0) := by
  refine tendsto_div_natCast_of_forall_abs_le fun ε hε ↦ ?_
  obtain ⟨j₀, hj₀⟩ :=
    ((h1 (ε / 2) (by positivity)).and (h2 (ε / 2) (by positivity))).exists_forall_of_atTop
  refine ⟨|F (q j₀)|, (eventually_gt_atTop (q j₀)).mono fun N hN ↦ ?_⟩
  obtain ⟨j, hj, hjN, hNj⟩ := hq.exists_block hN
  have hA := (hj₀ j hj).2 N hjN hNj
  have hB : |F (q j) - F (q j₀)| ≤ ε / 2 * ((q j : ℝ) - q j₀) :=
    abs_sub_le_mul_sub_of_forall_ge (a := fun j ↦ F (q j)) (b := fun j ↦ (q j : ℝ))
      (fun j hj ↦ (hj₀ j hj).1) j hj
  have hqjN : ε * q j ≤ ε * N := mul_le_mul_of_nonneg_left (by exact_mod_cast hjN.le) hε.le
  have hq0 : 0 ≤ ε / 2 * q j₀ := by positivity
  calc |F N| = |(F N - F (q j)) + (F (q j) - F (q j₀)) + F (q j₀)| := by ring_nf
    _ ≤ |F N - F (q j)| + |F (q j) - F (q j₀)| + |F (q j₀)| := abs_add_three _ _ _
    _ ≤ ε * N + |F (q j₀)| := by linarith
