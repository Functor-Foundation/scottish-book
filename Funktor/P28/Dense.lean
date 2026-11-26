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
import Funktor.P28.Shift
import Funktor.P28.SmallTerms

/-!
# The case of dense terms bounded away from `0` (§3 of Bagemihl–Erdős)

If the nonzero terms satisfy `|a n| ≥ δ > 0` and some `C₁`-convergent rearrangement has no long
gaps of zeros, every real number is the `C₁`-sum of a rearrangement (`denseTermsClaim`).

The proof follows the construction of §3 of the paper (formulas (25)–(28) there): positive (and
negative) terms are dense (`posDense_of_not_hasGaps`); one shift step (`exists_shift_step`) adds
any `D ∈ (0, δ)` to the `C₁`-sum by moving, in every slowly growing block, its last term (a positive
one) back by `⌊D · (block length) / term⌋` places (`tendsto_cesaroMean_rot`), and the rearranged
series has dense positive terms again (`posDense_comp_rot`). Iterating gives every `τ ≥ σ`; the same
for `-a` gives every `τ ≤ σ`. Details are ours where the paper is brief: the explicit choice of the
blocks, the proof that the positive terms stay dense, and a variant of the window argument.
-/

open Finset Filter Topology

namespace Funktor.P28

/-- **The rotation keeps the positive terms dense** if the blocks grow slowly. -/
theorem posDense_comp_rot {x : ℕ → ℝ} (hpos : PosDense x) {q P : ℕ → ℕ} (hq : StrictMono q)
    (hP1 : ∀ j, q j < P j) (hP2 : ∀ j, P j ≤ q (j + 1))
    (hB : ∀ ε > 0, ∀ᶠ j in atTop, ((q (j + 1) : ℝ) - q j) ≤ ε * q j) :
    PosDense (x ∘ rotPerm hP2 (rot_hQP hP1)) := by
  intro η hη
  set θ := min η 1 / 8 with hθ
  have hθ0 : 0 < θ := by positivity
  have hθ1 : θ ≤ 1 / 8 := by rw [hθ]; linarith [min_le_right η 1]
  have hθη : 8 * θ ≤ η := by rw [hθ]; linarith [min_le_left η 1]
  obtain ⟨j₁, hj₁⟩ := (hB θ hθ0).exists_forall_of_atTop
  obtain ⟨N₀, hN₀⟩ := hpos θ hθ0
  -- every positive term far enough has a positive image nearby
  have key : ∀ k, q j₁ < k → 0 < x k → ∃ k', 0 < (x ∘ rotPerm hP2 (rot_hQP hP1)) k' ∧
      (1 - θ) * (k : ℝ) ≤ k' ∧ (k' : ℝ) ≤ (1 + θ) * k := by
    intro k hk hxk
    refine ⟨rotInv P (fun j ↦ q (j + 1)) k, ?_, ?_⟩
    · simp only [Function.comp_apply, rotPerm_apply, rotFun_rotInv hP2 (rot_hQP hP1)]
      exact hxk
    · have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
      rcases rotInv_eq_or_mem hP2 (rot_hQP hP1) k with h | ⟨h1, h2, h3⟩
      · rw [h]
        constructor <;> nlinarith
      · set b := bIdx (fun j ↦ q (j + 1)) k with hbdef
        have hkb : k ≤ q (b + 1) := le_Q_bIdx hP2 (rot_hQP hP1) k
        have hb1 := hP1 b
        have hbj : j₁ ≤ b := by
          by_contra hlt
          push Not at hlt
          have := hq.monotone (show b + 1 ≤ j₁ by omega)
          omega
        have hL := hj₁ b hbj
        have h3' : rotInv P (fun j ↦ q (j + 1)) k ≤ q (b + 1) := h3
        have c1 : (q b : ℝ) < k := by exact_mod_cast hb1.trans_le h1
        have c2 : (k : ℝ) ≤ q (b + 1) := by exact_mod_cast hkb
        have c3 : (q b : ℝ) < rotInv P (fun j ↦ q (j + 1)) k := by exact_mod_cast hb1.trans_le h2
        have c4 : (rotInv P (fun j ↦ q (j + 1)) k : ℝ) ≤ q (b + 1) := by exact_mod_cast h3'
        have hq0 : (0 : ℝ) ≤ q b := Nat.cast_nonneg _
        constructor <;> nlinarith
  obtain ⟨N₂, hN₂⟩ := exists_nat_gt (1 / θ)
  refine ⟨max (max N₀ (q j₁)) N₂, fun N hN M hM ↦ ?_⟩
  have hNN₀ : N₀ ≤ N := (le_max_left _ _).trans ((le_max_left _ _).trans hN)
  have hNq : q j₁ ≤ N := (le_max_right _ _).trans ((le_max_left _ _).trans hN)
  have hNN₂ : N₂ ≤ N := (le_max_right _ _).trans hN
  have hNθ : 1 < θ * N := by
    have : 1 / θ < N := hN₂.trans_le (by exact_mod_cast hNN₂)
    rw [div_lt_iff₀ hθ0] at this
    linarith
  have hN0 : (0 : ℝ) ≤ N := Nat.cast_nonneg N
  set N' := ⌈(1 + 2 * θ) * (N : ℝ)⌉₊ with hN'
  have hN'1 : (1 + 2 * θ) * (N : ℝ) ≤ N' := Nat.le_ceil _
  have hN'2 : (N' : ℝ) < (1 + 2 * θ) * N + 1 := Nat.ceil_lt_add_one (by positivity)
  have hNN' : N ≤ N' := by
    have : (N : ℝ) ≤ N' := by nlinarith
    exact_mod_cast this
  obtain ⟨k, hk1, hk2, hk3⟩ := hN₀ N' (hNN₀.trans hNN') ⌈(1 + θ) * (N' : ℝ)⌉₊ (Nat.le_ceil _)
  have hk2' : (k : ℝ) < (1 + θ) * N' + 1 := by
    have : (k : ℝ) < ⌈(1 + θ) * (N' : ℝ)⌉₊ := by exact_mod_cast hk2
    linarith [Nat.ceil_lt_add_one (show 0 ≤ (1 + θ) * (N' : ℝ) by positivity)]
  have hk1' : (N' : ℝ) < k := by exact_mod_cast hk1
  obtain ⟨k', hk'pos, hk'1, hk'2⟩ := key k (by omega) hk3
  have hMr : (1 + η) * (N : ℝ) ≤ M := hM
  refine ⟨k', ?_, ?_, hk'pos⟩
  · have : (N : ℝ) < k' := by nlinarith
    exact_mod_cast this
  · have : (k' : ℝ) < M := by nlinarith
    exact_mod_cast this

/-- **One shift step:** for `0 < D < δ` some rearrangement has `C₁`-sum `σ + D` and dense positive
terms. -/
theorem exists_shift_step {x : ℕ → ℝ} {σ δ D : ℝ} (hx : ∀ n, x n ≠ 0 → δ ≤ |x n|)
    (h : Tendsto (cesaroMean x) atTop (𝓝 σ)) (hpos : PosDense x) (hD : 0 < D) (hDδ : D < δ) :
    ∃ π : Equiv.Perm ℕ, Tendsto (cesaroMean (x ∘ π)) atTop (𝓝 (σ + D)) ∧ PosDense (x ∘ π) := by
  obtain ⟨q, hq, hqx, hA, hB⟩ := exists_slow_blocks hpos (partialSups _).monotone
    (fun k ↦ (psBound_nonneg 0).trans (le_partialSups_of_le _ (Nat.zero_le k)))
    (tendsto_partialSups_div_natCast (tendsto_psBound_div h))
  have hv : ∀ j, δ ≤ x (q (j + 1)) := fun j ↦ by
    have := hx _ (hqx j).ne'
    rwa [abs_of_pos (hqx j)] at this
  have hL : ∀ j, (0 : ℝ) < (q (j + 1) : ℝ) - q j := fun j ↦ by
    have : (q j : ℝ) < q (j + 1) := by exact_mod_cast hq (Nat.lt_succ_self j)
    linarith
  set u : ℕ → ℕ := fun j ↦ ⌊D * ((q (j + 1) : ℝ) - q j) / x (q (j + 1))⌋₊ with hu
  have hu_le : ∀ j, (u j : ℝ) * x (q (j + 1)) ≤ D * ((q (j + 1) : ℝ) - q j) := fun j ↦ by
    have := Nat.floor_le (show 0 ≤ D * ((q (j + 1) : ℝ) - q j) / x (q (j + 1)) by
      have := hL j; have := hqx j; positivity)
    rwa [le_div_iff₀ (hqx j)] at this
  have hu_lt : ∀ j, D * ((q (j + 1) : ℝ) - q j) < (u j : ℝ) * x (q (j + 1)) + x (q (j + 1)) :=
    fun j ↦ by
      have := Nat.lt_floor_add_one (D * ((q (j + 1) : ℝ) - q j) / x (q (j + 1)))
      rw [div_lt_iff₀ (hqx j)] at this
      linarith
  have hu_L : ∀ j, u j + q j < q (j + 1) := fun j ↦ by
    have h1 := hu_le j
    have h2 := hv j
    have h3 := hL j
    have h4 : (u j : ℝ) * δ ≤ (u j : ℝ) * x (q (j + 1)) :=
      mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _)
    have h5 : (u j : ℝ) < (q (j + 1) : ℝ) - q j := by
      by_contra hcon
      push Not at hcon
      have hδ0 : 0 < δ := hD.trans hDδ
      have h6 : δ * ((q (j + 1) : ℝ) - q j) ≤ δ * u j := mul_le_mul_of_nonneg_left hcon hδ0.le
      have h7 : D * ((q (j + 1) : ℝ) - q j) < δ * ((q (j + 1) : ℝ) - q j) :=
        mul_lt_mul_of_pos_right hDδ h3
      linarith
    have : (u j : ℝ) + q j < q (j + 1) := by linarith
    exact_mod_cast this
  set P : ℕ → ℕ := fun j ↦ q (j + 1) - u j with hP
  have hP1 : ∀ j, q j < P j := fun j ↦ by have := hu_L j; simp only [hP]; omega
  have hP2 : ∀ j, P j ≤ q (j + 1) := fun j ↦ Nat.sub_le _ _
  have hPu : ∀ j, q (j + 1) - P j = u j := fun j ↦ by have := hu_L j; simp only [hP]; omega
  refine ⟨rotPerm hP2 (rot_hQP hP1),
    tendsto_cesaroMean_rot h hq hP1 hP2 hD hqx (fun j ↦ ?_) (fun j ↦ ?_) hA hB,
    posDense_comp_rot hpos hq hP1 hP2 hB⟩
  · rw [hPu]
    exact hu_le j
  · rw [hPu]
    exact hu_lt j

/-- Iterated shifts reach every `τ ≥ σ`. -/
theorem mem_rearrSums_of_le {δ : ℝ} (hδ : 0 < δ) (k : ℕ) :
    ∀ (x : ℕ → ℝ) (σ τ : ℝ), (∀ n, x n ≠ 0 → δ ≤ |x n|) →
      Tendsto (cesaroMean x) atTop (𝓝 σ) → PosDense x → σ ≤ τ → τ ≤ σ + k * (δ / 2) →
      τ ∈ rearrSums x := by
  induction k with
  | zero =>
    intro x σ τ _ h _ h1 h2
    have : τ = σ := by
      simp only [Nat.cast_zero, zero_mul, add_zero] at h2
      linarith
    exact ⟨1, by rw [this]; simpa using h⟩
  | succ k ih =>
    intro x σ τ hx h hpos h1 h2
    rcases eq_or_lt_of_le h1 with rfl | hlt
    · exact ⟨1, by simpa using h⟩
    by_cases hsmall : τ - σ < δ
    · obtain ⟨π, hπ, -⟩ := exists_shift_step hx h hpos (sub_pos.2 hlt) hsmall
      exact ⟨π, by rwa [add_sub_cancel] at hπ⟩
    · obtain ⟨π, hπ, hπpos⟩ := exists_shift_step hx h hpos (half_pos hδ) (half_lt_self hδ)
      have hx' : ∀ n, (x ∘ π) n ≠ 0 → δ ≤ |(x ∘ π) n| := fun n ↦ hx (π n)
      have := ih (x ∘ π) (σ + δ / 2) τ hx' hπ hπpos (by linarith) (by push_cast at h2; linarith)
      rwa [rearrSums_comp] at this

lemma hasGaps_neg (x : ℕ → ℝ) : HasGaps (-x) ↔ HasGaps x := by
  simp only [HasGaps, Pi.neg_apply, neg_eq_zero]

/-- **§3 of Bagemihl–Erdős.** Dense nonzero terms bounded away from `0` make every number a
`C₁`-sum of a rearrangement. -/
theorem denseTermsClaim : DenseTermsClaim := by
  intro a ⟨δ, hδ, ha⟩ π σ h hng
  rw [← rearrSums_comp a π]
  set x := a ∘ π with hxdef
  have hx : ∀ n, x n ≠ 0 → δ ≤ |x n| := fun n ↦ ha (π n)
  have hx' : ∀ n, (-x) n ≠ 0 → δ ≤ |(-x) n| := fun n hn ↦ by
    simpa using hx n (by simpa using hn)
  have h' : Tendsto (cesaroMean (-x)) atTop (𝓝 (-σ)) :=
    h.neg.congr fun N ↦ (cesaroMean_neg x N).symm
  have hpos := posDense_of_not_hasGaps hδ hx h hng
  have hneg := posDense_of_not_hasGaps hδ hx' h' (by rwa [hasGaps_neg])
  refine Set.eq_univ_of_forall fun τ ↦ ?_
  rcases le_total σ τ with hτ | hτ
  · obtain ⟨k, hk⟩ := exists_nat_ge ((τ - σ) / (δ / 2))
    rw [div_le_iff₀ (half_pos hδ)] at hk
    exact mem_rearrSums_of_le hδ k x σ τ hx h hpos hτ (by linarith)
  · obtain ⟨k, hk⟩ := exists_nat_ge ((σ - τ) / (δ / 2))
    rw [div_le_iff₀ (half_pos hδ)] at hk
    have := mem_rearrSums_of_le hδ k (-x) (-σ) (-τ) hx' h' hneg (by linarith) (by linarith)
    rwa [mem_rearrSums_neg, neg_neg] at this

end Funktor.P28
