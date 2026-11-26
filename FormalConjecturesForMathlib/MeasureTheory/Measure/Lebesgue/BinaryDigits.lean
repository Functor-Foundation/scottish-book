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

public import Mathlib.Analysis.Real.OfDigits
public import Mathlib.MeasureTheory.Function.Floor
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-!
# Binary digits are independent under Lebesgue measure

`Real.binaryDigitSet n` is the set of reals whose `n`-th binary digit after the point is `1`
(via `Real.digits`). Main results:

* `Real.volume_biInter_binaryDigitSet`: on `[0, 1)`, finitely many digit events are independent
  with probability `1/2` each; proved by induction through the doubling map
  `Real.doublingMap`, which shifts the digits: `Real.biInter_binaryDigitSet_inter_Ico` splits off
  the first digit, `Real.volume_setOf_doublingMap_mem` computes the measure of the remaining
  condition, and `Finset.card_eq_card_preimage_succ_add` counts the digits.
* `Real.measurable_ofDigits_digits_two`: reconstructing a real from its binary digits is
  measurable with respect to any σ-algebra in which the digit events are measurable.

Used for the separable case of Problem 191 of the Scottish Book.
-/

@[expose] public section

open MeasureTheory Set

namespace Real

/-- The set of `t` whose `n`-th binary digit (after the point) is `1`. -/
def binaryDigitSet (n : ℕ) : Set ℝ := {t | Real.digits t 2 n = 1}

lemma mem_binaryDigitSet_iff (n : ℕ) (t : ℝ) :
    t ∈ binaryDigitSet n ↔ ⌊t * 2 ^ (n + 1)⌋₊ % 2 = 1 := by
  simp only [binaryDigitSet, mem_ofPred_eq, Real.digits, Fin.ext_iff, Fin.val_ofNat, Fin.val_one]
  norm_num

lemma measurableSet_binaryDigitSet (n : ℕ) : MeasurableSet (binaryDigitSet n) := by
  have : binaryDigitSet n = (fun t : ℝ ↦ ⌊t * 2 ^ (n + 1)⌋₊ % 2) ⁻¹' {1} := by
    ext t; simp [mem_binaryDigitSet_iff]
  rw [this]
  have hf : Measurable (fun t : ℝ ↦ ⌊t * 2 ^ (n + 1)⌋₊) :=
    Nat.measurable_floor.comp (measurable_id.mul_const _)
  exact ((measurable_from_nat (f := fun m : ℕ ↦ m % 2)).comp hf) (measurableSet_singleton 1)

/-- The doubling map `t ↦ 2t mod 1` on `[0, 1)`, written without `Int.fract`. -/
noncomputable def doublingMap (t : ℝ) : ℝ := if t < 1 / 2 then 2 * t else 2 * t - 1

lemma measurable_doublingMap : Measurable doublingMap :=
  Measurable.ite measurableSet_Iio (measurable_const.mul measurable_id)
    ((measurable_const.mul measurable_id).sub_const 1)

lemma mem_binaryDigitSet_zero_iff {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) :
    t ∈ binaryDigitSet 0 ↔ 1 / 2 ≤ t := by
  rw [mem_binaryDigitSet_iff, show t * 2 ^ (0 + 1) = t * 2 by ring]
  rcases lt_or_ge t (1 / 2) with h | h
  · have : ⌊t * 2⌋₊ = 0 := Nat.floor_eq_zero.2 (by linarith)
    rw [this]
    simp only [Nat.zero_mod, zero_ne_one, false_iff, not_le]
    exact h
  · have : ⌊t * 2⌋₊ = 1 := by
      rw [Nat.floor_eq_iff (by linarith [ht.1])]; constructor <;> push_cast <;> linarith [ht.2]
    rw [this]
    simp only [Nat.one_mod, true_iff]
    exact h

lemma mem_binaryDigitSet_succ_iff (t : ℝ) (n : ℕ) :
    t ∈ binaryDigitSet (n + 1) ↔ doublingMap t ∈ binaryDigitSet n := by
  rw [mem_binaryDigitSet_iff, mem_binaryDigitSet_iff, doublingMap]
  split_ifs with h
  · rw [show 2 * t * 2 ^ (n + 1) = t * 2 ^ (n + 1 + 1) by ring]
  · have hx : 0 ≤ (2 * t - 1) * 2 ^ (n + 1) := by
      have : 0 ≤ 2 * t - 1 := by linarith [not_lt.1 h]
      positivity
    have h1 : t * 2 ^ (n + 1 + 1) = (2 * t - 1) * 2 ^ (n + 1) + ((2 ^ n * 2 : ℕ) : ℝ) := by
      push_cast; ring
    rw [h1, Nat.floor_add_natCast hx, Nat.add_mul_mod_self_right]

lemma volume_doublingMap_lower (E : Set ℝ) :
    volume {t | t ∈ Ico (0 : ℝ) (1 / 2) ∧ doublingMap t ∈ E} = 2⁻¹ * volume (E ∩ Ico 0 1) := by
  have : {t | t ∈ Ico (0 : ℝ) (1 / 2) ∧ doublingMap t ∈ E} = (fun t ↦ 2 * t) ⁻¹' (E ∩ Ico 0 1) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ico, mem_preimage, mem_inter_iff, doublingMap]
    constructor
    · rintro ⟨⟨h0, h1⟩, hE⟩
      rw [if_pos h1] at hE
      exact ⟨hE, by linarith, by linarith⟩
    · rintro ⟨hE, h0, h1⟩
      have h1' : t < 1 / 2 := by linarith
      rw [if_pos h1']
      exact ⟨⟨by linarith, h1'⟩, hE⟩
  rw [this, Real.volume_preimage_mul_left two_ne_zero, abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹),
    ENNReal.ofReal_inv_of_pos two_pos, ENNReal.ofReal_ofNat]

lemma volume_doublingMap_upper (E : Set ℝ) :
    volume {t | t ∈ Ico (1 / 2 : ℝ) 1 ∧ doublingMap t ∈ E} = 2⁻¹ * volume (E ∩ Ico 0 1) := by
  have : {t | t ∈ Ico (1 / 2 : ℝ) 1 ∧ doublingMap t ∈ E} =
      (fun t ↦ 2 * t) ⁻¹' ((fun s ↦ s + (-1)) ⁻¹' (E ∩ Ico 0 1)) := by
    ext t
    simp only [mem_ofPred_eq, mem_Ico, mem_preimage, mem_inter_iff, doublingMap]
    constructor
    · rintro ⟨⟨h0, h1⟩, hE⟩
      rw [if_neg (not_lt.2 h0)] at hE
      exact ⟨by simpa [sub_eq_add_neg] using hE, by linarith, by linarith⟩
    · rintro ⟨hE, h0, h1⟩
      have h0' : 1 / 2 ≤ t := by linarith
      rw [if_neg (not_lt.2 h0')]
      exact ⟨⟨h0', by linarith⟩, by simpa [sub_eq_add_neg] using hE⟩
  rw [this, Real.volume_preimage_mul_left two_ne_zero, measure_preimage_add_right,
    abs_of_pos (by norm_num : (0 : ℝ) < 2⁻¹), ENNReal.ofReal_inv_of_pos two_pos,
    ENNReal.ofReal_ofNat]

lemma doublingMap_mem_Ico {t : ℝ} (ht : t ∈ Ico (0 : ℝ) 1) : doublingMap t ∈ Ico (0 : ℝ) 1 := by
  obtain ⟨h0, h1⟩ := ht
  unfold doublingMap
  split_ifs with h <;> constructor <;> linarith

/-- Splitting a finite set of naturals into `0` and the shifted rest. -/
theorem _root_.Finset.card_eq_card_preimage_succ_add (S : Finset ℕ) :
    S.card = (S.preimage Nat.succ Nat.succ_injective.injOn).card + if 0 ∈ S then 1 else 0 := by
  classical
  rw [Finset.card_preimage]
  have : ({x ∈ S | x ∈ Set.range Nat.succ} : Finset ℕ) = S.erase 0 := by
    ext n
    simp only [Finset.mem_filter, Set.mem_range, Finset.mem_erase]
    constructor
    · rintro ⟨hn, m, rfl⟩; exact ⟨Nat.succ_ne_zero m, hn⟩
    · rintro ⟨h0, hn⟩; exact ⟨hn, n - 1, by omega⟩
  rw [this]
  split_ifs with h0
  · rw [Finset.card_erase_of_mem h0]
    have := Finset.card_pos.2 ⟨0, h0⟩
    omega
  · rw [Finset.erase_eq_of_notMem h0, add_zero]

/-- The first digit is read off from `t ≥ 1/2`, the others from the doubling map. -/
lemma biInter_binaryDigitSet_inter_Ico (S : Finset ℕ) :
    (⋂ n ∈ S, binaryDigitSet n) ∩ Ico 0 1 =
      {t | t ∈ Ico (0 : ℝ) 1 ∧ (0 ∈ S → 1 / 2 ≤ t) ∧
        doublingMap t ∈ ⋂ n ∈ S.preimage Nat.succ Nat.succ_injective.injOn, binaryDigitSet n} := by
  ext t
  simp only [mem_inter_iff, mem_iInter, mem_ofPred_eq, Finset.mem_preimage]
  constructor
  · rintro ⟨h, ht⟩
    refine ⟨ht, fun h0 ↦ (mem_binaryDigitSet_zero_iff ht).1 (h 0 h0), fun m hm ↦ ?_⟩
    exact (mem_binaryDigitSet_succ_iff t m).1 (h _ hm)
  · rintro ⟨ht, h0, h⟩
    refine ⟨fun n hn ↦ ?_, ht⟩
    rcases n with _ | m
    · exact (mem_binaryDigitSet_zero_iff ht).2 (h0 hn)
    · exact (mem_binaryDigitSet_succ_iff t m).2 (h m hn)

/-- The doubling map preserves Lebesgue measure on `[0, 1)`; with the extra condition `t ≥ 1/2`
only half of the measure is left. -/
lemma volume_setOf_doublingMap_mem (p : Prop) [Decidable p] {E : Set ℝ} (hE : MeasurableSet E) :
    volume {t | t ∈ Ico (0 : ℝ) 1 ∧ (p → 1 / 2 ≤ t) ∧ doublingMap t ∈ E} =
      (if p then 2⁻¹ else 1) * volume (E ∩ Ico 0 1) := by
  have hupper : {t | t ∈ Ico (1 / 2 : ℝ) 1 ∧ doublingMap t ∈ E} ⊆
      {t | t ∈ Ico (0 : ℝ) 1 ∧ (p → 1 / 2 ≤ t) ∧ doublingMap t ∈ E} :=
    fun t ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨by linarith, h2⟩, fun _ ↦ h1, h3⟩
  split_ifs with hp
  · rw [← volume_doublingMap_upper]
    refine congrArg volume (hupper.antisymm' fun t ⟨⟨_, h1⟩, h2, h3⟩ ↦ ⟨⟨h2 hp, h1⟩, h3⟩)
  · have : {t | t ∈ Ico (0 : ℝ) 1 ∧ (p → 1 / 2 ≤ t) ∧ doublingMap t ∈ E} =
        {t | t ∈ Ico (0 : ℝ) (1 / 2) ∧ doublingMap t ∈ E} ∪
          {t | t ∈ Ico (1 / 2 : ℝ) 1 ∧ doublingMap t ∈ E} := by
      refine Set.Subset.antisymm (fun t ⟨⟨h1, h2⟩, _, h3⟩ ↦ ?_) (Set.union_subset
        (fun t ⟨⟨h1, h2⟩, h3⟩ ↦ ⟨⟨h1, by linarith⟩, fun h ↦ absurd h hp, h3⟩) hupper)
      rcases lt_or_ge t (1 / 2) with h | h
      · exact Or.inl ⟨⟨h1, h⟩, h3⟩
      · exact Or.inr ⟨⟨h, h2⟩, h3⟩
    have hdisj : Disjoint {t | t ∈ Ico (0 : ℝ) (1 / 2) ∧ doublingMap t ∈ E}
        {t | t ∈ Ico (1 / 2 : ℝ) 1 ∧ doublingMap t ∈ E} :=
      Set.disjoint_left.2 fun t ⟨⟨_, h1⟩, _⟩ ⟨⟨h2, _⟩, _⟩ ↦ by linarith
    rw [this, measure_union hdisj (measurableSet_Ico.inter (measurable_doublingMap hE)),
      volume_doublingMap_lower, volume_doublingMap_upper, ← two_mul, ← mul_assoc,
      ENNReal.mul_inv_cancel two_ne_zero ENNReal.ofNat_ne_top]

/-- **Independence of binary digits**: on `[0, 1)`, the events "the `n`-th binary digit is `1`"
for `n` in a finite set `S` have joint Lebesgue measure `2⁻¹ ^ S.card`. -/
theorem volume_biInter_binaryDigitSet (S : Finset ℕ) :
    volume ((⋂ n ∈ S, binaryDigitSet n) ∩ Ico 0 1) = 2⁻¹ ^ S.card := by
  classical
  suffices h : ∀ N, ∀ S : Finset ℕ, (∀ n ∈ S, n < N) →
      volume ((⋂ n ∈ S, binaryDigitSet n) ∩ Ico 0 1) = 2⁻¹ ^ S.card from
    h (S.sup id + 1) S fun n hn ↦ Nat.lt_succ_of_le (Finset.le_sup (f := id) hn)
  intro N
  induction N with
  | zero =>
    intro S hS
    obtain rfl : S = ∅ := Finset.eq_empty_of_forall_notMem fun n hn ↦ by simpa using hS n hn
    simp [Real.volume_Ico]
  | succ N ih =>
    intro S hS
    rw [biInter_binaryDigitSet_inter_Ico, volume_setOf_doublingMap_mem _
      (Finset.measurableSet_biInter _ fun n _ ↦ measurableSet_binaryDigitSet n),
      ih _ fun m hm ↦ by have := hS _ (Finset.mem_preimage.1 hm); omega,
      Finset.card_eq_card_preimage_succ_add S]
    split_ifs <;> simp [pow_succ']

/-- A real-valued map is recovered measurably from its binary digits once the digit events are
measurable. -/
lemma measurable_ofDigits_digits_two {X : Type*} [m : MeasurableSpace X] (φ : X → ℝ)
    (h : ∀ n, MeasurableSet {x | Real.digits (φ x) 2 n = 1}) :
    Measurable fun x ↦ Real.ofDigits (Real.digits (φ x) 2) := by
  refine Real.continuous_ofDigits.measurable.comp (measurable_pi_lambda _ fun n ↦ ?_)
  refine measurable_to_countable' fun i ↦ ?_
  rcases (by omega : i = 0 ∨ i = 1) with rfl | rfl
  · have : (fun x ↦ Real.digits (φ x) 2 n) ⁻¹' {0} = {x | Real.digits (φ x) 2 n = 1}ᶜ := by
      ext x
      simp only [mem_preimage, mem_singleton_iff, mem_compl_iff, mem_ofPred_eq]
      generalize Real.digits (φ x) 2 n = d
      fin_cases d <;> simp
    rw [this]
    exact (h n).compl
  · exact h n

end Real
