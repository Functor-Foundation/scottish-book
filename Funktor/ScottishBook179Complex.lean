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
import FormalConjectures.ScottishBook.«179»

/-!
# Scottish Book Problem 179: the Littlewood–Offord bound in the plane

Proof of `ScottishBook179.scottish_book_179` (the bound of Katona (1966) and Kleitman (1965) for
complex numbers), by Kleitman's class-splitting induction (1970) specialized to `ℂ`, details in
our words. We label the `2ⁿ` sign vectors so that
in each class the signed sums `a₀ + Σ εᵢ aᵢ` are pairwise at distance `≥ 2`; then a disc of radius
`1` contains at most one sum of each class. Adding a vector `a` splits a class `F` into
`{s - a : s ∈ F} ∪ {s* + a}` and `{s + a : s ∈ F, s ≠ s*}`, where `s*` maximizes `Re (s ā)`; the
new pair `s* + a`, `s - a` is at distance `≥ 2 ‖a‖` since `Re ((s* - s) ā) ≥ 0`. Class sizes behave
like the chains of a symmetric chain decomposition: the number of classes with at least `j`
elements is at most `B n j = C(n, ⌊(n + 1 - j) / 2⌋)`, which passes from `n` to `n + 1` by Pascal's
rule. For `j = 1` this is `C(n, ⌊n / 2⌋)`.
-/

open ScottishBook179

namespace Funktor.ScottishBook179Complex

open Finset

/-- The bound on the number of classes with at least `j` elements. -/
def B (n j : ℕ) : ℕ := if j ≤ n + 1 then n.choose ((n + 1 - j) / 2) else 0

lemma B_step (n j : ℕ) (hj : 1 ≤ j) : B n (max (j - 1) 1) + B n (j + 1) ≤ B (n + 1) j := by
  unfold B
  rcases Nat.lt_or_ge 1 j with h1 | h1
  · -- `j ≥ 2`
    rw [max_eq_left (by omega)]
    by_cases hjn : j ≤ n
    · rw [if_pos (by omega), if_pos (by omega), if_pos (by omega)]
      obtain ⟨k, hk⟩ : ∃ k, (n + 1 - (j - 1)) / 2 = k + 1 := ⟨(n + 1 - (j - 1)) / 2 - 1, by omega⟩
      have h2 : (n + 1 - (j + 1)) / 2 = k := by omega
      have h3 : (n + 1 + 1 - j) / 2 = k + 1 := by omega
      rw [hk, h2, h3, Nat.choose_succ_succ']
      omega
    · by_cases hj2 : j ≤ n + 2
      · rw [if_pos (by omega), if_neg (by omega), if_pos (by omega)]
        have h4 : (n + 1 - (j - 1)) / 2 = 0 := by omega
        have h5 : (n + 1 + 1 - j) / 2 = 0 := by omega
        rw [h4, h5]
        simp
      · rw [if_neg (by omega), if_neg (by omega)]
        simp
  · -- `j = 1`
    have hj1 : j = 1 := by omega
    subst hj1
    rw [show max (1 - 1) 1 = 1 by rfl, if_pos (show 1 ≤ n + 1 by omega),
      if_pos (show 1 ≤ n + 1 + 1 by omega)]
    rcases Nat.even_or_odd n with ⟨m, rfl⟩ | ⟨m, rfl⟩
    · rcases Nat.eq_zero_or_pos m with rfl | hm
      · simp
      · rw [if_pos (show 1 + 1 ≤ m + m + 1 by omega)]
        obtain ⟨p, rfl⟩ : ∃ p, m = p + 1 := ⟨m - 1, by omega⟩
        have e1 : (p + 1 + (p + 1) + 1 - 1) / 2 = p + 1 := by omega
        have e2 : (p + 1 + (p + 1) + 1 - (1 + 1)) / 2 = p := by omega
        have e3 : (p + 1 + (p + 1) + 1 + 1 - 1) / 2 = p + 1 := by omega
        rw [e1, e2, e3, Nat.choose_succ_succ' (p + 1 + (p + 1)) p]
        omega
    · rw [if_pos (show 1 + 1 ≤ 2 * m + 1 + 1 by omega)]
      have e1 : (2 * m + 1 + 1 - 1) / 2 = m := by omega
      have e2 : (2 * m + 1 + 1 - (1 + 1)) / 2 = m := by omega
      have e3 : (2 * m + 1 + 1 + 1 - 1) / 2 = m + 1 := by omega
      rw [e1, e2, e3, Nat.choose_succ_succ', Nat.choose_symm_half]

/-- The signed sum `a₀ + Σ εᵢ aᵢ`. -/
noncomputable def ssum {n : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (ε : Fin n → Bool) : ℂ :=
  a₀ + ∑ i, (sgn (ε i) : ℂ) * a i

lemma ssum_snoc {n : ℕ} (a₀ : ℂ) (a : Fin (n + 1) → ℂ) (ε : Fin n → Bool) (b : Bool) :
    ssum a₀ a (Fin.snoc ε b) =
      ssum a₀ (fun i ↦ a i.castSucc) ε + (sgn b : ℂ) * a (Fin.last n) := by
  unfold ssum
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.snoc_castSucc, Fin.snoc_last]
  ring

/-- Two sums `s* + a` and `s - a` with `Re ((s* - s) ā) ≥ 0` are at distance `≥ 2`. -/
lemma two_le_norm {s t a : ℂ} (ha : 1 ≤ ‖a‖) (h : 0 ≤ ((s - t) * (starRingEnd ℂ) a).re) :
    2 ≤ ‖(s + a) - (t - a)‖ := by
  have ha0 : 0 < ‖a‖ := by linarith
  have hre : ((s + a - (t - a)) * (starRingEnd ℂ) a).re = ((s - t) * (starRingEnd ℂ) a).re +
      2 * ‖a‖ ^ 2 := by
    have : (s + a - (t - a)) * (starRingEnd ℂ) a = (s - t) * (starRingEnd ℂ) a +
        2 * (a * (starRingEnd ℂ) a) := by ring
    rw [this, Complex.add_re, Complex.mul_conj, Complex.normSq_eq_norm_sq]
    simp [pow_two]
  have hle : ((s + a - (t - a)) * (starRingEnd ℂ) a).re ≤ ‖s + a - (t - a)‖ * ‖a‖ := by
    refine (Complex.re_le_norm _).trans ?_
    rw [norm_mul, Complex.norm_conj]
  have h2 : 2 * ‖a‖ ^ 2 ≤ ‖s + a - (t - a)‖ * ‖a‖ := by linarith
  have h3 : 2 * ‖a‖ ≤ ‖s + a - (t - a)‖ := by nlinarith
  linarith

/-- The class of a label. -/
def fib {n : ℕ} (lab : (Fin n → Bool) → (Fin n → Bool)) (ℓ : Fin n → Bool) :
    Finset (Fin n → Bool) :=
  univ.filter fun ε ↦ lab ε = ℓ

/-- The number of classes with at least `j` elements. -/
def cnt {n : ℕ} (lab : (Fin n → Bool) → (Fin n → Bool)) (j : ℕ) : ℕ :=
  #(univ.filter fun ℓ ↦ j ≤ #(fib lab ℓ))

/-- Kleitman's invariant. -/
def Good {n : ℕ} (a₀ : ℂ) (a : Fin n → ℂ) (lab : (Fin n → Bool) → (Fin n → Bool)) : Prop :=
  (∀ ε ε', lab ε = lab ε' → ε ≠ ε' → 2 ≤ ‖ssum a₀ a ε - ssum a₀ a ε'‖) ∧
    ∀ j, 1 ≤ j → cnt lab j ≤ B n j

lemma good_zero (a₀ : ℂ) (a : Fin 0 → ℂ) : Good a₀ a id := by
  refine ⟨fun ε ε' _ h ↦ absurd (Subsingleton.elim ε ε') h, fun j hj ↦ ?_⟩
  unfold cnt fib B
  have hf : ∀ ℓ : Fin 0 → Bool, #(univ.filter fun ε : Fin 0 → Bool ↦ id ε = ℓ) = 1 := by
    intro ℓ
    rw [card_eq_one]
    refine ⟨ℓ, ?_⟩
    ext ε
    simp only [mem_filter, mem_univ, true_and, id, mem_singleton]
  simp only [hf]
  by_cases hj1 : j ≤ 1
  · rw [if_pos (by omega), show (0 + 1 - j) / 2 = 0 by omega, Nat.choose_zero_right]
    exact Finset.card_le_one_of_subsingleton _
  · rw [if_neg (by omega), nonpos_iff_eq_zero, card_eq_zero, filter_eq_empty_iff]
    intro ℓ _
    omega

section Step

variable {n : ℕ} (a₀ : ℂ) (a : Fin (n + 1) → ℂ) (lab : (Fin n → Bool) → (Fin n → Bool))

/-- The quantity maximized when splitting a class. -/
noncomputable def gval (ε : Fin n → Bool) : ℝ :=
  (ssum a₀ (fun i ↦ a i.castSucc) ε * (starRingEnd ℂ) (a (Fin.last n))).re

/-- A maximizer of `gval` in each nonempty class. -/
noncomputable def mx (ℓ : Fin n → Bool) : Fin n → Bool :=
  if h : (fib lab ℓ).Nonempty then (exists_max_image (fib lab ℓ) (gval a₀ a) h).choose else ℓ

lemma mx_spec {ℓ : Fin n → Bool} (h : (fib lab ℓ).Nonempty) :
    mx a₀ a lab ℓ ∈ fib lab ℓ ∧ ∀ ε ∈ fib lab ℓ, gval a₀ a ε ≤ gval a₀ a (mx a₀ a lab ℓ) := by
  unfold mx
  rw [dif_pos h]
  exact (exists_max_image (fib lab ℓ) (gval a₀ a) h).choose_spec

/-- The new labelling. -/
noncomputable def lab' (ε' : Fin (n + 1) → Bool) : Fin (n + 1) → Bool :=
  Fin.snoc (lab (Fin.init ε'))
    (ε' (Fin.last n) && !decide (Fin.init ε' = mx a₀ a lab (lab (Fin.init ε'))))

lemma sgn_true : (sgn true : ℂ) = 1 := by simp [sgn]

lemma sgn_false : (sgn false : ℂ) = -1 := by simp [sgn]

lemma sep_step (hsep : ∀ ε ε', lab ε = lab ε' → ε ≠ ε' →
      2 ≤ ‖ssum a₀ (fun i ↦ a i.castSucc) ε - ssum a₀ (fun i ↦ a i.castSucc) ε'‖)
    (ha : 1 ≤ ‖a (Fin.last n)‖) :
    ∀ ε₁ ε₂, lab' a₀ a lab ε₁ = lab' a₀ a lab ε₂ → ε₁ ≠ ε₂ →
      2 ≤ ‖ssum a₀ a ε₁ - ssum a₀ a ε₂‖ := by
  intro ε₁ ε₂ h hne
  unfold lab' at h
  rw [Fin.snoc_inj] at h
  obtain ⟨hl, hb⟩ := h
  set x₁ := Fin.init ε₁
  set x₂ := Fin.init ε₂
  set m := mx a₀ a lab (lab x₁) with hm
  have hm2 : mx a₀ a lab (lab x₂) = m := by rw [hm, hl]
  rw [hm2] at hb
  have hne' : ∀ b₁ b₂, ε₁ (Fin.last n) = b₁ → ε₂ (Fin.last n) = b₂ → b₁ = b₂ → x₁ ≠ x₂ := by
    intro b₁ b₂ h1 h2 h12 hx
    apply hne
    have hx' : Fin.init ε₁ = Fin.init ε₂ := hx
    rw [← Fin.snoc_init_self ε₁, ← Fin.snoc_init_self ε₂, h1, h2, h12, hx']
  have hspec := mx_spec a₀ a lab (ℓ := lab x₁) ⟨x₁, by simp [fib]⟩
  have hx2 : x₂ ∈ fib lab (lab x₁) := by simp [fib, hl]
  have hx1 : x₁ ∈ fib lab (lab x₁) := by simp [fib]
  rw [← Fin.snoc_init_self ε₁, ← Fin.snoc_init_self ε₂, ssum_snoc, ssum_snoc]
  set s₁ := ssum a₀ (fun i ↦ a i.castSucc) x₁
  set s₂ := ssum a₀ (fun i ↦ a i.castSucc) x₂
  set a' := a (Fin.last n)
  cases h1 : ε₁ (Fin.last n) <;> cases h2 : ε₂ (Fin.last n) <;> rw [h1, h2] at hb
  · -- both `false`
    rw [sgn_false]
    have := hsep x₁ x₂ hl (hne' false false h1 h2 rfl)
    have e : s₁ + -1 * a' - (s₂ + -1 * a') = s₁ - s₂ := by ring
    rw [e]
    exact this
  · -- `false`, `true`: then `x₂ = m`
    have hx2m : x₂ = m := by
      by_contra hc
      simp [hc] at hb
    rw [sgn_false, sgn_true, norm_sub_rev]
    have hg := hspec.2 x₁ hx1
    rw [← hm, ← hx2m] at hg
    have := two_le_norm (s := s₂) (t := s₁) ha (by
      unfold gval at hg
      rw [sub_mul, Complex.sub_re]
      linarith)
    have e : s₂ + 1 * a' - (s₁ + -1 * a') = s₂ + a' - (s₁ - a') := by ring
    rw [e]
    exact this
  · -- `true`, `false`: then `x₁ = m`
    have hx1m : x₁ = m := by
      by_contra hc
      simp [hc] at hb
    rw [sgn_false, sgn_true]
    have hg := hspec.2 x₂ hx2
    rw [← hm, ← hx1m] at hg
    have := two_le_norm (s := s₁) (t := s₂) ha (by
      unfold gval at hg
      rw [sub_mul, Complex.sub_re]
      linarith)
    have e : s₁ + 1 * a' - (s₂ + -1 * a') = s₁ + a' - (s₂ - a') := by ring
    rw [e]
    exact this
  · -- both `true`
    rw [sgn_true]
    simp only [Bool.true_and, Bool.not_inj_iff, decide_eq_decide] at hb
    have hx : x₁ ≠ x₂ := by
      intro hx
      apply hne
      have hx' : Fin.init ε₁ = Fin.init ε₂ := hx
      rw [← Fin.snoc_init_self ε₁, ← Fin.snoc_init_self ε₂, h1, h2, hx']
    have := hsep x₁ x₂ hl hx
    have e : s₁ + 1 * a' - (s₂ + 1 * a') = s₁ - s₂ := by ring
    rw [e]
    exact this

lemma fib_false (ℓ : Fin n → Bool) :
    #(fib (lab' a₀ a lab) (Fin.snoc ℓ false)) ≤ #(fib lab ℓ) + 1 ∧
      ((fib (lab' a₀ a lab) (Fin.snoc ℓ false)).Nonempty → (fib lab ℓ).Nonempty) := by
  have hsub : fib (lab' a₀ a lab) (Fin.snoc ℓ false) ⊆
      (fib lab ℓ).image (fun x ↦ Fin.snoc x false) ∪ {Fin.snoc (mx a₀ a lab ℓ) true} := by
    intro ε' hε'
    simp only [fib, mem_filter, mem_univ, true_and, lab', Fin.snoc_inj] at hε'
    obtain ⟨hl, hb⟩ := hε'
    rw [← Fin.snoc_init_self ε']
    cases h : ε' (Fin.last n)
    · refine mem_union_left _ (mem_image.2 ⟨Fin.init ε', by simp [fib, hl], ?_⟩)
      rfl
    · rw [h] at hb
      have hm : Fin.init ε' = mx a₀ a lab ℓ := by
        by_contra hc
        rw [hl] at hb
        simp [hc] at hb
      refine mem_union_right _ (mem_singleton.2 ?_)
      rw [hm]
  refine ⟨(card_le_card hsub).trans ((card_union_le _ _).trans ?_), fun ⟨ε', hε'⟩ ↦ ?_⟩
  · rw [card_singleton]
    exact Nat.add_le_add_right card_image_le 1
  · simp only [fib, mem_filter, mem_univ, true_and, lab', Fin.snoc_inj] at hε'
    exact ⟨Fin.init ε', by simp [fib, hε'.1]⟩

lemma fib_true (ℓ : Fin n → Bool) :
    #(fib (lab' a₀ a lab) (Fin.snoc ℓ true)) ≤ #(fib lab ℓ) - 1 := by
  have hsub : fib (lab' a₀ a lab) (Fin.snoc ℓ true) ⊆
      ((fib lab ℓ).erase (mx a₀ a lab ℓ)).image (fun x ↦ Fin.snoc x true) := by
    intro ε' hε'
    simp only [fib, mem_filter, mem_univ, true_and, lab', Fin.snoc_inj] at hε'
    obtain ⟨hl, hb⟩ := hε'
    rw [hl] at hb
    have h1 : ε' (Fin.last n) = true := by
      cases h : ε' (Fin.last n)
      · rw [h] at hb
        simp at hb
      · rfl
    have h2 : Fin.init ε' ≠ mx a₀ a lab ℓ := by
      intro hc
      rw [h1, hc] at hb
      simp at hb
    refine mem_image.2 ⟨Fin.init ε', mem_erase.2 ⟨h2, by simp [fib, hl]⟩, ?_⟩
    rw [← h1, Fin.snoc_init_self]
  refine (card_le_card hsub).trans (card_image_le.trans ?_)
  by_cases hne : (fib lab ℓ).Nonempty
  · rw [card_erase_of_mem (mx_spec a₀ a lab hne).1]
  · rw [not_nonempty_iff_eq_empty] at hne
    simp [hne]

lemma cnt_step {j : ℕ} (hj : 1 ≤ j) :
    cnt (lab' a₀ a lab) j ≤ cnt lab (max (j - 1) 1) + cnt lab (j + 1) := by
  unfold cnt
  rw [← card_disjSum]
  refine card_le_card_of_injOn
    (fun ℓ' ↦ if ℓ' (Fin.last n) then Sum.inr (Fin.init ℓ') else Sum.inl (Fin.init ℓ'))
    (fun ℓ' hℓ' ↦ ?_) (fun ℓ₁ _ ℓ₂ _ h ↦ ?_)
  · replace hℓ' : j ≤ #(fib (lab' a₀ a lab) ℓ') := by simpa using hℓ'
    have hℓ := Fin.snoc_init_self ℓ'
    cases h : ℓ' (Fin.last n)
    · simp only [h, Bool.false_eq_true, ↓reduceIte, Finset.mem_coe, inl_mem_disjSum, mem_filter,
        mem_univ, true_and]
      rw [h] at hℓ
      rw [← hℓ] at hℓ'
      obtain ⟨h1, h2⟩ := fib_false a₀ a lab (Fin.init ℓ')
      have hne : (fib lab (Fin.init ℓ')).Nonempty :=
        h2 (card_pos.1 (lt_of_lt_of_le (by omega) hℓ'))
      have := card_pos.2 hne
      exact max_le (by omega) (by omega)
    · simp only [h, ↓reduceIte, Finset.mem_coe, inr_mem_disjSum, mem_filter, mem_univ, true_and]
      rw [h] at hℓ
      rw [← hℓ] at hℓ'
      have := fib_true a₀ a lab (Fin.init ℓ')
      omega
  · rw [← Fin.snoc_init_self ℓ₁, ← Fin.snoc_init_self ℓ₂]
    cases h1 : ℓ₁ (Fin.last n) <;> cases h2 : ℓ₂ (Fin.last n) <;>
      simp only [h1, h2, Bool.false_eq_true, if_false, if_true, Sum.inl.injEq, Sum.inr.injEq,
        reduceCtorEq] at h <;> rw [h]

end Step

/-- Kleitman's labelling exists for every family of vectors of norm at least `1`. -/
theorem exists_good : ∀ (n : ℕ) (a₀ : ℂ) (a : Fin n → ℂ), (∀ i, 1 ≤ ‖a i‖) →
    ∃ lab, Good a₀ a lab
  | 0, a₀, a, _ => ⟨id, good_zero a₀ a⟩
  | n + 1, a₀, a, ha => by
    obtain ⟨lab, hsep, hcnt⟩ := exists_good n a₀ (fun i ↦ a i.castSucc) fun i ↦ ha _
    refine ⟨lab' a₀ a lab, sep_step a₀ a lab hsep (ha _), fun j hj ↦ ?_⟩
    refine (cnt_step a₀ a lab hj).trans ((add_le_add (hcnt _ (le_max_right _ _))
      (hcnt _ (by omega))).trans (B_step n j hj))

theorem scottish_book_179 : type_of% ScottishBook179.scottish_book_179 := by
  intro n a₀ a ha
  obtain ⟨lab, hsep, hcnt⟩ := exists_good n a₀ a ha
  have hB : B n 1 = n.choose (n / 2) := by
    unfold B
    rw [if_pos (by omega), show n + 1 - 1 = n by omega]
  refine le_trans ?_ ((hcnt 1 le_rfl).trans hB.le)
  unfold cnt
  refine card_le_card_of_injOn lab (fun ε hε ↦ ?_) (fun ε₁ hε₁ ε₂ hε₂ h ↦ ?_)
  · simp only [Finset.mem_coe, mem_filter, mem_univ, true_and]
    exact card_pos.2 ⟨ε, by simp [fib]⟩
  · by_contra hne
    have h2 := hsep ε₁ ε₂ h hne
    simp only [Finset.mem_coe, mem_filter, mem_univ, true_and] at hε₁ hε₂
    have h3 : ‖ssum a₀ a ε₁ - ssum a₀ a ε₂‖ < 2 :=
      (norm_sub_le _ _).trans_lt (by unfold ssum; linarith)
    linarith

end Funktor.ScottishBook179Complex
