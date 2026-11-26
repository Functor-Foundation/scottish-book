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
# Scottish Book Problem 179: the real Littlewood–Offord bound (Erdős)

Proof of `ScottishBook179.scottish_book_179.variants.real`. Let `A(ε)` be the set of indices where
the sign `εᵢ` agrees with the sign of `aᵢ`; `ε ↦ A(ε)` is injective and the signed sum equals
`a₀ + Σ_{i ∈ A} |aᵢ| - Σ_{i ∉ A} |aᵢ|`. If `A(ε₁) ⊊ A(ε₂)` the sums differ by at least `2`, so the
sets `A(ε)` with sum in `(-1, 1)` form an antichain, and Sperner's theorem bounds their number.
The variant `sharp` shows that the bound is attained when all `aᵢ = 1`.
-/

open ScottishBook179 Finset

namespace Funktor.ScottishBook179

/-- Scottish Book Problem 179, real case (Erdős 1945): at most `C(n, ⌊n/2⌋)` of the `2ⁿ` signed sums
lie in `(-1, 1)` when all `|aᵢ| ≥ 1`. -/
theorem scottish_book_179.variants.real (n : ℕ) (a₀ : ℝ) (a : Fin n → ℝ) (ha : ∀ i, 1 ≤ |a i|) :
    #{ε : Fin n → Bool | |a₀ + ∑ i, (sgn (ε i) : ℝ) * a i| < 1} ≤ n.choose (n / 2) := by
  classical
  set σ : Fin n → Bool := fun i ↦ decide (0 ≤ a i)
  set A : (Fin n → Bool) → Finset (Fin n) := fun ε ↦ univ.filter (fun i ↦ ε i = σ i) with hA
  have hmem : ∀ ε i, i ∈ A ε ↔ ε i = σ i := fun ε i ↦ by simp [hA]
  have hterm : ∀ ε i, (sgn (ε i) : ℝ) * a i = if i ∈ A ε then |a i| else -|a i| := by
    intro ε i
    have key : ∀ (x : Bool) (v : ℝ), (sgn x : ℝ) * v =
        if x = decide (0 ≤ v) then |v| else -|v| := by
      intro x v
      rcases le_or_gt 0 v with h | h
      · cases x <;> simp [sgn, h, abs_of_nonneg h]
      · cases x <;> simp [sgn, not_le.2 h, abs_of_neg h]
    rw [key]
    by_cases hm : i ∈ A ε
    · rw [if_pos hm, if_pos ((hmem ε i).1 hm)]
    · rw [if_neg hm, if_neg (fun h ↦ hm ((hmem ε i).2 h))]
  have hinj : Function.Injective A := by
    intro ε₁ ε₂ h
    funext i
    have h' : ε₁ i = σ i ↔ ε₂ i = σ i := by rw [← hmem, ← hmem, h]
    have key : ∀ x y s : Bool, (x = s ↔ y = s) → x = y := by decide
    exact key _ _ _ h'
  set F := univ.filter (fun ε : Fin n → Bool ↦ |a₀ + ∑ i, (sgn (ε i) : ℝ) * a i| < 1) with hF
  have e : ∀ ε, a₀ + ∑ i, (sgn (ε i) : ℝ) * a i =
      a₀ + ∑ i, (if i ∈ A ε then |a i| else -|a i|) := fun ε ↦ by simp_rw [hterm]
  have hanti : IsAntichain (· ⊆ ·) (SetLike.coe (F.image A)) := by
    intro s hs t ht hst hsub
    obtain ⟨ε₁, h₁, rfl⟩ := mem_image.1 hs
    obtain ⟨ε₂, h₂, rfl⟩ := mem_image.1 ht
    obtain ⟨j, hj2, hj1⟩ := exists_of_ssubset (ssubset_of_subset_of_ne hsub hst)
    have hnn : ∀ i ∈ (univ : Finset (Fin n)), 0 ≤ (if i ∈ A ε₂ then |a i| else -|a i|) -
        (if i ∈ A ε₁ then |a i| else -|a i|) := by
      intro i _
      by_cases h2 : i ∈ A ε₂ <;> by_cases h1 : i ∈ A ε₁
      · simp [h1, h2]
      · simp only [h1, h2, if_true, if_false]; linarith [abs_nonneg (a i)]
      · exact absurd (hsub h1) h2
      · simp [h1, h2]
    have hd : 2 ≤ (a₀ + ∑ i, (if i ∈ A ε₂ then |a i| else -|a i|)) -
        (a₀ + ∑ i, (if i ∈ A ε₁ then |a i| else -|a i|)) := by
      rw [add_sub_add_left_eq_sub, ← sum_sub_distrib]
      calc (2 : ℝ) ≤ (if j ∈ A ε₂ then |a j| else -|a j|) -
            (if j ∈ A ε₁ then |a j| else -|a j|) := by
            simp only [hj2, hj1, if_true, if_false]; linarith [ha j]
        _ ≤ _ := single_le_sum hnn (mem_univ j)
    simp only [hF, mem_filter, mem_univ, true_and, e] at h₁ h₂
    have := abs_lt.1 h₁
    have := abs_lt.1 h₂
    linarith
  have hs := hanti.sperner
  rw [card_image_of_injective _ hinj, Fintype.card_fin] at hs
  exact hs

/-- The sum of `n` signs is `2 t - n`, where `t` is the number of plus signs. -/
theorem sum_sgn {n : ℕ} (ε : Fin n → Bool) :
    ∑ i, (sgn (ε i) : ℝ) = 2 * #{i | ε i = true} - n := by
  have h1 : ∀ i, (sgn (ε i) : ℝ) = if ε i = true then 1 else -1 := fun i ↦ by
    cases ε i <;> simp [sgn]
  simp_rw [h1]
  rw [sum_ite, sum_const, sum_const, nsmul_eq_mul, nsmul_eq_mul]
  have h2 := card_filter_add_card_filter_not (s := (univ : Finset (Fin n)))
    (fun i ↦ ε i = true)
  rw [card_univ, Fintype.card_fin] at h2
  have h3 : ((#{i | ¬ε i = true} : ℕ) : ℝ) = n - #{i | ε i = true} := by
    have := congrArg (Nat.cast (R := ℝ)) h2
    push_cast at this; linarith
  rw [h3]; ring

/-- Sharpness: all `aᵢ = 1` and `a₀ = n mod 2` give exactly `C(n, ⌊n/2⌋)` sums in `(-1, 1)`. -/
theorem scottish_book_179.variants.sharp (n : ℕ) :
    #{ε : Fin n → Bool | |((n % 2 : ℕ) : ℝ) + ∑ i, (sgn (ε i) : ℝ)| < 1} = n.choose (n / 2) := by
  have key : ∀ ε : Fin n → Bool,
      |((n % 2 : ℕ) : ℝ) + ∑ i, (sgn (ε i) : ℝ)| < 1 ↔ #{i | ε i = true} = n / 2 := by
    intro ε
    rw [sum_sgn]
    set m := n / 2
    have hn : (n : ℝ) = 2 * (m : ℝ) + ((n % 2 : ℕ) : ℝ) := by
      exact_mod_cast (Nat.div_add_mod n 2).symm
    rw [hn]
    set t := #{i | ε i = true}
    have e : ((n % 2 : ℕ) : ℝ) + (2 * (t : ℝ) - (2 * (m : ℝ) + ((n % 2 : ℕ) : ℝ))) =
        2 * (((t : ℤ) - m : ℤ) : ℝ) := by push_cast; ring
    rw [e]
    constructor
    · intro h
      have h' : |(((t : ℤ) - m : ℤ) : ℝ)| < 1 := by
        rw [abs_mul, abs_two] at h; linarith [abs_nonneg ((((t : ℤ) - m : ℤ) : ℝ))]
      have : |((t : ℤ) - m)| < 1 := by exact_mod_cast h'
      have : (t : ℤ) - m = 0 := Int.abs_lt_one_iff.mp this
      omega
    · intro h; rw [h]; simp
  rw [filter_congr (fun ε _ ↦ key ε)]
  have hc : n.choose (n / 2) = #(powersetCard (n / 2) (univ : Finset (Fin n))) := by simp
  rw [hc]
  refine card_nbij' (fun ε ↦ ({i | ε i = true} : Finset (Fin n))) (fun s i ↦ decide (i ∈ s))
    ?_ ?_ ?_ ?_
  · intro ε hε
    simp only [coe_filter, mem_univ, true_and, Set.mem_ofPred_eq] at hε
    simp [mem_powersetCard, hε]
  · intro s hs
    rw [mem_coe, mem_powersetCard] at hs
    simp [hs.2]
  · intro ε _; funext i; simp
  · intro s _; ext i; simp

end Funktor.ScottishBook179
