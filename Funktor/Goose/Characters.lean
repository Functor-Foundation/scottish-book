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
import Mathlib

/-!
# Characters of `ZMod 3 × (ZMod 2)ⁿ` (step D1 of `Funktor/Goose/PLAN.md`)

Davie's construction uses finite abelian groups of order `3 · 2ⁿ`. We take
`G n = ZMod 3 × (Fin n → ZMod 2)` and the symmetric pairing
`pair x u = ω^{x₁ u₁} · ∏ᵢ (-1)^{x₂ᵢ u₂ᵢ}` built from the standard additive characters of
`ZMod 3` and `ZMod 2`. Every character of `G n` is `pair x` for a unique `x`, so the characters
are indexed by `G n` itself. We prove the facts used later: unit norm, multiplicativity,
conjugation, and orthogonality.
-/

namespace Funktor.Goose

open Finset ComplexConjugate

/-- Index set of the vectors at level `n` (`2ⁿ` elements). -/
abbrev V (n : ℕ) := Fin n → ZMod 2

/-- Davie's group at level `n` (`3 · 2ⁿ` elements). -/
abbrev G (n : ℕ) := ZMod 3 × V n

/-- The standard additive character of `ZMod 3` (`j ↦ exp(2πij/3)`). -/
noncomputable def e3 : AddChar (ZMod 3) ℂ := ZMod.stdAddChar

/-- The standard additive character of `ZMod 2` (`j ↦ (-1)^j`). -/
noncomputable def e2 : AddChar (ZMod 2) ℂ := ZMod.stdAddChar

/-- The symmetric pairing of `G n` with itself. -/
noncomputable def pair {n : ℕ} (x u : G n) : ℂ := e3 (x.1 * u.1) * ∏ i, e2 (x.2 i * u.2 i)

lemma card_G (n : ℕ) : Fintype.card (G n) = 3 * 2 ^ n := by
  simp [G, V, Fintype.card_prod, ZMod.card]

lemma norm_stdAddChar {N : ℕ} [NeZero N] (j : ZMod N) : ‖(ZMod.stdAddChar j : ℂ)‖ = 1 := by
  rw [ZMod.stdAddChar_apply]; exact Circle.norm_coe _

lemma stdAddChar_neg {N : ℕ} [NeZero N] (j : ZMod N) :
    (ZMod.stdAddChar (-j) : ℂ) = conj (ZMod.stdAddChar j) := by
  rw [AddChar.map_neg_eq_inv, Complex.inv_eq_conj (norm_stdAddChar j)]

lemma norm_pair {n : ℕ} (x u : G n) : ‖pair x u‖ = 1 := by
  simp [pair, e3, e2, norm_prod]

lemma pair_comm {n : ℕ} (x u : G n) : pair x u = pair u x := by
  unfold pair
  rw [mul_comm x.1 u.1]
  congr 1
  exact Finset.prod_congr rfl fun i _ ↦ by rw [mul_comm]

lemma pair_add_left {n : ℕ} (x y u : G n) : pair (x + y) u = pair x u * pair y u := by
  unfold pair
  simp only [Prod.fst_add, Prod.snd_add, Pi.add_apply, add_mul, AddChar.map_add_eq_mul,
    Finset.prod_mul_distrib]
  ring

lemma pair_zero_left {n : ℕ} (u : G n) : pair 0 u = 1 := by
  simp [pair]

lemma pair_neg_left {n : ℕ} (x u : G n) : pair (-x) u = conj (pair x u) := by
  unfold pair e3 e2
  simp only [Prod.fst_neg, Prod.snd_neg, Pi.neg_apply, neg_mul, stdAddChar_neg, map_mul,
    map_prod]

lemma pair_sub_left {n : ℕ} (x y u : G n) : pair (x - y) u = pair x u * conj (pair y u) := by
  rw [sub_eq_add_neg, pair_add_left, pair_neg_left]

lemma sum_e3 (b : ZMod 3) : ∑ t : ZMod 3, e3 (b * t) = if b = 0 then 3 else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod 3) ℂ)) b
    (ZMod.isPrimitive_stdAddChar 3)
  simp only [ZMod.card] at this
  simp_rw [e3, mul_comm b]
  rw [this]; push_cast; rfl

lemma sum_e2 (b : ZMod 2) : ∑ t : ZMod 2, e2 (b * t) = if b = 0 then 2 else 0 := by
  have := AddChar.sum_mulShift (ψ := (ZMod.stdAddChar : AddChar (ZMod 2) ℂ)) b
    (ZMod.isPrimitive_stdAddChar 2)
  simp only [ZMod.card] at this
  simp_rw [e2, mul_comm b]
  rw [this]; push_cast; rfl

lemma sum_prod_e2 {n : ℕ} (S : V n) :
    ∑ h : V n, ∏ i, e2 (S i * h i) = if S = 0 then (2 : ℂ) ^ n else 0 := by
  classical
  rw [← Fintype.prod_sum (fun i t ↦ e2 (S i * t))]
  simp_rw [sum_e2]
  split_ifs with hS
  · simp [hS]
  · obtain ⟨i, hi⟩ : ∃ i, S i ≠ 0 := by
      by_contra h; push Not at h; exact hS (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (by simp [hi])

/-- Orthogonality: the sum of a nontrivial character vanishes. -/
lemma sum_pair {n : ℕ} (x : G n) :
    ∑ u : G n, pair x u = if x = 0 then (3 * 2 ^ n : ℂ) else 0 := by
  unfold pair
  rw [Fintype.sum_prod_type]
  simp_rw [← Finset.mul_sum]
  rw [← Finset.sum_mul, sum_e3, sum_prod_e2]
  by_cases h1 : x.1 = 0 <;> by_cases h2 : x.2 = 0 <;> simp [h1, h2, Prod.ext_iff]

/-- Orthogonality of characters. -/
lemma sum_pair_mul_conj {n : ℕ} (x y : G n) :
    ∑ u : G n, pair x u * conj (pair y u) = if x = y then (3 * 2 ^ n : ℂ) else 0 := by
  simp_rw [← pair_sub_left, sum_pair, sub_eq_zero]

end Funktor.Goose
