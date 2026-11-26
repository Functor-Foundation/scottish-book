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

public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Sylvester–Hadamard matrices and the bilinear form of a Hadamard matrix

The Sylvester–Hadamard matrix of order `2 ^ q` is indexed by `(ZMod 2) ^ q`, with entries
`(-1) ^ ⟨a, b⟩`, where `⟨a, b⟩ = ∑ i, a i * b i` in `ZMod 2`. It is the `q`-fold Kronecker power
of `!![1, 1; 1, -1]`, written with an explicit formula.

For a Hadamard matrix `A` of order `n` over an ordered commutative ring with trivial star,
`‖A y‖² = n ‖y‖²`, hence `(x ⬝ᵥ A *ᵥ y) ^ 2 ≤ n (x ⬝ᵥ x) (y ⬝ᵥ y)`. For `±1`-vectors of length
`n = 2 ^ q` this gives `|x ⬝ᵥ A *ᵥ y| ≤ n ^ (3/2)`, far less than the `n ^ 2` terms of the sum: the
standard way to see that a system of products is not a Sidon system.

## Main declarations

* `Matrix.sylvester q R`: the Sylvester–Hadamard matrix.
* `Matrix.sylvester_apply_mul_sylvester_apply`: `S a c * S c b = S (a + b) c`.
* `Matrix.sum_sylvester_apply`: a row sum of `S` is `2 ^ q` for the row of `0`, and `0` otherwise.
* `Matrix.sylvester_mul_self`: `sylvester q R * sylvester q R = 2 ^ q • 1`.
* `Matrix.isHadamard_sylvester`: it is a Hadamard matrix.
* `Matrix.IsHadamard.mulVec_dotProduct_mulVec`: `A *ᵥ y ⬝ᵥ A *ᵥ y = n * (y ⬝ᵥ y)`.
* `Matrix.IsHadamard.dotProduct_mulVec_sq_le`: `(x ⬝ᵥ A *ᵥ y) ^ 2 ≤ n * (x ⬝ᵥ x) * (y ⬝ᵥ y)`.
-/

@[expose] public section

open Finset

namespace ZMod

variable {R : Type*} [CommRing R]

/-- `x ↦ (-1) ^ x.val` turns addition in `ZMod 2` into multiplication. -/
theorem neg_one_pow_val_add_two (x y : ZMod 2) :
    (-1 : R) ^ (x + y).val = (-1) ^ x.val * (-1) ^ y.val := by
  rw [ZMod.val_add, ← neg_one_pow_eq_pow_mod_two, pow_add]

theorem neg_one_pow_val_sum_two {ι : Type*} (s : Finset ι) (f : ι → ZMod 2) :
    (-1 : R) ^ (∑ i ∈ s, f i).val = ∏ i ∈ s, (-1 : R) ^ (f i).val := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert j s hj ih => rw [sum_insert hj, prod_insert hj, neg_one_pow_val_add_two, ih]

end ZMod

namespace Matrix

variable {q : ℕ} {R : Type*}

/-- The Sylvester–Hadamard matrix of order `2 ^ q`: the entry at `(a, b)` is `(-1) ^ ⟨a, b⟩`. -/
def sylvester (q : ℕ) (R : Type*) [Ring R] :
    Matrix (Fin q → ZMod 2) (Fin q → ZMod 2) R :=
  of fun a b ↦ (-1) ^ (a ⬝ᵥ b).val

section Ring

variable [Ring R]

@[simp]
theorem sylvester_apply (a b : Fin q → ZMod 2) :
    sylvester q R a b = (-1) ^ (a ⬝ᵥ b).val :=
  rfl

theorem sylvester_apply_mul_self (a b : Fin q → ZMod 2) :
    sylvester q R a b * sylvester q R a b = 1 := by
  rw [sylvester_apply, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow]

@[simp]
theorem transpose_sylvester : (sylvester q R)ᵀ = sylvester q R := by
  ext a b
  simp [dotProduct_comm]

end Ring

theorem abs_sylvester_apply [Ring R] [LinearOrder R] [IsOrderedRing R]
    (a b : Fin q → ZMod 2) : |sylvester q R a b| = 1 := by
  simp

theorem card_zmod_two_pow (q : ℕ) : Fintype.card (Fin q → ZMod 2) = 2 ^ q := by
  simp

section CommRing

variable [CommRing R]

private theorem sum_neg_one_pow_val_mul (d : ZMod 2) :
    ∑ k : ZMod 2, (-1 : R) ^ (d * k).val = if d = 0 then 2 else 0 := by
  have huniv : (Finset.univ : Finset (ZMod 2)) = {0, 1} := by decide
  rw [huniv, Finset.sum_pair (by decide)]
  obtain rfl | rfl : d = 0 ∨ d = 1 := by
    fin_cases d
    · exact Or.inl rfl
    · exact Or.inr rfl
  · simp only [zero_mul, ZMod.val_zero, pow_zero]
    exact one_add_one_eq_two
  · simp [ZMod.val_one]

/-- The product of two entries of `sylvester q R` through a common index `c` is an entry of the
row indexed by `a + b`. -/
theorem sylvester_apply_mul_sylvester_apply (a b c : Fin q → ZMod 2) :
    sylvester q R a c * sylvester q R c b = sylvester q R (a + b) c := by
  rw [sylvester_apply, sylvester_apply, sylvester_apply, ← ZMod.neg_one_pow_val_add_two,
    dotProduct_comm c b, add_dotProduct]

/-- **Orthogonality of characters of `(ZMod 2) ^ q`**: a row of `sylvester q R` sums to `2 ^ q`
if it is the row of `0`, and to `0` otherwise. -/
theorem sum_sylvester_apply (d : Fin q → ZMod 2) :
    ∑ c, sylvester q R d c = if d = 0 then 2 ^ q else 0 := by
  have h : ∀ c : Fin q → ZMod 2, sylvester q R d c = ∏ i, (-1 : R) ^ (d i * c i).val :=
    fun c ↦ by rw [sylvester_apply, dotProduct, ZMod.neg_one_pow_val_sum_two]
  simp_rw [h]
  rw [← Fintype.prod_sum (fun i k ↦ (-1 : R) ^ (d i * k).val)]
  simp_rw [sum_neg_one_pow_val_mul]
  split_ifs with hd
  · simp [hd]
  · obtain ⟨i, hi⟩ : ∃ i, d i ≠ 0 := by
      by_contra h
      push Not at h
      exact hd (funext h)
    exact Finset.prod_eq_zero (Finset.mem_univ i) (if_neg hi)

/-- The rows of `sylvester q R` are orthogonal. -/
theorem sylvester_mul_self :
    sylvester q R * sylvester q R = (2 ^ q : R) • (1 : Matrix _ _ R) := by
  ext a b
  rw [mul_apply]
  simp_rw [sylvester_apply_mul_sylvester_apply]
  rw [sum_sylvester_apply]
  by_cases hab : a = b
  · subst hab
    simp [show a + a = 0 from funext fun i ↦ CharTwo.add_self_eq_zero (a i)]
  · have h : a + b ≠ 0 := fun h ↦ hab (by
      rw [add_eq_zero_iff_eq_neg] at h
      exact h.trans (funext fun i ↦ ZMod.neg_eq_self_mod_two (b i)))
    simp [hab, h]

/-- The Sylvester–Hadamard matrix is a Hadamard matrix. -/
theorem isHadamard_sylvester [StarRing R] [TrivialStar R] : (sylvester q R).IsHadamard := by
  have hT : (sylvester q R)ᴴ = sylvester q R := by
    rw [conjTranspose_eq_transpose_of_trivial, transpose_sylvester]
  have hmul : sylvester q R * sylvester q R =
      (Fintype.card (Fin q → ZMod 2) : R) • (1 : Matrix _ _ R) := by
    rw [sylvester_mul_self, card_zmod_two_pow, Nat.cast_pow, Nat.cast_ofNat]
  refine ⟨fun a b ↦ ?_, by rw [hT, hmul], by rw [hT, hmul]⟩
  rw [Unitary.mem_iff_star_mul_self, star_trivial, sylvester_apply_mul_self]

end CommRing

namespace IsHadamard

variable {n : Type*} [Fintype n] [DecidableEq n]

/-- A Hadamard matrix of order `n` (with trivial star) multiplies squared lengths by `n`. -/
theorem mulVec_dotProduct_mulVec [CommRing R] [StarRing R] [TrivialStar R] {A : Matrix n n R}
    (hA : A.IsHadamard) (y : n → R) :
    A *ᵥ y ⬝ᵥ A *ᵥ y = Fintype.card n * (y ⬝ᵥ y) := by
  rw [dotProduct_mulVec, ← mulVec_transpose, mulVec_mulVec,
    ← conjTranspose_eq_transpose_of_trivial, hA.conjTranspose_mul, smul_mulVec, one_mulVec,
    smul_dotProduct, smul_eq_mul]

/-- **The bilinear form of a Hadamard matrix**: `(x ⬝ᵥ A *ᵥ y) ^ 2 ≤ n (x ⬝ᵥ x) (y ⬝ᵥ y)`. -/
theorem dotProduct_mulVec_sq_le [CommRing R] [LinearOrder R] [IsStrictOrderedRing R] [StarRing R]
    [TrivialStar R] {A : Matrix n n R} (hA : A.IsHadamard) (x y : n → R) :
    (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ Fintype.card n * (x ⬝ᵥ x) * (y ⬝ᵥ y) := by
  have hcs := Finset.sum_mul_sq_le_sq_mul_sq Finset.univ x (A *ᵥ y)
  have e : ∀ z : n → R, ∑ i, z i ^ 2 = z ⬝ᵥ z := fun z ↦ by simp [dotProduct, sq]
  rw [e, e, hA.mulVec_dotProduct_mulVec] at hcs
  calc (x ⬝ᵥ A *ᵥ y) ^ 2 ≤ (x ⬝ᵥ x) * (Fintype.card n * (y ⬝ᵥ y)) := hcs
    _ = _ := by ring

end IsHadamard

end Matrix
