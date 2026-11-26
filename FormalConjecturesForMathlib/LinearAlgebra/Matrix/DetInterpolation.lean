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

public import Mathlib.LinearAlgebra.Lagrange
public import Mathlib.LinearAlgebra.Matrix.Polynomial

/-!
# Lagrange weights for `t ↦ det (1 + t • A)`

Draft for Mathlib (plan: `Funktor/MathlibReady/PLAN.md`, PR 1). Intended location:
`Mathlib/LinearAlgebra/Matrix/Polynomial.lean` or a new file next to it.

For an `n × n` matrix `A` over a field, `t ↦ det (1 + t • A)` is a polynomial of degree at most
`n`. Hence for `n + 1` distinct nodes `t₀, …, tₙ` there are weights `w`, depending only on the
nodes, with `det (1 + A) = ∑ⱼ wⱼ det (1 + tⱼ • A)` for **every** `A`. This is used in the
Milnor–Rogers style proof of the Brouwer fixed point theorem.
-/

@[expose] public section

open Polynomial

namespace Matrix

variable {n K : Type*} [Fintype n] [DecidableEq n]

/-- `det (1 + t • A)` is the evaluation at `t` of the polynomial `det (X • A + 1)`. -/
theorem det_one_add_smul_eq_eval [CommRing K] (A : Matrix n n K) (t : K) :
    (1 + t • A).det = (det ((X : K[X]) • A.map C + (1 : Matrix n n K).map C)).eval t := by
  rw [← coe_evalRingHom, RingHom.map_det]
  congr 1
  ext i j
  by_cases h : i = j <;> simp [h] <;> ring

/-- Lagrange weights for `t ↦ det (1 + t • A)`, uniform in `A`: any `m + 1` distinct nodes with
`m ≥ card n` will do. -/
theorem exists_det_one_add_eq_sum_of_le [Field K] {m : ℕ} (hm : Fintype.card n ≤ m)
    (t : Fin (m + 1) → K) (ht : Function.Injective t) :
    ∃ w : Fin (m + 1) → K, ∀ A : Matrix n n K, (1 + A).det = ∑ j, w j * (1 + t j • A).det := by
  refine ⟨fun j ↦ (Lagrange.basis Finset.univ t j).eval 1, fun A ↦ ?_⟩
  set p := det ((X : K[X]) • A.map C + (1 : Matrix n n K).map C)
  have hdeg : p.degree < (Finset.univ : Finset (Fin (m + 1))).card := by
    have h := natDegree_det_X_add_C_le A (1 : Matrix n n K)
    rw [Finset.card_univ, Fintype.card_fin]
    exact (degree_le_natDegree).trans_lt (by exact_mod_cast Nat.lt_succ_of_le (h.trans hm))
  have h1 := congrArg (eval 1) (Lagrange.eq_interpolate (s := Finset.univ) (v := t)
    ht.injOn hdeg)
  rw [Lagrange.interpolate_apply, eval_finsetSum] at h1
  rw [show (1 + A).det = p.eval 1 by rw [← det_one_add_smul_eq_eval, one_smul], h1]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [eval_mul, eval_C, ← det_one_add_smul_eq_eval, mul_comm]

/-- Lagrange weights for `t ↦ det (1 + t • A)` with `card n + 1` nodes. -/
theorem exists_det_one_add_eq_sum [Field K] (t : Fin (Fintype.card n + 1) → K)
    (ht : Function.Injective t) :
    ∃ w : Fin (Fintype.card n + 1) → K, ∀ A : Matrix n n K,
      (1 + A).det = ∑ j, w j * (1 + t j • A).det :=
  exists_det_one_add_eq_sum_of_le le_rfl t ht

end Matrix
