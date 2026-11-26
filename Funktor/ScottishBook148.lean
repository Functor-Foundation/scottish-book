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
import FormalConjectures.ScottishBook.«148»
import FormalConjecturesForMathlib.Algebra.Polynomial.BivariateRealZeros

/-!
# Scottish Book entry 148: necessity, and the plane case

Proof of `ScottishBook148.scottish_book_148.variants.necessary`. The zero set of a nonzero real
polynomial has empty interior (a polynomial vanishing on a box with infinite sides is zero,
`MvPolynomial.funext_set`). If a factor `Q` of `P` takes both signs, the sets
`{Q > 0}` and `{Q < 0}` are disjoint, open, cover `{P ≠ 0}`, and both meet it.

The plane case `scottish_book_148.variants.plane` adds sufficiency for `n = 2`, from the library
module `FormalConjecturesForMathlib.Algebra.Polynomial.BivariateRealZeros`.
-/

open ScottishBook148

namespace Funktor.ScottishBook148

open MvPolynomial Metric Set

/-- A nonzero real polynomial does not vanish on any ball: a ball in the sup metric is a box with
infinite sides, and a polynomial vanishing on such a box is zero (`MvPolynomial.funext_set`). -/
lemma exists_ne_zero_mem_ball {n : ℕ} {P : MvPolynomial (Fin n) ℝ} (hP : P ≠ 0) (x : Fin n → ℝ)
    {ε : ℝ} (hε : 0 < ε) : ∃ y ∈ ball x ε, eval y P ≠ 0 := by
  by_contra! h
  refine hP (funext_set (fun i ↦ ball (x i) ε) (fun i ↦ ?_) fun y hy ↦ ?_)
  · rw [Real.ball_eq_Ioo]
    exact Ioo_infinite (by linarith)
  · rw [map_zero]
    exact h y (by rwa [ball_pi x hε])

/-- Scottish Book entry 148, necessity. -/
theorem scottish_book_148_necessary (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0)
    (_hQ : Irreducible Q) (hQP : Q ∣ P) (hpos : ∃ x, 0 < eval x Q) (hneg : ∃ x, eval x Q < 0) :
    ¬ IsPreconnected {x : Fin n → ℝ | eval x P ≠ 0} := by
  intro hconn
  have hcont := MvPolynomial.continuous_eval Q
  set U := {x : Fin n → ℝ | 0 < eval x Q}
  set V := {x : Fin n → ℝ | eval x Q < 0}
  have hU : IsOpen U := isOpen_lt continuous_const hcont
  have hV : IsOpen V := isOpen_lt hcont continuous_const
  obtain ⟨R, rfl⟩ := hQP
  have hcover : {x : Fin n → ℝ | eval x (Q * R) ≠ 0} ⊆ U ∪ V := by
    intro x hx
    simp only [mem_ofPred_eq, map_mul] at hx
    rcases lt_or_gt_of_ne (left_ne_zero_of_mul hx) with h | h
    · exact Or.inr h
    · exact Or.inl h
  have hmeet : ∀ W : Set (Fin n → ℝ), IsOpen W → W.Nonempty →
      ({x : Fin n → ℝ | eval x (Q * R) ≠ 0} ∩ W).Nonempty := by
    rintro W hW ⟨w, hw⟩
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hW w hw
    obtain ⟨y, hy, hy0⟩ := exists_ne_zero_mem_ball hP w hε
    exact ⟨y, hy0, hball hy⟩
  obtain ⟨z, -, hzU, hzV⟩ := hconn U V hU hV hcover (hmeet U hU hpos) (hmeet V hV hneg)
  exact lt_irrefl _ ((show eval z Q < 0 from hzV).trans (show 0 < eval z Q from hzU))

/-- Scottish Book entry 148 in the plane. Sufficiency: the zero set of `P` is finite
(`MvPolynomial.finite_setOf_eval_eq_zero_of_semidefinite`), and the complement of a countable set
in `ℝ²` is path-connected. Necessity: `scottish_book_148_necessary`. -/
theorem scottish_book_148_plane (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    IsConnected {x : Fin 2 → ℝ | eval x P ≠ 0} ↔ FactorsSemidefinite P := by
  refine ⟨fun hconn Q hQ hQP ↦ ?_, fun h ↦
    (isPathConnected_setOf_eval_ne_zero_of_semidefinite hP h).isConnected⟩
  by_contra! hsign
  obtain ⟨⟨x, hx⟩, ⟨y, hy⟩⟩ := hsign
  exact scottish_book_148_necessary 2 P Q hP hQ hQP ⟨y, hy⟩ ⟨x, hx⟩ hconn.isPreconnected

end Funktor.ScottishBook148
