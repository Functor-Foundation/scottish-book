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

public import FormalConjecturesUtil

/-!
# Scottish Book entry 148 (Auerbach; theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 148, pp. 246–249,
  second-edition commentary by J. M. Rojas.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 148 (undated; it
  stands between entries dated September and November 1936).

Auerbach states a criterion for when the real zero set of a polynomial cuts Euclidean space: all
irreducible real factors must be of constant sign. The reading of "does not cut" (the complement of
the zero set is nonempty and path-connected) is the commentary's.
-/

@[expose] public section

open MvPolynomial

namespace ScottishBook148

/-- Every irreducible factor of `P` is everywhere nonnegative or everywhere nonpositive. -/
def FactorsSemidefinite {n : ℕ} (P : MvPolynomial (Fin n) ℝ) : Prop :=
  ∀ Q : MvPolynomial (Fin n) ℝ, Irreducible Q → Q ∣ P →
    (∀ x, 0 ≤ eval x Q) ∨ (∀ x, eval x Q ≤ 0)

/--
Theorem (Auerbach, 1936): the zero set of a real polynomial `P(x₁, …, xₙ)` does not cut Euclidean
space if and only if all irreducible real factors of `P` are always nonnegative or always
nonpositive.

"Does not cut" is read as: the complement of the zero set is connected (for open subsets of
`ℝⁿ` this is the same as path-connected, the commentary's reading). `P ≠ 0` is assumed (for
`P = 0` the complement is empty). One route to sufficiency: the zero set of an irreducible
polynomial that does not change sign has codimension at least two (Bochnak–Coste–Roy, *Real
Algebraic Geometry*, Thm. 4.5.1); the commentary instead reduces to `n = 2`. The necessity
direction is `variants.necessary`.
-/
@[category research solved, AMS 14]
theorem scottish_book_148 (n : ℕ) (P : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0) :
    IsConnected {x : Fin n → ℝ | eval x P ≠ 0} ↔ FactorsSemidefinite P := by
  sorry

/-- Necessity: if an irreducible factor of `P` takes both signs, the zero set of `P` cuts the
space. Irreducibility of `Q` is kept to match the entry; the proof does not use it. -/
@[category research solved, AMS 14]
theorem scottish_book_148.variants.necessary (n : ℕ) (P Q : MvPolynomial (Fin n) ℝ) (hP : P ≠ 0)
    (hQ : Irreducible Q) (hQP : Q ∣ P) (hpos : ∃ x, 0 < eval x Q) (hneg : ∃ x, eval x Q < 0) :
    ¬ IsPreconnected {x : Fin n → ℝ | eval x P ≠ 0} := by
  sorry

/-- The plane case `n = 2` of the criterion. Its sufficiency half is Lemma 1 of the second-edition
commentary (Mauldin (ed.), 2015, pp. 247–248): there the zero set of an irreducible polynomial of
constant sign in two variables is shown to be finite, and the general case is reduced to this one
by irreducible plane sections. -/
@[category research solved, AMS 14]
theorem scottish_book_148.variants.plane (P : MvPolynomial (Fin 2) ℝ) (hP : P ≠ 0) :
    IsConnected {x : Fin 2 → ℝ | eval x P ≠ 0} ↔ FactorsSemidefinite P := by
  sorry

end ScottishBook148
