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
import FormalConjectures.ScottishBook.«36»
import FormalConjecturesForMathlib.Topology.FixedPoint.BrouwerConvex
import FormalConjecturesForMathlib.Topology.FixedPoint.Kakutani

/-!
# Scottish Book Problem 36: a retraction of the Hilbert ball onto its sphere

Proof of `ScottishBook36.scottish_book_36` (positive answer, by Kakutani's fixed-point-free map),
of its complex variant and of the finite-dimensional variant (no retraction, from our proof of the
Brouwer fixed point theorem). Both halves are library results in `FormalConjecturesForMathlib`:

* `lp.exists_retraction_closedBall_sphere` (`Topology/FixedPoint/Kakutani`): in `ℓ²(ℕ, E)`, with
  the right shift `S` (`lp.rightShift`) and a unit vector `e₀` supported on the first coordinate,
  the map `f x = (1 - ‖x‖) e₀ + S x` sends the closed unit ball into itself and has no fixed point
  (a fixed point would be a constant square-summable sequence, hence `0`, but then its first
  coordinate would be `e₀ 0 ≠ 0`); the retraction sends `x` to the point where the ray from `f x`
  through `x` meets the sphere (`Brouwer.exists_retraction_of_fixedPointFree`);
* `Brouwer.not_exists_retraction_closedBall_sphere` (`Topology/FixedPoint/BrouwerConvex`).
-/

namespace Funktor.ScottishBook36

open Metric Set

open scoped lp

theorem scottish_book_36_finite_dimensional (n : ℕ) :
    ¬ ∃ r : EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin n), ContinuousOn r (closedBall 0 1) ∧
      MapsTo r (closedBall 0 1) (sphere 0 1) ∧
      ∀ x ∈ sphere (0 : EuclideanSpace ℝ (Fin n)) 1, r x = x :=
  Brouwer.not_exists_retraction_closedBall_sphere (F := EuclideanSpace ℝ (Fin n))

theorem scottish_book_36 : type_of% ScottishBook36.scottish_book_36 :=
  lp.exists_retraction_closedBall_sphere (E := ℝ)

theorem scottish_book_36_complex : type_of% ScottishBook36.scottish_book_36.variants.complex :=
  lp.exists_retraction_closedBall_sphere (E := ℂ)

end Funktor.ScottishBook36
