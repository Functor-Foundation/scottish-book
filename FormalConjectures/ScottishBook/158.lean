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
# Scottish Book Problem 158 (S. Stoilow)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 158 (May 1, 1937).
  No commentary in Mauldin's 1981 edition.
- [Yo15] M. Younsi, *On removable sets for holomorphic functions*, arXiv:1503.02582 (sets of positive
  area are not removable for continuous functions holomorphic outside them: a quasiconformal map of
  the plane conformal outside such a set need not be Möbius).
-/

@[expose] public section

namespace ScottishBook158

/--
Construct an analytic function `f(z)`, continuous in a domain `D`, with a perfect totally
disconnected set `P` of singularities such that `f(P)` is totally disconnected.

Positive by our inference from [Yo15]: for a Cantor set of positive area, a quasiconformal
homeomorphism of the plane conformal outside it and not Möbius has a nonempty singular set without
isolated points (isolated singularities of a continuous function are removable) inside the Cantor
set, whose image is totally disconnected. "Singularity" is read as a point near which `f` is not
holomorphic.
-/
@[category research solved, AMS 30]
theorem scottish_book_158 :
    ∃ (D P : Set ℂ) (f : ℂ → ℂ), IsOpen D ∧ IsConnected D ∧ P ⊆ D ∧ P.Nonempty ∧ Perfect P ∧
      IsTotallyDisconnected P ∧ ContinuousOn f D ∧ DifferentiableOn ℂ f (D \ P) ∧
      (∀ p ∈ P, ∀ U ∈ nhds p, ¬ DifferentiableOn ℂ f U) ∧ IsTotallyDisconnected (f '' P) := by
  sorry

end ScottishBook158
