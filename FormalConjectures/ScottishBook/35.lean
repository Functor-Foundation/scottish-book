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
# Scottish Book Problem 35 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 35 and the
  commentary by W. Holsztyński (p. 103).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867), section on Problem 35.
-/

@[expose] public section

namespace ScottishBook35

/-- The separable real Hilbert space `ℓ²`. -/
abbrev Hilb := lp (fun _ : ℕ ↦ ℝ) 2

/-- The projective Hilbert space: the diameters `{x, -x}` of the unit sphere of `ℓ²`, as a
subspace of the nonempty compact sets with the Hausdorff metric. A diameter is represented by its
pair of endpoints; taking the segments `[-x, x]` instead gives an equivalent metric (for lines at
angle `θ ≤ π / 2` the distances are `2 sin (θ / 2)` and `sin θ`), hence the same space up to
homeomorphism. -/
def ProjHilb : Set (TopologicalSpace.NonemptyCompacts Hilb) :=
  {K | ∃ x : Hilb, ‖x‖ = 1 ∧ (K : Set Hilb) = {x, -x}}

/--
Is the projective Hilbert space (the set of all diameters of the unit sphere in Hilbert space,
metrized by the Hausdorff formula) homeomorphic to Hilbert space itself?

Answered negatively in the commentary of the 2015 edition (W. Holsztyński, p. 103; repeated in
[DSZ26]): Hilbert space is simply connected, the projective Hilbert space is not (it has a double
covering by the sphere). [DSZ26] adds that identifying the homeomorphism type of the projective
Hilbert space would complete the answer; that is not stated here.
-/
@[category research solved, question, AMS 46 54 57]
theorem scottish_book_35 : IsEmpty (ProjHilb ≃ₜ Hilb) := by
  sorry

end ScottishBook35
