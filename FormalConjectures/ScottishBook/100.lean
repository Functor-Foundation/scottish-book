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
# Scottish Book Problem 100 (S. Ulam, S. Banach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 100 and the addendum
  (affirmative for `n = 2`, Borsuk).
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 185–186 (solution by
  J. Mycielski for every closed set: iterate a map that moves each point along a great circle
  towards a pole by half its distance to `Z`; the case of a single point is handled separately).
-/

@[expose] public section

namespace ScottishBook100

open Filter Topology

/-- The `n`-dimensional unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`. -/
abbrev Sph (n : ℕ) := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/--
Let `Z` be a closed subset of the `n`-sphere. Is there a sequence of homeomorphisms of the sphere
onto itself converging to a mapping of the sphere onto `Z`?

Positive (Borsuk for `n = 2`; Mycielski's solution in the 2015 edition for all `n`). We take `Z`
nonempty, `n ≥ 1` (for `n = 0` the sphere has two points and the answer is negative for a single
point), and pointwise convergence to a mapping that need not be continuous: a uniform limit of
homeomorphisms of the sphere is onto the whole sphere (a cluster point of `(h k)⁻¹ y` is a
preimage of `y`), so with uniform convergence the answer would be negative for every `Z ≠ Sⁿ`;
a continuous limit is likewise impossible when `Z` is disconnected (`Sⁿ` is connected for
`n ≥ 1`); Mycielski's iteration converges pointwise only. The statement covers all spheres of
dimension `≥ 1`, so it does not depend on whether "the `n`-dimensional sphere" means `Sⁿ` or
`Sⁿ⁻¹`.
-/
@[category research solved, question, AMS 54 57]
theorem scottish_book_100 (n : ℕ) (hn : 1 ≤ n) (Z : Set (Sph n)) (hZ : IsClosed Z)
    (hne : Z.Nonempty) :
    ∃ (h : ℕ → Sph n ≃ₜ Sph n) (f : Sph n → Sph n), Set.range f = Z ∧
      ∀ x, Tendsto (fun k ↦ h k x) atTop (𝓝 (f x)) := by
  sorry

end ScottishBook100
