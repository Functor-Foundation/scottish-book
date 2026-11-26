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
# Scottish Book Problem 29 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 29.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, commentary to Problem 29
  (R. D. Anderson), pp. 99–100: the circle by Schreier and Ulam, the 2-sphere by Ulam and
  von Neumann (Bull. AMS 53 (1947) 506), stable homeomorphisms of `Sᵐ` by Anderson (1958); with
  the annulus theorem every orientation-preserving homeomorphism of `Sᵐ` is stable, settling the
  problem except for `m = 4`, which the commentary leaves conditional on the annulus conjecture
  for `S⁴`.
- J. Schreier, S. Ulam, Studia Math. 5 (1934) 155–159 (the circle).
- R. D. Anderson, Amer. J. Math. 80 (1958) 955–963.
- R. C. Kirby, *Stable homeomorphisms and the annulus conjecture*, Ann. of Math. (2) 89 (1969)
  575–582.
- F. Quinn, *Ends of maps. III: Dimensions 4 and 5*, J. Differential Geom. 17 (1982) 503–521
  (among its consequences: the 4-dimensional annulus conjecture).

The problem counts dimensions by the ball: `Hₙ` acts on the surface of an `n`-dimensional ball,
which is `Sph (n - 1)` here. Since the statement quantifies over all `n`, the shift does not change
its content (the case `Sph 0`, two points, is vacuous: no nontrivial homeomorphism is isotopic to
the identity).
-/

@[expose] public section

namespace ScottishBook29

/-- The unit sphere `Sⁿ ⊆ ℝⁿ⁺¹`. -/
abbrev Sph (n : ℕ) : Type := Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1

/-- `h` is isotopic to the identity: joined to it by a continuous path of homeomorphisms. -/
def IsotopicToId {n : ℕ} (h : Sph n ≃ₜ Sph n) : Prop :=
  ∃ H : C(unitInterval × Sph n, Sph n), (∀ x, H (0, x) = x) ∧ (∀ x, H (1, x) = h x) ∧
    ∀ t, Function.Bijective fun x ↦ H (t, x)

/--
Is the group of all homeomorphisms of the sphere `Sph n` simple, in the sense that its identity
component contains no normal subgroup other than itself and the trivial one? (Known to Schreier and
Ulam for the circle, `n = 2` in the problem's counting, and that the identity component has no
closed proper normal subgroups for any `n`.)

Positive in all dimensions: Anderson (1958) for stable homeomorphisms, together with the annulus
theorem (Kirby 1969 and Kirby–Siebenmann for `Sᵐ`, `m ≥ 5`, as the commentary records; Quinn 1982
for `S⁴`) and the earlier results for `m ≤ 3`; the commentary in Mauldin 2015, pp. 99–100, records
all cases except `S⁴`. The identity component is read as the homeomorphisms
isotopic to the identity, and simplicity as: every element of it is a product of conjugates (by
elements of it) of any nontrivial element and its inverse.
-/
@[category research solved, question, AMS 57]
theorem scottish_book_29 (n : ℕ) (g h : Sph n ≃ₜ Sph n) (hg : IsotopicToId g) (hh : IsotopicToId h)
    (hg1 : g ≠ 1) :
    h ∈ Subgroup.closure {x | ∃ k, IsotopicToId k ∧ x = k * g * k⁻¹} := by
  sorry

/-- The circle (`n = 1` here, the surface of the 2-dimensional ball in the problem's counting),
which the problem records as known to Schreier and Ulam. -/
@[category research solved, AMS 57]
theorem scottish_book_29.variants.circle (g h : Sph 1 ≃ₜ Sph 1) (hg : IsotopicToId g)
    (hh : IsotopicToId h) (hg1 : g ≠ 1) :
    h ∈ Subgroup.closure {x | ∃ k, IsotopicToId k ∧ x = k * g * k⁻¹} := by
  sorry

end ScottishBook29
