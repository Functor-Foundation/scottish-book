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
# Scottish Book entry 138 (Eilenberg, theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 138, pp. 239–240,
  with a commentary by J. Dugundji.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 138
  (May 17, 1936).
- [Du51] J. Dugundji, *An extension of Tietze's theorem*, Pacific J. Math. 1 (1951), 353–367.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  arXiv:2603.27867, §138.
-/

@[expose] public section

namespace ScottishBook138

/-- An absolute retract in the sense of the entry: a retract of every separable metric space
containing it. The entry does not say "closed"; for compact `Y`, the only case used here, every such
embedding is closed. -/
def IsAbsoluteRetract (Y : Type) [TopologicalSpace Y] : Prop :=
  ∀ (X : Type) [MetricSpace X] [TopologicalSpace.SeparableSpace X] (i : Y → X),
    Topology.IsClosedEmbedding i → ∃ r : X → Y, Continuous r ∧ ∀ y, r (i y) = y

/--
(a) Any compact convex set in a space of type `(B₀)` is an absolute retract.

Spaces of type `(B₀)` (Mazur–Orlicz) are the complete metrizable locally convex spaces; we
assume only local convexity and metrizability (completeness plays no role for compact sets). A
theorem of the book, recorded by Eilenberg; it follows from Dugundji's extension theorem [Du51]
(convex subsets of locally convex spaces are absolute extensors for metric spaces), as the
commentary says, see also [DSZ26]. Our proof does not use Dugundji's theorem (for compact sets an
embedding into `ℓ²` and the nearest-point map suffice).
-/
@[category research solved, AMS 46 54]
theorem scottish_book_138 (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [TopologicalSpace.MetrizableSpace E] (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) : IsAbsoluteRetract K := by
  sorry

/--
(a) in the setting of the commentary (by Dugundji, after [Du51]): the compact convex set is a
retract of every metric space containing it as a closed subset, separable or not, in any universe.
This is the notion of absolute retract used in the commentary of the 2nd edition (p. 240).
-/
@[category research solved, AMS 46 54]
theorem scottish_book_138.variants.metric (E : Type) [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E]
    [TopologicalSpace.MetrizableSpace E] (K : Set E) (hK : IsCompact K) (hc : Convex ℝ K)
    (hne : K.Nonempty) (X : Type*) [MetricSpace X] (i : K → X)
    (hi : Topology.IsClosedEmbedding i) : ∃ r : X → K, Continuous r ∧ ∀ y, r (i y) = y := by
  sorry

/-- Convexity in the sense of Wilson: for `x, y` and `0 < t < 1` there is exactly one `z` with
`d(x, z) = t d(x, y)` and `d(z, y) = (1 - t) d(x, y)`. -/
def IsWilsonConvex (X : Type) [MetricSpace X] : Prop :=
  ∀ x y : X, ∀ t : ℝ, 0 < t → t < 1 →
    ∃! z, dist x z = t * dist x y ∧ dist z y = (1 - t) * dist x y

/--
(b) A compact metric space that is convex in the sense of Wilson is an absolute retract.

For complete spaces Wilson convexity is the same as a strongly convex metric (unique metric
midpoints). The finite-dimensional case is classical: a locally compact space with a strongly convex
metric is contractible and locally contractible [Be73, Thm. 3.5], hence a compact finite-dimensional
one is an absolute retract by Borsuk's theorem [Be73, proof of Prop. 6.4]. The entry presents (b),
like (a), as a theorem of Eilenberg, but we found no published proof in infinite dimension, so the
label is `research open` ([DSZ26] does not settle it; the problem lists [Ge79] and [We90] do not
contain it).

[Be73] G. Berg, *Metric characterizations of Euclidean spaces*, Pacific J. Math. 48 (1973), 11–28.
[Ge79] R. Geoghegan, *Open problems in infinite-dimensional topology*, Topology Proc. 4 (1979),
287–338.
[We90] J. E. West, *Open problems in infinite dimensional topology*, in: *Open Problems in
Topology*, North-Holland (1990), 523–597.
-/
@[category research open, AMS 54]
theorem scottish_book_138.parts.b (X : Type) [MetricSpace X] [CompactSpace X] [Nonempty X]
    (hX : IsWilsonConvex X) : IsAbsoluteRetract X := by
  sorry

end ScottishBook138
