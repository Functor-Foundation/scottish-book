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
# Scottish Book Problem 31 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 31, pp. 100–101
  (commentary by J. Mycielski).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 31 (June 18, 1936)
  and its undated addendum (Banach, Mazur: a counterexample).
-/

@[expose] public section

namespace ScottishBook31

/--
In a complete and compact metric group, is the set of elements equivalent (conjugate) to a given
one always of first category? Does this hold under the additional assumption that the group is
connected or simple?

Read literally, no, and trivially so: in a finite group (for instance the trivial group, which is
also connected) conjugacy classes are open. The addendum gives a counterexample of Banach and Mazur
in terms of maps `x ↦ x + a` and `x ↦ -x + b` of the circle (the scan is partly illegible); this
reads as the orthogonal group `O(2)`, where all reflections form one conjugacy class, an open set.
See `variants.perfect` for groups without isolated points.
-/
@[category research solved, question, AMS 22 54]
theorem scottish_book_31 :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] (g : G),
      IsMeagre {h | IsConj g h} := by
  sorry

/-- Even without isolated points the answer is negative: in `O(2)` the reflections form a single,
open conjugacy class (our reading of the addendum of Banach and Mazur).

This disagrees with the commentary of J. Mycielski (2015 ed., pp. 100–101), which calls the solution
of Banach and Mazur a misunderstanding, since Ulam means the conjugates `x a x⁻¹`, and regards the
problem as unsolved. Here conjugacy is exactly `x a x⁻¹` (`IsConj`), and in `O(2)` conjugating a
reflection by rotations already gives every reflection; the trace argument of the commentary does
not apply, because the trace vanishes on all reflections. The commentary may have the connected
case in mind, see `variants.connected`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_31.variants.perfect :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G],
      (∀ x : G, ¬ IsOpen ({x} : Set G)) → ∀ g : G, IsMeagre {h | IsConj g h} := by
  sorry

/--
The second question, for connected groups: in a nontrivial connected compact metric group every
conjugacy class is of first category. (The trivial group is connected and its only conjugacy
class is the whole group, so nontriviality has to be assumed.)

The commentary of J. Mycielski (2015 ed., pp. 100–101) regards the problem as unsolved; the answer
for connected groups is nevertheless elementary (our own argument): a conjugacy class is compact,
and if it has an interior point then, being homogeneous under conjugation, it is open and closed,
hence the whole group, which forces the group to be trivial. Proved in
`Funktor/Open/P31/Main.lean`; not reviewed by a human.
-/
@[category research solved, AMS 22 54]
theorem scottish_book_31.variants.connected (G : Type) [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [ConnectedSpace G] [Nontrivial G] (g : G) :
    IsMeagre {h | IsConj g h} := by
  sorry

/--
The second question, for simple groups: in an infinite simple compact metric group every conjugacy
class is of first category (a finite simple group is discrete, so its conjugacy classes are open).
An infinite compact simple group is connected, because a totally disconnected compact group has
arbitrarily small open normal subgroups (our own argument). `IsSimpleGroup` is abstract
simplicity; the same argument works for topological simplicity (no proper nontrivial closed normal
subgroup), since the identity component is a closed normal subgroup. Proved in
`Funktor/Open/P31/Main.lean`; not reviewed by a human.
-/
@[category research solved, AMS 22 54]
theorem scottish_book_31.variants.simple (G : Type) [Group G] [MetricSpace G]
    [IsTopologicalGroup G] [CompactSpace G] [IsSimpleGroup G] [Infinite G] (g : G) :
    IsMeagre {h | IsConj g h} := by
  sorry

end ScottishBook31
