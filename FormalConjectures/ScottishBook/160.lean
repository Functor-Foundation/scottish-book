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
# Scottish Book Problem 160 (S. Mazur)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 160 (June 10, 1937).
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 160 and the
  commentary by J. Mycielski (part (1) open in 1981, positive for locally compact groups; part (2)
  negative, the simplest counterexamples being van Dantzig solenoids); the remark on p. 258 of the
  2nd edition attributes the negative solution of part (1) to Stevens (Colloq. Math. 50 (1986)).
- [BK13] D. Bartošová, A. Kwiatkowska, arXiv:1312.7514, §3.1 (Stevens' solution of part (1)).
-/

@[expose] public section

namespace ScottishBook160

/-- Every element of `G` is a product of elements at distance `< ε` from the identity, for every
`ε > 0`. -/
def IsEpsGenerated (G : Type*) [Group G] [MetricSpace G] : Prop :=
  ∀ ε > 0, ∀ a : G, ∃ l : List G, (∀ x ∈ l, dist x 1 < ε) ∧ l.prod = a

/--
Let `G` be a metric group. (1) Let `G` be complete and such that for every `ε > 0` every element
`a ∈ G` is a product `a = a₁ a₂ ⋯ aₙ` with `dist(aₖ, e) < ε`. Is `G` connected in the sense of
Hausdorff (not a union of two disjoint nonempty closed sets)?

Negative: T. C. Stevens, Colloq. Math. 50 (1986), 233–240, constructed a complete metric group with
this property that is not connected ([BK13] credits Stevens with the first such example); open in
1981 (Mycielski's commentary), positive for locally compact groups (`variants.locallyCompact`).
"Metric group" is read as a group with a metric in which the group operations are continuous.
-/
@[category research solved, question, AMS 22 54]
theorem scottish_book_160.parts.i :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G],
      IsEpsGenerated G → ConnectedSpace G := by
  sorry

/-- Part (1) for locally compact groups: positive (Mycielski's commentary). -/
@[category research solved, AMS 22 54]
theorem scottish_book_160.variants.locallyCompact :
    ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [LocallyCompactSpace G],
      IsEpsGenerated G → ConnectedSpace G := by
  sorry

/-- Part (1) for compact groups (a special case of `variants.locallyCompact`). -/
@[category research solved, AMS 22 54]
theorem scottish_book_160.variants.compact :
    ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G],
      IsEpsGenerated G → ConnectedSpace G := by
  sorry

/--
(2) If a metric group `G` is connected, is it arcwise connected?

Negative (Mycielski's commentary, which names the dyadic solenoid as the simplest compact metric
connected group that is not locally connected): the dyadic solenoid is connected but not path
connected. Path connectedness is used for arcwise connectedness (equivalent in Hausdorff spaces).
-/
@[category research solved, question, AMS 22 54]
theorem scottish_book_160.parts.ii :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G],
      ConnectedSpace G → PathConnectedSpace G := by
  sorry

end ScottishBook160
