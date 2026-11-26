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
# Scottish Book Problem 38 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 38 (2nd ed.,
  p. 104), Erdős's solution (pp. 104–106, already in the 1981 edition), and the second-edition
  commentaries by Graham (p. 106) and Jungreis (pp. 106–112).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 38.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  arXiv:2603.27867, §38.
-/

@[expose] public section

open Filter Topology

namespace ScottishBook38

/-- Friendship assignments on `N` persons: each person chooses `k` friends other than itself. -/
def assignments (N k : ℕ) : Finset (Fin N → Finset (Fin N)) :=
  Finset.univ.filter fun f ↦ ∀ i, (f i).card = k ∧ i ∉ f i

/-- The friendship graph, with friendship taken in either direction (a chain of friends may use a
friendship from either side). -/
def friendGraph {N : ℕ} (f : Fin N → Finset (Fin N)) : SimpleGraph (Fin N) :=
  SimpleGraph.fromRel fun i j ↦ j ∈ f i

open Classical in
/-- The probability `P_{kN}` that the friendship graph is connected, for uniformly random
assignments. -/
noncomputable def connProb (N k : ℕ) : ℝ :=
  ((assignments N k).filter fun f ↦ (friendGraph f).Connected).card / (assignments N k).card

/--
To each of `N` persons we attach `k` others at random (its friends). What is the probability
`P_{kN}` that from every person one can get to every other through a chain of mutual friends?
(The relation of friendship is not necessarily symmetric.) Find `lim_{N → ∞} P_{kN}` (`0` or `1`?).

We state the reading solved by Erdős (2nd ed., pp. 104–106): `a` and `b` are joined if `a` chose
`b` or `b` chose `a`, and `k ≥ 2`; he shows that the limit is `1` (and `0` for `k = 1`, not stated
here). Graham (p. 106) notes that Erdős treated only this undirected reading, while Ulam's question
concerned directed graphs. Jungreis (pp. 106–112) solves the reading in which friends must be
mutual (an edge only if both chose each other), where `k` must grow with `N` (threshold near
`√(N log N)`), and remarks that strong connectivity of the directed graph should have its threshold
near `log N`. For fixed `k` the mutual reading has limit `0` by his result.
-/
@[category research solved, question, AMS 5 60]
theorem scottish_book_38 (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun N ↦ connProb N k) atTop (𝓝 1) := by
  sorry

end ScottishBook38
