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
# Scottish Book Problem 46 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 46.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 46 and its
  addendum by S. Eilenberg (from a theorem of Borsuk, and for linear spaces from Eilenberg's theorem
  in Fund. Math. 26 (1936), 61–112).
-/

@[expose] public section

namespace ScottishBook46

/-- A connected set `S` is unicoherent if whenever it is the union of two closed connected
sets, their intersection is connected. The sets `A`, `B` are closed in the ambient space, which is
the textbook notion only for closed `S` (a connected set that is not closed satisfies the condition
vacuously); the sphere below is closed. -/
def IsUnicoherent {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsConnected S ∧ ∀ A B : Set X, IsClosed A → IsClosed B → IsConnected A → IsConnected B →
    A ∪ B = S → IsConnected (A ∩ B)

/--
Is the sphere in a Banach space unicoherent?

Answered affirmatively in Eilenberg's addendum, from a theorem of Borsuk. The dimension must be
at least `3`: the sphere of the plane is a circle, which is not unicoherent (two arcs meeting in
two points), and the sphere of the line has two points.
-/
@[category research solved, question, AMS 46 54]
theorem scottish_book_46 (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
    (hE : 3 ≤ Module.rank ℝ E) : IsUnicoherent (Metric.sphere (0 : E) 1) := by
  sorry

end ScottishBook46
