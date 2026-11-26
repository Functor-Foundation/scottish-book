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
# Scottish Book Problem 135 (S. Eilenberg)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 135.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, pp. 237–238 (commentary by
  R. Pol, pointing to Marty's example).
- [Ma37] F. Marty, Bull. Sci. Math. (2) 61 (1937), 169–172.
- [Le57] A. Lelek, Fund. Math. 45 (1957), 51–63 (further results, cited in the commentary).
-/

@[expose] public section

namespace ScottishBook135

open Topology

/-- A connected set `S` is unicoherent if whenever it is the union of two closed connected sets,
their intersection is connected. Here `A` and `B` are closed in the ambient space, which is the
textbook notion when `S` is closed (in particular for `S = univ`, the only case used below). -/
def IsUnicoherent {X : Type*} [TopologicalSpace X] (S : Set X) : Prop :=
  IsConnected S ∧ ∀ A B : Set X, IsClosed A → IsClosed B → IsConnected A → IsConnected B →
    A ∪ B = S → IsConnected (A ∩ B)

/--
Is non-unicoherence of a locally connected continuum an invariant of locally homeomorphic mappings?

That is: if `X` is a locally connected (metrizable) continuum that is not unicoherent and `f` is a
local homeomorphism of `X` onto `Y`, must `Y` fail to be unicoherent? The answer is negative
[Ma37]: glue antipodal points of a sphere and of an ellipsoid that touch it at the two poles; the
union of the two surfaces is not unicoherent, while its image, two projective planes with one common
point, is unicoherent.
-/
@[category research solved, question, AMS 54]
theorem scottish_book_135 :
    ¬ ∀ (X Y : Type) [TopologicalSpace X] [TopologicalSpace Y]
      [TopologicalSpace.MetrizableSpace X] [TopologicalSpace.MetrizableSpace Y]
      [CompactSpace X] [ConnectedSpace X] [LocallyConnectedSpace X] (f : X → Y),
      IsLocalHomeomorph f → Function.Surjective f →
      ¬ IsUnicoherent (Set.univ : Set X) → ¬ IsUnicoherent (Set.univ : Set Y) := by
  sorry

end ScottishBook135
