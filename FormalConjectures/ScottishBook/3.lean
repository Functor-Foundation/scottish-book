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
# Scottish Book entry 3 (Banach, Ulam; theorem)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), entry 3,
  p. 54 (commentary by J. Mycielski).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 3.
- A. Lindenbaum, *Contributions à l'étude de l'espace métrique I*, Fund. Math. 8 (1926), 209–222.
-/

@[expose] public section

namespace ScottishBook3

/--
Theorem (Banach, Ulam): "It is proved very simply that a compact set cannot be congruent to a
proper subset of itself."

A compact subset `K` of a metric space is not isometric to a proper subset `A ⊂ K`. "Congruent" is
read as "isometric" (with the induced metrics); "compact" means compact in itself: a relatively
compact set can be congruent to a proper subset, e.g. `{e^{in} : n ≥ 1}` in the unit circle, which
the rotation by one radian maps onto `{e^{in} : n ≥ 2}`. Mycielski's commentary records Lindenbaum's
stronger theorem (1926): a set in a compact metric space that is both `F_σ` and `G_δ` is not
congruent to a proper subset of itself; the same circle example and its complement show that one of
the two conditions alone does not suffice.
-/
@[category research solved, AMS 54]
theorem scottish_book_3 (E : Type) [MetricSpace E] (K A : Set E) (hK : IsCompact K)
    (hA : A ⊂ K) : IsEmpty (K ≃ᵢ A) := by
  sorry

end ScottishBook3
