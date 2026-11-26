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
# Scottish Book Problem 112 (Schreier)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 112.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 112.
- [Bu13] W. Burnside, *On the outer isomorphisms of a group*, Proc. London Math. Soc. (2) 11
  (1913), 40–42.
- [Wa47] G. E. Wall, *Finite groups with class-preserving outer automorphisms*, J. London Math.
  Soc. 22 (1947), 315–320 (cited in the commentary by J. Mycielski, Mauldin 2015, p. 205).
- [Ya11] M. K. Yadav, *Class preserving automorphisms of finite p-groups: a survey*, in *Groups
  St Andrews 2009 in Bath*, LMS Lecture Note Ser. 388 (2011), 569–579, arXiv:1002.1359.
-/

@[expose] public section

namespace ScottishBook112

/--
Is an automorphism of a group `G` which maps every element to a conjugate one necessarily an
inner automorphism?

No: Burnside [Bu13] constructed, for every odd prime `p`, a group of order `p ^ 6` with a
class-preserving automorphism that is not inner, and Wall [Wa47] gave further finite examples,
including a 2-group of order `32` (commentary by J. Mycielski, Mauldin 2015, p. 205; see the survey
[Ya11]). The counterexample can be taken finite (`variants.finite`).
-/
@[category research solved, question, AMS 20]
theorem scottish_book_112 :
    ¬ ∀ (G : Type) [Group G] (φ : G ≃* G), (∀ g, IsConj (φ g) g) → ∃ h : G, φ = MulAut.conj h := by
  sorry

/-- The counterexample can be taken finite [Bu13, Wa47]. -/
@[category research solved, AMS 20]
theorem scottish_book_112.variants.finite :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : G ≃* G),
      (∀ g, IsConj (φ g) g) ∧ ∀ h : G, φ ≠ MulAut.conj h := by
  sorry

end ScottishBook112
