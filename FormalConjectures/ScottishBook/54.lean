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
# Scottish Book Problem 54 (Schauder): the Schauder conjecture

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 54.
- [Ca01] R. Cauty, *Solution du problème de point fixe de Schauder*, Fund. Math. 170 (2001),
  231–246.
- [Do03] T. Dobrowolski, *Revisiting Cauty's proof of the Schauder conjecture*,
  Abstr. Appl. Anal. 2003 (2003), 407–433.
- [Ca05] R. Cauty, *Rétractes absolus de voisinage algébriques*, Serdica Math. J. 31 (2005),
  309–354.
- [Ca07] R. Cauty, *The Lefschetz–Hopf theorem for compact maps of ULC spaces*, J. Fixed Point
  Theory Appl. 1 (2007), 123–134 (the passage from metrizable to arbitrary spaces).
- [Ca10] R. Cauty, [arXiv:1010.2401](https://arxiv.org/abs/1010.2401) (2010), p. 2 (the error in
  the proof of Lemma 3 of [Ca01]).
- [KST18] W. Kulpa, A. Szymański, M. Turzański, *Fixed point theorems and `L*`-operators*,
  J. Fixed Point Theory Appl. 20 (2018), art. 23, p. 11, footnote 3.
- [ET21] M. Ennassik, M. A. Taoudi, *On the conjecture of Schauder*, J. Fixed Point Theory Appl.
  23 (2021), art. 52; [Yu24] L. Yu, J. Anal. 32 (2024), 1139–1143 (a counterexample to a lemma
  used in [ET21]); both known to us from the abstracts only.
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867).
-/

@[expose] public section

namespace ScottishBook54

/--
Let $K$ be a nonempty compact convex subset of an F-space, that is, a complete metrizable
topological vector space (not assumed locally convex), and let $f$ map $K$ continuously into
itself. Must $f$ have a fixed point?

This is the first part of the entry (spaces of type (F)); part (b) is
`scottish_book_54.variants.topological_vector_space`.

A positive answer was announced by Cauty [Ca01] and expanded in [Do03]. The proof of Lemma 3 of
[Ca01] contains an error, acknowledged by Cauty himself [Ca10, p. 2], and [Do03] follows the same
proof. Cauty's second proof, through algebraic ANRs, already covers the metrizable case recorded
here [Ca05, Sections 6 and 7]; the general case uses also [Ca07]. The second-edition commentary
(M. Zarichnyi, Mauldin 2015, p. 131) presents [Ca05] as an affirmative solution. We found no
published refutation of [Ca05], but no general acceptance either: [KST18] report doubts in
general terms, and according to [DSZ26], p. 19, it cannot be assumed that the revised proof is
accepted by the whole mathematical community. A later "simple proof" [ET21] relies on a lemma for
which [Yu24] gives a counterexample. The label `research open` records this unsettled acceptance,
not a known gap in [Ca05].
-/
@[category research open, question, AMS 47 54]
theorem scottish_book_54 :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [UniformSpace E] [IsUniformAddGroup E]
      [ContinuousSMul ℝ E] [CompleteSpace E] [TopologicalSpace.MetrizableSpace E]
      (K : Set E) (f : E → E),
      K.Nonempty → Convex ℝ K → IsCompact K → ContinuousOn f K → Set.MapsTo f K K →
      ∃ x ∈ K, f x = x := by
  sorry

/-- Part (b) of the entry: the same question in an arbitrary (Hausdorff) topological vector
space, without metrizability or completeness. A positive answer rests on [Ca05] together with
[Ca07], which extends the proof of [Ca05] to this case; the doubts about [Ca05] recorded at
`scottish_book_54` apply here as well. The first-edition commentary (Mauldin 2015, p. 131) says
that the second and third parts of the problem have a positive solution while the first part is
unsolved; we read this as referring to the locally convex alternative (`locally_convex`), not to
arbitrary topological vector spaces, which would contain the first part. -/
@[category research open, question, AMS 47 54]
theorem scottish_book_54.variants.topological_vector_space :
    ∀ (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
      [ContinuousSMul ℝ E] [T2Space E] (K : Set E) (f : E → E),
      K.Nonempty → Convex ℝ K → IsCompact K → ContinuousOn f K → Set.MapsTo f K K →
      ∃ x ∈ K, f x = x := by
  sorry

/-- Part (b) of the entry implies its first part. -/
@[category API, AMS 47 54]
theorem scottish_book_54.of_topological_vector_space
    (h : type_of% scottish_book_54.variants.topological_vector_space) :
    type_of% scottish_book_54 := by
  intro E _ _ _ _ _ _ _ K f hne hconv hK hf hmaps
  exact h E K f hne hconv hK hf hmaps

/-- The locally convex case (in part (b), spaces "in which there exist arbitrarily small convex
neighborhoods") is the Schauder–Tychonoff theorem. -/
@[category research solved, AMS 47 54]
theorem scottish_book_54.variants.locally_convex
    (E : Type) [AddCommGroup E] [Module ℝ E] [TopologicalSpace E] [IsTopologicalAddGroup E]
    [ContinuousSMul ℝ E] [LocallyConvexSpace ℝ E] [T2Space E]
    (K : Set E) (f : E → E) (hne : K.Nonempty) (hconv : Convex ℝ K) (hK : IsCompact K)
    (hf : ContinuousOn f K) (hmaps : Set.MapsTo f K K) :
    ∃ x ∈ K, f x = x := by
  sorry

end ScottishBook54
