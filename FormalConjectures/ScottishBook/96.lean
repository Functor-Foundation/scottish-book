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
# Scottish Book Problem 96 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 96 with the addendum
  of Schreier and Ulam (November 1935) on p. 181 and R. R. Kallman's commentary on p. 182.
- [Ga67] E. D. Gaughan, *Topological group structures of infinite symmetric groups*,
  Proc. Nat. Acad. Sci. U.S.A. 58 (1967), 907–910.
- [El57] R. Ellis, *A note on the continuity of the inverse*, Proc. Amer. Math. Soc. 8 (1957),
  372–373.
- [El57b] R. Ellis, *Locally compact transformation groups*, Duke Math. J. 24 (1957), 119–125.
- [Ka79] R. R. Kallman, *A uniqueness result for the infinite symmetric group*, Studies in Analysis,
  Adv. Math. Suppl. Stud. 4 (1979), 321–322.
- [BG13] T. Banakh, I. Guran, *Perfectly supportable semigroups are σ-discrete in each Hausdorff
  shift-invariant topology*, Topol. Algebra Appl. 1 (2013), 1–8,
  [arXiv:1112.5727](https://arxiv.org/abs/1112.5727) (its introduction credits [Ga67] with the
  answer to the locally compact question).
- [DSZ26] S. Domoradzki, M. Stawiska, M. Zarichnyi, *90+ years of the Scottish Book*,
  [arXiv:2603.27867](https://arxiv.org/abs/2603.27867) (on this problem not reliable: it lists
  Kuratowski as a coauthor and dates the locally compact case to 2011).
-/

@[expose] public section

namespace ScottishBook96

/--
Can the group of all permutations of a countably infinite set be metrized so that
composition is continuous and the space is compact?

Answered negatively by Schreier and Ulam in an addendum in the Scottish Book (November 1935,
p. 181 of the 2015 edition). Composition is only assumed jointly continuous, as in the original;
for a group with a compact (even locally compact) Hausdorff topology in which composition is
continuous, the inverse is automatically continuous [El57].
The original speaks of permutations of the integers; any countably infinite set gives
an isomorphic group.
-/
@[category research solved, question, AMS 20 22 54]
theorem scottish_book_96 :
    ¬ ∃ t : TopologicalSpace (Equiv.Perm ℕ),
      @TopologicalSpace.MetrizableSpace _ t ∧ @ContinuousMul _ t _ ∧ @CompactSpace _ t := by
  sorry

/--
Metrizability plays no role: no Hausdorff topology on this group in which left and right
translations are continuous is compact. This follows from Ellis's theorem for separately continuous
multiplication [El57b] and [Ga67]; the direct argument used for the main statement needs only
these properties (closed centralizers as equalizers, and the Baire category theorem on a compact
Hausdorff space).
-/
@[category research solved, AMS 20 22 54]
theorem scottish_book_96.variants.hausdorff :
    ¬ ∃ t : TopologicalSpace (Equiv.Perm ℕ),
      @T2Space _ t ∧ @SeparatelyContinuousMul _ t _ ∧ @CompactSpace _ t := by
  sorry

/--
Can such a metrization be locally compact? Only trivially: every locally compact metrizable
topology on this group with continuous composition is discrete. Gaughan [Ga67] proved that there is
no non-discrete locally compact Hausdorff group topology; by Ellis's theorem [El57] continuity of
composition suffices for locally compact Hausdorff groups, so the inverse is continuous here.
-/
@[category research solved, AMS 20 22 54]
theorem scottish_book_96.variants.locally_compact (t : TopologicalSpace (Equiv.Perm ℕ))
    (hmet : @TopologicalSpace.MetrizableSpace _ t) (hmul : @ContinuousMul _ t _)
    (hlc : @LocallyCompactSpace _ t) : t = ⊥ := by
  sorry

/--
The second generalization in Kallman's commentary (p. 182): the topology of pointwise convergence
(induced from `ℕ → ℕ` with the product of discrete topologies) is the only topology making this
group a Polish topological group [Ka79].
-/
@[category research solved, AMS 20 22 54]
theorem scottish_book_96.variants.kallman (t : TopologicalSpace (Equiv.Perm ℕ))
    (hgrp : @IsTopologicalGroup _ t _) (hpol : @PolishSpace _ t) :
    t = TopologicalSpace.induced (fun g : Equiv.Perm ℕ ↦ (g : ℕ → ℕ)) inferInstance := by
  sorry

end ScottishBook96
