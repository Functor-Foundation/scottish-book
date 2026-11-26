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
# Scottish Book Problem 103 (Schreier, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 103, p. 187, with
  the commentary of R. R. Kallman (pp. 187–188) and his Second Edition Commentary (p. 188).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 103,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- [Pe99] V. Pestov, *Topological groups: where to from here?*, Topology Proc. 24 (1999),
  421–502, arXiv:math/9910144 (Problem 103: "the negative answer follows from simple set-theoretic
  considerations"; Pestov restates the problem for separable groups).
- [Us86] V. V. Uspenskij, *A universal topological group with countable base*, Funct. Anal.
  Appl. 20 (1986), 160–161.
-/

@[expose] public section

namespace ScottishBook103

/--
Does there exist a separable group `S` universal for all locally compact groups, that is, such
that every locally compact group is continuously isomorphic with a subgroup of `S`?

Read literally, no: Kallman's commentary (p. 187) notes that the problem taken literally is false
by cardinality considerations (see also [Pe99]). Our proof: a single group cannot contain injective
images of discrete groups of arbitrarily large cardinality (Cantor), whatever its topology. The
groups `G` are assumed Hausdorff, which only makes the negative answer stronger. Kallman proposes a
better formulation, for groups with a countable base; see `variants.second_countable`.
-/
@[category research solved, question, AMS 22]
theorem scottish_book_103 :
    ¬ ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S)
      (_ : TopologicalSpace.SeparableSpace S),
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [LocallyCompactSpace G],
        ∃ f : G →* S, Function.Injective f ∧ Continuous f := by
  sorry

/-- A topological group with a countable base contains a topologically isomorphic copy of every
Hausdorff, second countable, locally compact group.

Kallman's better formulation (p. 187) asks for a Polish group `S` and continuous injective
homomorphisms; here `S` is only second countable, but the maps are topological embeddings, so
neither version implies the other. Kallman's argument (the left regular representation on `L²(G)`)
gives both. Uspenskij [Us86] found a single group with a countable base, the homeomorphism group of
the Hilbert cube, containing a copy of every Hausdorff topological group with a countable base.

A proof by the regular representation on `L²(G)`, carried into the linear isometric automorphisms
of `ℓ²(ℕ, ℝ)` with the strong operator topology, is in
`Funktor/ScottishBook103SecondCountable.lean`. -/
@[category research solved, AMS 22]
theorem scottish_book_103.variants.second_countable :
    ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S)
      (_ : SecondCountableTopology S),
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [LocallyCompactSpace G] [SecondCountableTopology G],
        ∃ f : G →* S, Topology.IsEmbedding f := by
  sorry

/-- No locally compact group contains an isomorphic copy of every compact Hausdorff group:
compact groups of arbitrarily large cardinality exist (products of copies of `ℤ/2`), and the
topology of `S` plays no role. Kallman's commentary in the 2015 edition (p. 187) records this as
false by cardinality considerations, and contrasts it with the Peter–Weyl theorem: the product of
countably many copies of `U(n)`, for every `n`, is a compact metric group into which every compact
metric group maps by a continuous injective homomorphism. In particular the remark after the
entry (a compact group universal for all compact groups) holds for compact metrizable groups only. -/
@[category research solved, AMS 22]
theorem scottish_book_103.variants.compact :
    ¬ ∃ (S : Type) (_ : Group S) (_ : TopologicalSpace S) (_ : IsTopologicalGroup S)
      (_ : LocallyCompactSpace S),
      ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
        [CompactSpace G],
        ∃ f : G →* S, Function.Injective f := by
  sorry

end ScottishBook103
