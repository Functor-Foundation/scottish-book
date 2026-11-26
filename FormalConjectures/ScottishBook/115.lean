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
# Scottish Book Problem 115 (Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 115.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 115.
- [AP00] S. Alpern, V. S. Prasad, *Typical dynamics of volume preserving homeomorphisms*,
  Cambridge Tracts in Math. 139, CUP (2000).
- [Ox37] J. C. Oxtoby, *Note on transitive transformations*, Proc. Nat. Acad. Sci. U.S.A. 23
  (1937), 443–446.
- [Pr79] V. S. Prasad, *Ergodic measure preserving homeomorphisms of `ℝⁿ`*, Indiana Univ. Math. J.
  28 (1979), 859–867.
- [Do53] Y. N. Dowker, *The mean and transitive points of homeomorphisms*, Ann. of Math. (2) 58
  (1953), 123–133.
- [Go44] W. H. Gottschalk, *Orbit-closure decompositions and almost periodic properties*, Bull.
  Amer. Math. Soc. 50 (1944), 915–919, Theorem B.
- [HLR13] L. Hernández-Corbato, P. Le Calvez, F. Ruiz del Portal, *About the homological discrete
  Conley index of isolated invariant acyclic continua*, Geom. Topol. 17 (2013), 2977–3026.
- [LCY97] P. Le Calvez, J.-C. Yoccoz, *Un théorème d'indice pour les homéomorphismes du plan au
  voisinage d'un point fixe*, Ann. of Math. (2) 146 (1997), 241–293.

The entry speaks of "the sequence of points `hⁿ(p)`". For the first question it does not matter
whether this is the positive semiorbit or the full orbit (commentary by Oxtoby, Mauldin 2015,
p. 207). For the second question it does: with positive semiorbits (`DenseOrbit`, used in
`scottish_book_115` and `parts.ii`) the answer is always no [Do53, Go44], while with full orbits
(`DenseFullOrbit`, used in `variants.full_orbit`) the question is open for `n ≥ 3` (commentary by
Franks, Mauldin 2015, p. 208).
-/

@[expose] public section

namespace ScottishBook115

/-- The forward orbit `p, h p, h (h p), …` is dense. -/
def DenseOrbit {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) (p : X) : Prop :=
  Dense (Set.range fun k : ℕ ↦ (⇑h)^[k] p)

/-- The full orbit `…, h⁻¹ p, p, h p, …` is dense. -/
def DenseFullOrbit {X : Type*} [TopologicalSpace X] (h : X ≃ₜ X) (p : X) : Prop :=
  Dense (Set.range fun k : ℤ ↦ (h.toEquiv ^ k) p)

/--
Does there exist a homeomorphism `h` of `ℝⁿ` and a point `p` whose sequence of images `hⁿ(p)` is
dense in the whole space? (Besicovitch found one for the plane.)

Yes for every `n ≥ 2` [Ox37, Pr79] (commentary by Oxtoby, Mauldin 2015, p. 207; see also
[AP00]). For `n = 1` the answer is no (a homeomorphism of the line is
monotone), so the statement assumes `2 ≤ n`.
-/
@[category research solved, question, AMS 37 54]
theorem scottish_book_115 (n : ℕ) (hn : 2 ≤ n) :
    ∃ (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n)) (p : EuclideanSpace ℝ (Fin n)),
      DenseOrbit h p := by
  sorry

/--
Can one even demand that all points except one have a dense orbit?

With the positive semiorbit `p, h p, h (h p), …` the answer is no, in every dimension: by a
theorem of Dowker there are points whose positive semiorbit is nowhere dense [Do53] (commentary by
Oxtoby, Mauldin 2015, p. 207), and a non-compact locally compact space has no homeomorphism all of
whose positive semiorbits are dense [Go44] (commentary by Franks, p. 208). The statement is
recorded for `n ≥ 3`; the case `n = 2` is `variants.plane` (the proof covers every `n ≥ 1`). The
reading with full orbits is `variants.full_orbit`.
-/
@[category research solved, question, AMS 37 54]
theorem scottish_book_115.parts.ii (n : ℕ) (hn : 3 ≤ n) :
    ¬ ∃ (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (q : EuclideanSpace ℝ (Fin n)), ∀ p ≠ q, DenseOrbit h p := by
  sorry

/-- The second question with positive semiorbits in the plane: the answer is no, by the same
argument as for `parts.ii` [Go44]. -/
@[category research solved, AMS 37 54]
theorem scottish_book_115.variants.plane :
    ¬ ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (q : EuclideanSpace ℝ (Fin 2)), ∀ p ≠ q, DenseOrbit h p := by
  sorry

/--
The second question with full orbits, for `n ≥ 3`: is there a homeomorphism of `ℝⁿ` whose full
orbits are dense for all points except one? Either the exceptional point is fixed and `h`
restricts to a minimal homeomorphism of `ℝⁿ \ {q}`, or the orbit of `q` is dense as well and `h`
is minimal on `ℝⁿ`; in particular a positive answer to `variants.minimal` gives one here.

Open according to the commentary by Franks (Mauldin 2015, p. 208), which also records that `ℝ³`
has no minimal orientation-reversing homeomorphism [HLR13]. For `n = 2` the answer is no
(`variants.full_orbit_plane`).
-/
@[category research open, question, AMS 37 54]
theorem scottish_book_115.variants.full_orbit (n : ℕ) (hn : 3 ≤ n) :
    ∃ (h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n))
      (q : EuclideanSpace ℝ (Fin n)), ∀ p ≠ q, DenseFullOrbit h p := by
  sorry

/-- The second question with full orbits in the plane: the answer is no, since the twice punctured
sphere `ℝ² \ {q}` has no minimal homeomorphism [LCY97] and the plane has none by Brouwer's plane
translation theorem (commentary by Franks, Mauldin 2015, p. 208). The reduction is ours: if `q` is
fixed, `h` is minimal on `ℝ² \ {q}`, and otherwise the orbit of `q` is dense too and `h` is minimal
on `ℝ²`. -/
@[category research solved, AMS 37 54]
theorem scottish_book_115.variants.full_orbit_plane :
    ¬ ∃ (h : EuclideanSpace ℝ (Fin 2) ≃ₜ EuclideanSpace ℝ (Fin 2))
      (q : EuclideanSpace ℝ (Fin 2)), ∀ p ≠ q, DenseFullOrbit h p := by
  sorry

/-- The question with full orbits and without an exceptional point, for `n ≥ 3`: is there a
minimal homeomorphism of `ℝⁿ`? Open according to the commentary by Oxtoby and Franks (Mauldin
2015, pp. 207–208); for `n = 2` the answer is no by Brouwer's plane translation theorem. -/
@[category research open, question, AMS 37 54]
theorem scottish_book_115.variants.minimal (n : ℕ) (hn : 3 ≤ n) :
    ∃ h : EuclideanSpace ℝ (Fin n) ≃ₜ EuclideanSpace ℝ (Fin n), ∀ p, DenseFullOrbit h p := by
  sorry

/-- On the line the answer to the first question is negative: a homeomorphism of `ℝ` is monotone,
so no orbit is dense. -/
@[category research solved, AMS 37 54]
theorem scottish_book_115.variants.line : ¬ ∃ (h : ℝ ≃ₜ ℝ) (p : ℝ), DenseOrbit h p := by
  sorry

/-- A dense positive semiorbit is a dense full orbit (sanity check of `DenseFullOrbit`). -/
@[category test, AMS 37 54]
theorem DenseOrbit.denseFullOrbit {X : Type*} [TopologicalSpace X] {h : X ≃ₜ X} {p : X}
    (hp : DenseOrbit h p) : DenseFullOrbit h p := by
  sorry

end ScottishBook115
