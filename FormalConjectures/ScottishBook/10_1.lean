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
# Scottish Book entry 10.1 (S. Mazur, H. Auerbach, S. Ulam, S. Banach)

LA-6832 heads the entry "Theorem: Mazur, Auerbach, Ulam, Banach (Problem: Mazur)": the request to
determine `f` is Mazur's.

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), entry 10.1.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), p. 63, commentary by
  B. Grünbaum: the "sack of potatoes" theorem was first proved in print by Kosiński, with an
  explicit box in `ℝᵏ`; Moon and Moser improved his main lemma; an exact `f(a, b)` is not given.
- [Ko57] A. Kosiński, *A proof of an Auerbach-Banach-Mazur-Ulam theorem on convex bodies*,
  Colloq. Math. 4 (1957), 216–218, DOI 10.4064/cm-4-2-216-218, Zbl 0083.38401. (Footnote: a proof
  by S. Drobot was communicated in 1948, Colloq. Math. 1, p. 341, but not published.)
- [MM67] J. W. Moon, L. Moser, *Some packing and covering theorems*, Colloq. Math. 17 (1967),
  103–110, DOI 10.4064/cm-17-1-103-110.
- [MeM68] A. Meir, L. Moser, *On packing of squares and cubes*, J. Combin. Theory 5 (1968),
  126–134, DOI 10.1016/S0021-9800(68)80047-X.
- [AABK] A. Aamand, M. Abrahamsen, L. Beretta, L. Kleist, *Online sorting and translational packing
  of convex polygons*, arXiv:2112.03791, p. 3: reads "determine `f`" as the question of the critical
  packing density, still open for convex bodies.
-/

@[expose] public section

namespace ScottishBook10_1

open MeasureTheory

/--
Theorem: if `{Kₙ}` is a sequence of convex bodies, each of diameter `≤ a`, and the sum of their
volumes is `≤ b`, then there exists a cube of diameter `c = f(a, b)` into which all the bodies can
be put disjointly. Corollary: one kilogram of potatoes can be put into a finite sack. Problem:
determine the function `c = f(a, b)`.

The theorem is proved (Kosiński [Ko57]). The exact `f(a, b)` is not given in the commentary, only
bounds, and we found no later determination ([AABK] treat the question as open). The entry names no
dimension; volumes and potatoes suggest `ℝ³`, and Kosiński proved the theorem in `ℝᵏ`, which is how
we state it (the source is the case `k = 3`). Bodies are compact convex sets with nonempty interior,
"put" means moved by an isometry of `ℝᵏ` (possibly reversing orientation; for proper rigid motions
see `scottish_book_10_1.variants.proper`), and the cube is `[0, c]ᵏ` (of side `c`, which changes `f`
only by the factor `√k`). The request "determine `f`" is not a proposition and is not stated.

A Lean proof is `Funktor.ScottishBook10_1.scottish_book_10_1`. It was written before we read [Ko57]
and follows his two-step scheme (each body lies in a box of volume at most a constant times its
own; boxes of bounded sides are packed by induction on the dimension, in slabs), with a weaker
constant (`kᵏ` instead of `k!`, from a greedy simplex) and a different packing (dyadic classes and
next fit).
-/
@[category research solved, AMS 52]
theorem scottish_book_10_1 (k : ℕ) (a b : ℝ) :
    ∃ c : ℝ, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin k)),
      (∀ n, Convex ℝ (K n) ∧ IsCompact (K n) ∧ (interior (K n)).Nonempty) →
      (∀ n, Metric.diam (K n) ≤ a) → (∑' n, volume (K n)) ≤ ENNReal.ofReal b →
      ∃ g : ℕ → (EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k)),
        Pairwise (fun i j ↦ Disjoint (g i '' K i) (g j '' K j)) ∧
        ∀ n, g n '' K n ⊆ {y | ∀ i, 0 ≤ y i ∧ y i ≤ c} := by
  sorry

/--
Variant of `scottish_book_10_1` with proper rigid motions: the main statement allows any isometry
of `ℝᵏ`, including reflections, which cannot be carried out by moving a body in space. Here every
motion `g n` preserves orientation (its linear part has determinant `1`), as for real potatoes put
into a sack. This form is formally stronger than the main statement.

A Lean proof (the orthonormal frame of each bounding box is adjusted to the standard orientation,
which changes at most the sign of one frame vector) is
`Funktor.ScottishBook10_1.scottish_book_10_1_proper`.
-/
@[category research solved, AMS 52]
theorem scottish_book_10_1.variants.proper (k : ℕ) (a b : ℝ) :
    ∃ c : ℝ, ∀ K : ℕ → Set (EuclideanSpace ℝ (Fin k)),
      (∀ n, Convex ℝ (K n) ∧ IsCompact (K n) ∧ (interior (K n)).Nonempty) →
      (∀ n, Metric.diam (K n) ≤ a) → (∑' n, volume (K n)) ≤ ENNReal.ofReal b →
      ∃ g : ℕ → (EuclideanSpace ℝ (Fin k) ≃ᵃⁱ[ℝ] EuclideanSpace ℝ (Fin k)),
        (∀ n, LinearMap.det ((g n).linear.toLinearMap) = 1) ∧
        Pairwise (fun i j ↦ Disjoint (g i '' K i) (g j '' K j)) ∧
        ∀ n, g n '' K n ⊆ {y | ∀ i, 0 ≤ y i ∧ y i ≤ c} := by
  sorry

end ScottishBook10_1
