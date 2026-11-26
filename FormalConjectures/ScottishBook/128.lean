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
# Scottish Book Problem 128 (W. Nikliborc)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 128.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 222 (no commentary).
- [Di31] P. Dive, *Attraction des ellipsoïdes homogènes et réciproques d'un théorème de Newton*,
  Bull. Soc. Math. France 59 (1931), 128–140.
- [Ni32] W. Nikliborc, *Eine Bemerkung über die Volumpotentiale. I*, Math. Z. 35 (1932), 625–631.
- [DF86] E. DiBenedetto, A. Friedman, *Bubble growth in porous media*, Indiana Univ. Math. J. 35
  (1986), 573–606 (the quadratic case in `ℝᵐ`, `m > 2`, according to the zbMATH review 0830.31003 of
  L. Karp, Complex Variables 25 (1994)).
- [YL23] L. Yuan, L. Liu, *Polynomial inclusions: definitions, applications, and open problems*,
  J. Mech. Phys. Solids 181 (2023), 105440.

Modelling choices. The homogeneous solid is a bounded connected open set `T ⊆ ℝ³` of unit density
(the density does not affect the question) which is regular, `interior (closure T) = T`; `T + S` in
the problem is `closure T`. Regularity is needed: removing from a ball its centre (or any closed set
of measure zero) changes neither the potential nor the closure, but the result is not an ellipsoid
(`not_regular_punctured_ball`). Unicoherence is
asked of `closure T`: it is connected, and whenever it is the union of two closed connected sets,
their intersection is connected. The Newtonian potential `∫ M in T, 1 / |PM|` is integrable also for
`P ∈ closure T` (the singularity `1 / r` is integrable in three dimensions). "A polynomial in `P`" is
the evaluation of a real polynomial in the three coordinates. An ellipsoid is the image of the open
unit ball under an affine automorphism of `ℝ³`.
-/

@[expose] public section

namespace ScottishBook128

open MeasureTheory Metric

/-- Euclidean space `ℝ³`. -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Newtonian potential at `P` of the homogeneous body `T` of unit density. -/
noncomputable def potential (T : Set E3) (P : E3) : ℝ :=
  ∫ M in T, (dist P M)⁻¹

/-- A connected set which is not the union of two closed connected sets with disconnected
intersection. -/
def IsUnicoherent (K : Set E3) : Prop :=
  IsConnected K ∧ ∀ A B : Set E3, IsClosed A → IsClosed B → A ∪ B = K → IsConnected A →
    IsConnected B → IsConnected (A ∩ B)

/-- `T` is an (open) ellipsoid: the image of the open unit ball under an affine automorphism. -/
def IsEllipsoid (T : Set E3) : Prop :=
  ∃ A : E3 ≃ᵃ[ℝ] E3, T = A '' ball 0 1

/-- The potential of `T` coincides on `closure T` with the polynomial `q`. -/
def PotentialIsPolynomial (T : Set E3) (q : MvPolynomial (Fin 3) ℝ) : Prop :=
  ∀ P ∈ closure T, potential T P = MvPolynomial.eval (fun i ↦ P i) q

/--
Let `T` be a homogeneous unicoherent solid in space whose Newtonian potential is a polynomial on `T`
together with its surface. Is `T` an ellipsoid? (The problem asks for a proof; recorded as the
question whether the claim holds.)

The entry notes that the claim is known when the polynomial has degree two, see
`variants.quadratic`. No source for higher degrees was found and the 2015 edition has no
commentary. Caveat: [YL23, Thm. 3.2 and Fig. 1] construct, for small parameters, bodies whose
interior potential is a polynomial of degree at least three, which would answer the question
negatively; their proof is a sketch and has not been checked here, so the label stays `open`.
-/
@[category research open, question, AMS 31]
theorem scottish_book_128 (T : Set E3) (hT : IsOpen T) (hreg : interior (closure T) = T)
    (hb : Bornology.IsBounded T) (hc : IsConnected T) (hu : IsUnicoherent (closure T))
    (q : MvPolynomial (Fin 3) ℝ)
    (hq : PotentialIsPolynomial T q) : IsEllipsoid T := by
  sorry

/--
The quadratic case: if the potential is a polynomial of total degree at most two on the solid, then
the solid is an ellipsoid (Dive [Di31], Nikliborc [Ni32]; in all dimensions `m > 2` DiBenedetto and
Friedman [DF86]).
-/
@[category research solved, AMS 31]
theorem scottish_book_128.variants.quadratic (T : Set E3) (hT : IsOpen T)
    (hreg : interior (closure T) = T) (hb : Bornology.IsBounded T) (hc : IsConnected T) (hu : IsUnicoherent (closure T))
    (q : MvPolynomial (Fin 3) ℝ) (hdeg : q.totalDegree ≤ 2) (hq : PotentialIsPolynomial T q) :
    IsEllipsoid T := by
  sorry

/-- Sanity check: the open unit ball is an ellipsoid. -/
@[category test, AMS 31]
theorem isEllipsoid_ball : IsEllipsoid (ball (0 : E3) 1) :=
  ⟨AffineEquiv.refl ℝ E3, by simp⟩

/-- Sanity check: the punctured ball, which has the potential of the ball but is not an ellipsoid,
is excluded by the regularity hypothesis. -/
@[category test, AMS 31]
theorem not_regular_punctured_ball :
    interior (closure (ball (0 : E3) 1 \ {0})) ≠ ball (0 : E3) 1 \ {0} := by
  have hcl : closure (ball (0 : E3) 1 \ {0}) = closedBall (0 : E3) 1 := by
    apply subset_antisymm
    · rw [← closure_ball (0 : E3) one_ne_zero]
      exact closure_mono Set.sdiff_subset
    · rw [← closure_ball (0 : E3) one_ne_zero]
      apply closure_minimal _ isClosed_closure
      have h := Dense.open_subset_closure_inter (dense_compl_singleton (0 : E3))
        (isOpen_ball (x := (0 : E3)) (ε := 1))
      simpa [Set.sdiff_eq] using h
  rw [hcl, interior_closedBall (0 : E3) one_ne_zero]
  intro h
  have h0 : (0 : E3) ∈ ball (0 : E3) 1 := mem_ball_self one_pos
  rw [h] at h0
  exact h0.2 rfl

end ScottishBook128
