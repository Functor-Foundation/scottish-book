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
# Scottish Book Problem 84 (H. Auerbach)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 84.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser 2015, p. 164 (no commentary).
- V. Klee, *Unsolved problems in intuitive geometry*, mimeographed notes, Seattle (1960)
  (Süss's related problem for centrally symmetric bodies and central sections, still open then).
- H. Auerbach, S. Mazur, S. Ulam, *Sur une propriété caractéristique de l'ellipsoïde*,
  Monatsh. Math. Phys. 42 (1935), 45–48, JFM 61.0760.04: if all plane sections of a convex
  surface in `ℝ³` through an interior point `O` are affinely equivalent, the surface is an
  ellipsoid (variant `affinely_equivalent`). Known to us from the Jahrbuch review only, which
  names the two lemmas of the proof: an oval other than an ellipse has only finitely many affine
  self-maps, and a convex surface all of whose plane sections through `O` are ellipses is an
  ellipsoid (the second also T. Kubota 1914 in `ℝ³`, and H. Busemann, *The Geometry of
  Geodesics* (1955), pp. 91–92, in `ℝⁿ`).
- B. Zawalski, *On flat shadow boundaries from point light sources and the characterization of
  ellipsoids*, arXiv:2603.29130 (2026), §2.3 (mentions this entry as an open question).

Auerbach's entry: assume that all plane sections of a convex surface in three-dimensional space by
planes through a fixed point `O` inside the surface are projectively equivalent. Is the surface an
ellipsoid?

**Status.** We have not established the status of this entry. The 2015 edition has no commentary.
Klee (1960) lists the related problem of Süss (centrally symmetric bodies, central sections) as
open. With *affinely* equivalent sections in place of projectively equivalent ones the question
is the theorem of Auerbach, Mazur and Ulam (1935), recorded below as the variant
`affinely_equivalent`; since affine equivalence implies projective equivalence, the entry asks
for a strengthening of that theorem (`scottish_book_84.affinely_equivalent_of_projective`). In
higher dimensions the affine version is a separate line of work: L. Montejano, Bull. London Math.
Soc. 23 (1991), treats affinely equivalent sections in all dimensions and, according to its
review, leaves some odd dimensions open; the related Banach isometric conjecture is treated by
G. Bor, L. Hernández Lamoneda, V. Jiménez-Desantiago, L. Montejano, Geom. Topol. 25 (2021) (both
known to us from reviews only).
Zawalski (2026) mentions the entry as unanswered. We found no publication settling the entry.
The category `research open` records only that we know no answer; this statement should not be
submitted upstream before the status is settled.

**Reading.** "Convex surface" is read as the boundary `frontier K` of a compact convex set
`K ⊆ ℝ³`, and "a point inside the surface" as a point `O` of the interior of `K` (so `K` has
nonempty interior). The planes through `O` are the affine planes `O + P` with `P` a
two-dimensional linear subspace. Two plane sections are *projectively equivalent* if a projective
transformation of three-space (an element of the general linear group of `ℝ³ × ℝ`, acting on
homogeneous coordinates `[x : 1]`) maps the first onto the second, sending every point of the
first to a finite point (`Set.ProjectivelyEquivalent`). Since the sections are planar, this is
the same as a projective map between the two projective planes (such a map sends the projective
closure of one plane onto that of the other, and every projective isomorphism between the two
closures extends to three-space). An ellipsoid is the image of the
unit sphere under an affine automorphism of `ℝ³`.

**Remark (ours, not formalized).** If one plane section through `O` is an ellipse, the hypothesis
makes every such section a bounded projective image of an ellipse, hence an ellipse, and the
theorem of Auerbach, Mazur and Ulam (1935) gives an ellipsoid. So the entry asks whether
projective equivalence of the sections through `O` forces one of them to be an ellipse.
-/

@[expose] public section

namespace ScottishBook84

open Module

/-- Euclidean three-space. -/
local notation "ℝ³" => EuclideanSpace ℝ (Fin 3)

/-- Is a convex surface in `ℝ³` whose plane sections through an interior point `O` are pairwise
projectively equivalent necessarily an ellipsoid?
Status not established (see the module docstring); the reading is ours. -/
@[category research open, AMS 51 52]
theorem scottish_book_84 :
    ∀ (K : Set (ℝ³)) (O : ℝ³),
      Convex ℝ K → IsCompact K → O ∈ interior K →
      (∀ P Q : Submodule ℝ (ℝ³), finrank ℝ P = 2 → finrank ℝ Q = 2 →
        Set.ProjectivelyEquivalent ℝ
          (frontier K ∩ (AffineSubspace.mk' O P : Set (ℝ³)))
          (frontier K ∩ (AffineSubspace.mk' O Q : Set (ℝ³)))) →
      ∃ f : ℝ³ ≃ᵃ[ℝ] ℝ³,
        frontier K = f '' Metric.sphere 0 1 := by
  sorry

/-- The theorem of Auerbach, Mazur and Ulam (1935): a convex surface in `ℝ³` whose plane sections
through an interior point `O` are pairwise *affinely* equivalent is an ellipsoid. Two sections
are affinely equivalent if an affine automorphism of `ℝ³` maps the first onto the second (an
affine bijection between two planes of `ℝ³` extends to one of `ℝ³`). "Oval surface"
(*Eifläche* in the review) is read as in `scottish_book_84`. The source is the Jahrbuch review
JFM 61.0760.04; we have not read the paper itself. -/
@[category research solved, AMS 52]
theorem scottish_book_84.variants.affinely_equivalent :
    ∀ (K : Set (ℝ³)) (O : ℝ³),
      Convex ℝ K → IsCompact K → O ∈ interior K →
      (∀ P Q : Submodule ℝ (ℝ³), finrank ℝ P = 2 → finrank ℝ Q = 2 →
        ∃ g : ℝ³ ≃ᵃ[ℝ] ℝ³,
          g '' (frontier K ∩ (AffineSubspace.mk' O P : Set (ℝ³))) =
            frontier K ∩ (AffineSubspace.mk' O Q : Set (ℝ³))) →
      ∃ f : ℝ³ ≃ᵃ[ℝ] ℝ³,
        frontier K = f '' Metric.sphere 0 1 := by
  sorry

/-- The entry strengthens the theorem of 1935: a positive answer to `scottish_book_84` gives
`scottish_book_84.variants.affinely_equivalent`, because affinely equivalent sets are
projectively equivalent. -/
@[category API, AMS 51 52]
theorem scottish_book_84.affinely_equivalent_of_projective
    (h : type_of% scottish_book_84) : type_of% scottish_book_84.variants.affinely_equivalent := by
  intro K O hK hKc hO hsec
  refine h K O hK hKc hO fun P Q hP hQ ↦ ?_
  obtain ⟨g, hg⟩ := hsec P Q hP hQ
  rw [← hg]
  exact Set.ProjectivelyEquivalent.image_affineEquiv g _

/-- For every two planes `P`, `Q` through the origin of `ℝ³` there is a linear isometry of `ℝ³`
mapping the unit circle of `P` onto the unit circle of `Q`. -/
@[category API, AMS 51]
theorem exists_linearIsometry_image_sphere_inter (P Q : Submodule ℝ (ℝ³))
    (hP : finrank ℝ P = 2) (hQ : finrank ℝ Q = 2) :
    ∃ U : ℝ³ →ₗᵢ[ℝ] ℝ³,
      U '' (Metric.sphere 0 1 ∩ (P : Set _)) = Metric.sphere 0 1 ∩ (Q : Set _) := by
  let bP := (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  let bQ := (stdOrthonormalBasis ℝ Q).reindex (finCongr hQ)
  let e : P ≃ₗᵢ[ℝ] Q := bP.repr.trans bQ.repr.symm
  let L : P →ₗᵢ[ℝ] ℝ³ := Q.subtypeₗᵢ.comp e.toLinearIsometry
  refine ⟨L.extend, ?_⟩
  ext y
  constructor
  · rintro ⟨x, ⟨hx1, hxP⟩, rfl⟩
    refine ⟨by simpa using hx1, ?_⟩
    have : L.extend x = L ⟨x, hxP⟩ := L.extend_apply ⟨x, hxP⟩
    rw [SetLike.mem_coe, this]
    exact (e ⟨x, hxP⟩).2
  · rintro ⟨hy1, hyQ⟩
    refine ⟨(e.symm ⟨y, hyQ⟩ : P), ⟨?_, (e.symm ⟨y, hyQ⟩).2⟩, ?_⟩
    · simp only [mem_sphere_iff_norm, sub_zero] at hy1 ⊢
      show ‖e.symm ⟨y, hyQ⟩‖ = 1
      rw [LinearIsometryEquiv.norm_map]
      simpa using hy1
    · rw [L.extend_apply]
      simp [L]

/-- Sanity check: the hypothesis of `scottish_book_84` is satisfiable. For the closed unit ball
and its centre, any two sections through the centre are great circles, related by a rotation. -/
@[category test, AMS 52]
theorem scottish_book_84.test_hypothesis_ball (P Q : Submodule ℝ (ℝ³))
    (hP : finrank ℝ P = 2) (hQ : finrank ℝ Q = 2) :
    Set.ProjectivelyEquivalent ℝ
      (frontier (Metric.closedBall (0 : ℝ³) 1) ∩
        (AffineSubspace.mk' (0 : ℝ³) P : Set (ℝ³)))
      (frontier (Metric.closedBall (0 : ℝ³) 1) ∩
        (AffineSubspace.mk' (0 : ℝ³) Q : Set (ℝ³))) := by
  have hmk : ∀ R : Submodule ℝ (ℝ³),
      (AffineSubspace.mk' (0 : ℝ³) R : Set (ℝ³)) = R := by
    intro R; ext x; simp [AffineSubspace.mem_mk']
  rw [frontier_closedBall _ one_ne_zero, hmk, hmk]
  obtain ⟨U, hU⟩ := exists_linearIsometry_image_sphere_inter P Q hP hQ
  have hinj : Function.Injective U := U.injective
  let A : ℝ³ ≃ₗ[ℝ] ℝ³ :=
    LinearEquiv.ofInjectiveEndo U.toLinearMap hinj
  have := Set.ProjectivelyEquivalent.image_affineEquiv A.toAffineEquiv
    (Metric.sphere 0 1 ∩ (P : Set (ℝ³)))
  convert this using 1
  rw [← hU]
  rfl

/-- Sanity check: the hypothesis of `scottish_book_84.variants.affinely_equivalent` is
satisfiable: for the closed unit ball and its centre, a rotation maps any section onto any other. -/
@[category test, AMS 52]
theorem scottish_book_84.test_hypothesis_ball_affine (P Q : Submodule ℝ (ℝ³))
    (hP : finrank ℝ P = 2) (hQ : finrank ℝ Q = 2) :
    ∃ g : ℝ³ ≃ᵃ[ℝ] ℝ³,
      g '' (frontier (Metric.closedBall (0 : ℝ³) 1) ∩
        (AffineSubspace.mk' (0 : ℝ³) P : Set (ℝ³))) =
      frontier (Metric.closedBall (0 : ℝ³) 1) ∩
        (AffineSubspace.mk' (0 : ℝ³) Q : Set (ℝ³)) := by
  have hmk : ∀ R : Submodule ℝ (ℝ³),
      (AffineSubspace.mk' (0 : ℝ³) R : Set (ℝ³)) = R := by
    intro R; ext x; simp [AffineSubspace.mem_mk']
  rw [frontier_closedBall _ one_ne_zero, hmk, hmk]
  obtain ⟨U, hU⟩ := exists_linearIsometry_image_sphere_inter P Q hP hQ
  exact ⟨(LinearEquiv.ofInjectiveEndo U.toLinearMap U.injective).toAffineEquiv, hU⟩

/-- Sanity check: the conclusion of `scottish_book_84` holds for the unit ball. -/
@[category test, AMS 52]
theorem scottish_book_84.test_conclusion_ball :
    ∃ f : ℝ³ ≃ᵃ[ℝ] ℝ³,
      frontier (Metric.closedBall (0 : ℝ³) 1) = f '' Metric.sphere 0 1 :=
  ⟨AffineEquiv.refl ℝ _, by rw [frontier_closedBall _ one_ne_zero]; simp⟩

/-- Sanity check: projective equivalence is not trivial (a point is not projectively
equivalent to a pair of points). -/
@[category test, AMS 51]
theorem scottish_book_84.test_nontrivial :
    ¬ Set.ProjectivelyEquivalent ℝ ({0} : Set (ℝ³))
      {0, EuclideanSpace.single 0 1} := by
  refine Set.ProjectivelyEquivalent.not_singleton_pair ?_
  intro h
  have := congrArg (fun v : ℝ³ ↦ v 0) h
  simp at this

end ScottishBook84
