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
# Scottish Book Problem 105 (Schauder)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problems 104 and 105,
  p. 189 (no commentary on Problem 105).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 105,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- S. Mazur, J. Schauder, *Über ein Prinzip in der Variationsrechnung*, C. R. Congr. Internat.
  Math. Oslo 1936, vol. 2, p. 65 (1937); JFM 63.0490.02.
- [HvdM05] S. Hildebrandt, H. von der Mosel, *Conformal representation of surfaces, and
  Plateau's problem for Cartan functionals*, Riv. Mat. Univ. Parma (7) 4* (2005), 1–43 (survey;
  page numbers below refer to the preprint SFB 611 Bonn no. 234).

*Status.* Partly settled; the regular case recorded below is open as far as we know. The 2015
edition prints the entry without commentary. Existence of a minimiser in the class the entry allows
(maps absolutely continuous in the sense of Tonelli, today `H^{1,2}` maps of the disc with the
Plateau boundary condition) is classical for continuous integrands, positively homogeneous of degree
one, convex and bounded above and below by multiples of `‖w‖`, also when `f` depends on `x, y, z`:
according to [HvdM05], pp. 2–3, McShane (1933–1935) treated `f` depending on `w` only, and Sigalov,
Cesari and Danskin (1950s) the general case, with simpler proofs by Morrey (1961) and Reshetnyak
(1962); conformally parametrised minimisers are due to Hildebrandt and von der Mosel [HvdM05, Thm.
2.4]. In this parametric setting (maps of the disc in `H^{1,2}`, conformally parametrised) higher
regularity is known only for integrands with a perfect dominance function: then conformally
parametrised minimisers bounded by a `C⁴` curve are `C^{1,α}` up to the boundary [HvdM05, Thm. 6.10,
p. 36]. For general elliptic integrands the authors list regularity as an open question [HvdM05, §7,
Question 3; see also Questions 2 and 4]. Other classes of competitors (currents, embedded discs)
have stronger results from geometric measure theory, which [HvdM05, §7] mentions (Almgren, Schoen,
Simon; White), but minimisers in those classes need not be minimisers among maps of the disc (an
example of J. Taylor, [HvdM05, §7]). The statement below (a `C¹` minimiser with exactly the
prescribed boundary values) belongs to this regular case, so `research open` records that we know no
answer in this generality. We found no later general regularity theorem (we checked only titles of
later papers citing [HvdM05]).

*The entry.* Problem 104 asks for the existence of a minimiser of a regular non-parametric double
integral `∬ f(x, y, z, p, q) dx dy` among sufficiently smooth functions with prescribed boundary
values, under a coercivity condition on `f`. Problem 105 asks for a minimising system
`x(u, v), y(u, v), z(u, v)` of the corresponding parametric problem `∬ f(x, y, z, X, Y, Z) du dv`,
where `X, Y, Z` are the `2 × 2` Jacobian minors, i.e. the components of the cross product
`r_u × r_v` of `r = (x, y, z)`. The entry adds that Mazur and Schauder solved the case where `f`
does not depend on `x, y, z` (even without conditions analogous to Problem 104), but only in the
class of functions absolutely continuous in the sense of Tonelli, and that even this case was not
solved for sufficiently regular functions.

*Reading (modelling choices; the entry does not spell out the conditions).*
- Parameter domain: the closed unit disc `D ⊆ ℝ²`; admissible maps: `C¹` maps `ℝ² → ℝ³` (so `C¹` up
  to the boundary of `D`) with the prescribed boundary values `φ` on the unit circle, as in
  Problem 104 ("which assume the same values on the boundary").
- Boundary datum: `φ` of class `C²`, injective on the circle, with non-vanishing tangential
  derivative there (a smooth embedded closed curve together with a fixed regular parametrisation).
- Integrand: `f(x, w)` continuous, positively homogeneous of degree one in `w` (the standard
  requirement making the parametric integral independent of the parametrisation), coercive
  (`f(x, w) ≥ m ‖w‖` with `m > 0`, the parametric analogue of the coercivity in Problem 104; called
  "positive definite" in the later literature on parametric double integrals), elliptic in the
  usual parametric sense (`w ↦ f(x, w) - m ‖w‖` convex), and of class `C²` away from `w = 0`.
  Coercivity is not implied by the other conditions and cannot be dropped: for
  `f(x, w) = ‖w‖ + ⟨x, w⟩` (homogeneous and elliptic) gluing in spheres of radius `R` traversed with
  degree `-1` lowers the integral by about `4πR³ - 4πR²`, so there is no minimiser.
These choices are ours. Since `f(x, 0) = 0`, a thin collar mapped into the boundary curve costs
nothing, so the infimum with fixed boundary values equals the infimum in the Plateau class; the
question is whether it is attained by a `C¹` map with exactly the values `φ` on the circle (boundary
regularity of the minimiser, no boundary branch points). The Plateau-type boundary condition
(only the trace curve prescribed, the parametrisation free) is a natural alternative reading that
is not formalised here; for it the existence part is the classical result quoted under *Status*.
-/

@[expose] public section

namespace ScottishBook105

open MeasureTheory

/-- The closed unit disc in `ℝ²`, the parameter domain. -/
abbrev Disc : Set (EuclideanSpace ℝ (Fin 2)) := Metric.closedBall 0 1

/-- The unit circle in `ℝ²`, the boundary of the parameter domain. -/
abbrev Circle : Set (EuclideanSpace ℝ (Fin 2)) := Metric.sphere 0 1

/-- The vector `(X, Y, Z)` of `2 × 2` Jacobian minors of `r` at `p`, i.e. `r_u × r_v`. -/
noncomputable def minors (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (p : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 3) :=
  WithLp.toLp 2 (crossProduct (fderiv ℝ r p (EuclideanSpace.single 0 1)).ofLp
    (fderiv ℝ r p (EuclideanSpace.single 1 1)).ofLp)

/-- The parametric double integral `∬_D f(r, r_u × r_v) du dv`. -/
noncomputable def paramIntegral
    (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ)
    (r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : ℝ :=
  ∫ p in Disc, f (r p) (minors r p)

/-- Conditions on a parametric integrand `f(x, w)`: continuity, `C²` for `w ≠ 0`, positive
homogeneity of degree one in `w`, coercivity (`f(x, w) ≥ m ‖w‖` with `m > 0`), and ellipticity
(`w ↦ f(x, w) - m ‖w‖` convex). -/
structure IsEllipticParametric (f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ) :
    Prop where
  continuous : Continuous (Function.uncurry f)
  contDiffOn : ContDiffOn ℝ 2 (Function.uncurry f) {xw | xw.2 ≠ 0}
  homogeneous : ∀ x w, ∀ t : ℝ, 0 < t → f x (t • w) = t * f x w
  coercive : ∃ m > 0, ∀ x w, m * ‖w‖ ≤ f x w
  elliptic : ∃ m > 0, ∀ x, ConvexOn ℝ Set.univ (fun w ↦ f x w - m * ‖w‖)

/-- Conditions on the boundary datum: `φ` is `C²`, injective on the unit circle, and its
tangential derivative along the circle does not vanish. -/
structure IsRegularBoundary (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop where
  contDiff : ContDiff ℝ 2 φ
  injOn : Set.InjOn φ Circle
  immersion : ∀ p ∈ Circle,
    fderiv ℝ φ p (WithLp.toLp 2 ![-(p.ofLp 1), p.ofLp 0]) ≠ 0

/-- `r` is admissible for the boundary datum `φ`: `C¹` with boundary values `φ` on the circle. -/
def Admissible (φ r : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3)) : Prop :=
  ContDiff ℝ 1 r ∧ Set.EqOn r φ Circle

/--
Does the parametric variational problem `∬_D f(x, y, z, X, Y, Z) du dv` have a minimiser in the
class of sufficiently regular (here `C¹`) maps with prescribed boundary values, for every elliptic
parametric integrand `f` and every regular boundary datum `φ`?

Partly settled, regular case open as far as we know (see the module docstring); reading and
conditions are ours.
-/
@[category research open, AMS 49 53]
theorem scottish_book_105 :
    ∀ f : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3) → ℝ, IsEllipticParametric f →
      ∀ φ, IsRegularBoundary φ →
        ∃ r₀, Admissible φ r₀ ∧ ∀ r, Admissible φ r → paramIntegral f r₀ ≤ paramIntegral f r := by
  sorry

/--
The case singled out by the entry: the integrand does not depend on the point `(x, y, z)`. Mazur
and Schauder solved it in the class of functions absolutely continuous in the sense of Tonelli;
according to the entry it was not solved for sufficiently regular functions. A special case of
`scottish_book_105`.
-/
@[category research open, AMS 49 53]
theorem scottish_book_105.variants.autonomous :
    ∀ F : EuclideanSpace ℝ (Fin 3) → ℝ, IsEllipticParametric (fun _ ↦ F) →
      ∀ φ, IsRegularBoundary φ →
        ∃ r₀, Admissible φ r₀ ∧
          ∀ r, Admissible φ r → paramIntegral (fun _ ↦ F) r₀ ≤ paramIntegral (fun _ ↦ F) r := by
  sorry

/-- Sanity check: the boundary datum itself is admissible, so the class of competitors is
nonempty. -/
@[category test, AMS 49]
theorem admissible_self (φ : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3))
    (hφ : IsRegularBoundary φ) : Admissible φ φ :=
  ⟨hφ.contDiff.of_le (by norm_num), fun _ _ ↦ rfl⟩

/-- Sanity check: the area integrand `f(x, w) = ‖w‖` satisfies the conditions on `f`, so the class
of integrands is nonempty (for it the problem is a fixed-boundary-values Plateau problem). -/
@[category test, AMS 49]
theorem isEllipticParametric_area :
    IsEllipticParametric (fun (_ w : EuclideanSpace ℝ (Fin 3)) ↦ ‖w‖) where
  continuous := continuous_norm.comp continuous_snd
  contDiffOn := by
    intro xw hxw
    exact ((contDiffAt_norm ℝ hxw).comp xw contDiffAt_snd).contDiffWithinAt
  homogeneous := fun x w t ht ↦ by simp [norm_smul, abs_of_pos ht]
  coercive := ⟨1, one_pos, fun x w ↦ by simp⟩
  elliptic := ⟨1 / 2, by norm_num, fun x ↦ by
    have : (fun w : EuclideanSpace ℝ (Fin 3) ↦ ‖w‖ - 1 / 2 * ‖w‖) = fun w ↦ (1 / 2 : ℝ) • ‖w‖ := by
      ext w; simp; ring
    rw [this]
    exact (convexOn_norm convex_univ).smul (by norm_num)⟩

/-- The flat boundary datum `φ(p) = (p₀, p₁, 0)`. -/
noncomputable def flatBoundary : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (EuclideanSpace.proj 0).smulRight (EuclideanSpace.single 0 1) +
  (EuclideanSpace.proj 1).smulRight (EuclideanSpace.single 1 1)

/-- Sanity check: the flat boundary datum is regular, so the class of boundary data is
nonempty. -/
@[category test, AMS 49]
theorem isRegularBoundary_flat : IsRegularBoundary flatBoundary where
  contDiff := flatBoundary.contDiff
  injOn := by
    intro p _ q _ h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp [flatBoundary] at h0 h1
    ext i; fin_cases i <;> simp [h0, h1]
  immersion := by
    intro p hp
    rw [flatBoundary.fderiv]
    intro h
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 0) h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 3) ↦ v 1) h
    simp [flatBoundary] at h0 h1
    have : ‖p‖ = 1 := by simpa using hp
    rw [EuclideanSpace.norm_eq] at this
    simp [Fin.sum_univ_two, h0, h1] at this

end ScottishBook105
