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
# Scottish Book Problem 114 (Auerbach, Ulam)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 114, pp. 206–207,
  with a remark: the answer is no, by the work of A. Calder cited below.
- A. Calder, *For n > 1 any map Rⁿ → Sⁿ is uniformly homotopic to a constant*, Indag. Math. 34
  (1972), 32–36.
- A. Calder, *Uniformly trivial maps into spheres*, Bull. Amer. Math. Soc. 81 (1975), 189–191.
- A. Calder, *Uniform homotopy*, Fund. Math. 102 (1979), 91–99 (definitions (1.2)–(1.6) on p. 92;
  the introduction, p. 91, states that a map from a finite dimensional normal space into an
  `n`-sphere, `n > 1`, is uniformly homotopic to a constant if and only if it is null homotopic).

*The entry.* The circle can be approximated by a one-to-one continuous image of a half line in an
essential way: the degree of the map obtained by projecting the half line centrally onto the
circle is `+∞`, and the circle is the set of condensation points of the image (a spiral winding
onto the circle). Can the sphere in `ℝ³` be approximated in the same way by a one-to-one
continuous image of the plane?

*Reading (our modelling choices).* For a map of the plane into the sphere the degree `+∞` of the
entry has no direct meaning. Following Mauldin's remark, which answers the question by Calder's
theorem, we read "essential" as: the central projection `x ↦ f x / ‖f x‖` of the image onto the
sphere is not *uniformly homotopic* to a constant map, in Calder's sense. His definition (1.2) asks
that the homotopy extend to the Stone–Čech compactification; for a compact metric target, such as
the sphere, it is equivalent to (1.3), which we use: there is a homotopy
`H : X × [0, 1] → Y` whose paths `t ↦ H (x, t)` are equicontinuous uniformly in `x` (for every
`ε > 0` there is `δ > 0` with `|t - t'| < δ → dist (H (x, t)) (H (x, t')) < ε` for all `x`). The
homotopy must stay in the sphere. For the half line this reading extends the entry: a map of the
half line into the circle is uniformly homotopic to a constant exactly when its angle (a lift to
`ℝ`) is bounded, so degree `+∞` (angle tending to `+∞`) is a special case of "not uniformly
trivial"; the spiral of the entry satisfies it (`scottish_book_114.variants.circle`). The set of
condensation points is the set of cluster points of `f` at infinity
(`MapClusterPt y (cocompact _) f`); the image of `f` may meet the sphere. The centre of projection
is the centre `0` of the unit sphere; the projection is defined because `f` avoids `0` (forced by
the condition on `g` below). These choices are ours.

*Answer.* No (Mauldin's remark). In fact every continuous map `ℝⁿ → Sⁿ`, `n > 1`, is uniformly
homotopic to a constant (Calder 1972, `scottish_book_114.variants.calder`), so the essential
condition already fails, whatever the injectivity and condensation conditions.
-/

@[expose] public section

namespace ScottishBook114

open Filter Set

/-- Calder's *uniform homotopy* in the form (1.3), (1.5) of Fund. Math. 102 (1979), equivalent to
his definition (1.2) when `Y` is compact metric (here: a sphere): `f` and `g` are uniformly
homotopic if there is a homotopy `H : X × [0, 1] → Y` from `f` to `g` whose paths `t ↦ H (x, t)`
form a uniformly equicontinuous family (indexed by `x : X`). -/
def UniformlyHomotopic {X Y : Type*} [TopologicalSpace X] [UniformSpace Y] (f g : X → Y) :
    Prop :=
  ∃ H : X × unitInterval → Y, Continuous H ∧ (∀ x, H (x, 0) = f x) ∧ (∀ x, H (x, 1) = g x) ∧
    UniformEquicontinuous fun x t ↦ H (x, t)

/--
Can the unit sphere of `ℝ³` be approximated, as the circle by a spiral, by a one-to-one continuous
image of the plane in an essential way: a continuous injective `f : ℝ² → ℝ³` whose cluster set at
infinity is the sphere and whose central projection onto the sphere is not uniformly homotopic to
a constant map? No: Calder's theorem, see Mauldin's remark (2nd ed., p. 207).
-/
@[category research solved, AMS 54 55]
theorem scottish_book_114 :
    ¬ ∃ f : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 3),
      Continuous f ∧ Function.Injective f ∧
      {y | MapClusterPt y (cocompact _) f} = Metric.sphere 0 1 ∧
      ∃ g : EuclideanSpace ℝ (Fin 2) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
        (∀ x, (g x : EuclideanSpace ℝ (Fin 3)) = ‖f x‖⁻¹ • f x) ∧
        ∀ c, ¬ UniformlyHomotopic g fun _ ↦ c := by
  sorry

/--
Calder's theorem (Indag. Math. 34 (1972)): for `n > 1` every continuous map `ℝⁿ → Sⁿ` is uniformly
homotopic to a constant map. It implies `scottish_book_114` (take `n = 2`).
-/
@[category research solved, AMS 54 55]
theorem scottish_book_114.variants.calder (n : ℕ) (hn : 1 < n)
    (g : EuclideanSpace ℝ (Fin n) → Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1)
    (hg : Continuous g) : ∃ c, UniformlyHomotopic g fun _ ↦ c := by
  sorry

/--
The case of the circle stated in the entry, in our reading: a continuous injective image of the
half line `[0, ∞)` in the plane whose cluster set at infinity is the unit circle and whose central
projection onto the circle is not uniformly homotopic to a constant map (e.g. a spiral
`t ↦ (1 + 1 / (1 + t)) (cos t, sin t)`). This checks that the essential condition of
`scottish_book_114` is not void. A standard exercise on lifting paths through `ℝ → S¹`.
-/
@[category textbook, AMS 54 55]
theorem scottish_book_114.variants.circle :
    ∃ f : Ici (0 : ℝ) → EuclideanSpace ℝ (Fin 2),
      Continuous f ∧ Function.Injective f ∧
      {y | MapClusterPt y (cocompact _) f} = Metric.sphere 0 1 ∧
      ∃ g : Ici (0 : ℝ) → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
        (∀ x, (g x : EuclideanSpace ℝ (Fin 2)) = ‖f x‖⁻¹ • f x) ∧
        ∀ c, ¬ UniformlyHomotopic g fun _ ↦ c := by
  sorry

/-- Sanity check: every map is uniformly homotopic to itself (the constant homotopy). -/
@[category test, AMS 54]
theorem UniformlyHomotopic.refl {X Y : Type*} [TopologicalSpace X] [UniformSpace Y] {f : X → Y}
    (hf : Continuous f) : UniformlyHomotopic f f :=
  ⟨fun p ↦ f p.1, hf.comp continuous_fst, fun _ ↦ rfl, fun _ ↦ rfl,
    fun _ hU ↦ Eventually.of_forall fun _ _ ↦ refl_mem_uniformity hU⟩

end ScottishBook114
