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
# Scottish Book Problem 53 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 53, p. 130
  (no commentary).
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 53 and its
  addendum, [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).

*The entry.* A surface element `C` (a one-to-one continuous image of a disc) has the property: for
every `ε > 0` there is `δ > 0` such that any two points of `C` at distance less than `δ` can be joined
by an arc in `C` of length less than `ε`. Show that `C` has finite area and almost everywhere a
tangent plane.

*Addendum* (signed Mazur, August 1, 1935). There is a surface element of the form `z = f(x, y)`,
`0 ≤ x, y ≤ 1`, with the above property but without finite area.

*Status: solved, negative answer,* by the addendum in the Book itself. The Book states the example
without a construction, and the 2015 edition adds no commentary; we did not search the literature
for a published construction. Infinite area of such an example can also be derived from Tonelli's
characterization of the continuous functions whose graphs have finite Lebesgue area (not formalised
here). The part about tangent planes is not refuted by the addendum (our example is Lipschitz away
from `y = 0`, so it has tangent planes almost everywhere on the square); with infinite area,
"almost everywhere" on the surface is also ambiguous, so that part is not stated here. A
machine-checked proof with a construction of our own (saw teeth of amplitude `2⁻ᵏ / 2` in the
horizontal strips `2⁻⁽ᵏ⁺¹⁾ < y < 2⁻ᵏ`) is in `Funktor/ScottishBook53.lean`.

*Formalisation.*
- The main statement is the addendum: it is not true that every continuous `f` on the unit square
  whose graph has Banach's property has a graph of finite area. The graph of a continuous function
  on the square is a surface element, so this refutes the "finite area" part of the entry.
- "Area" is `MeasureTheory.lebesgueGraphArea` (library file
  `FormalConjecturesForMathlib/MeasureTheory/Integral/LebesgueArea.lean`): the infimum, over
  sequences of Lipschitz functions converging to `f` uniformly on the square, of the limit inferior
  of `∫ √(1 + ‖∇φₙ‖²)`. It depends only on the values of `f` on the square. Its equality with
  Lebesgue's area defined by polyhedra is not formalised. For the negative answer only one
  inequality is needed: approximating polyhedra that are graphs of piecewise affine functions are
  Lipschitz, so infinite `lebesgueGraphArea` gives infinite area in that sense too.
- The entry asks for arcs; we ask for curves `γ : [0, 1] → C` (continuous, not necessarily
  injective) of length `eVariationOn γ [0, 1] < ε`. The two conditions are equivalent: every curve
  contains an arc with the same endpoints, inside its image and of no greater length.
-/

@[expose] public section

open MeasureTheory Set

namespace ScottishBook53

/-- The unit square `[0, 1]²` in the Euclidean plane. -/
def unitSquare : Set (EuclideanSpace ℝ (Fin 2)) := {p | p 0 ∈ Icc 0 1 ∧ p 1 ∈ Icc 0 1}

/-- The point `(x, y, f(x, y))` of the graph of `f` over `p = (x, y)`. -/
noncomputable def graphPt (f : EuclideanSpace ℝ (Fin 2) → ℝ) (p : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 3) :=
  !₂[p 0, p 1, f p]

/-- Banach's property of a set `C ⊆ ℝ³`: for every `ε > 0` there is `δ > 0` such that any two points
of `C` at distance less than `δ` are joined by a curve in `C` of length less than `ε`. -/
def ShortArcs (C : Set (EuclideanSpace ℝ (Fin 3))) : Prop :=
  ∀ ε > (0 : ℝ), ∃ δ > (0 : ℝ), ∀ a ∈ C, ∀ b ∈ C, dist a b < δ →
    ∃ γ : ℝ → EuclideanSpace ℝ (Fin 3), ContinuousOn γ (Icc 0 1) ∧ γ 0 = a ∧ γ 1 = b ∧
      MapsTo γ (Icc 0 1) C ∧ eVariationOn γ (Icc 0 1) < ENNReal.ofReal ε

/--
The answer is negative (addendum by Mazur, 1935): some continuous surface `z = f(x, y)` over the unit
square has Banach's short-arc property but infinite Lebesgue area.
-/
@[category research solved, AMS 26 28]
theorem scottish_book_53 :
    ¬ ∀ f : EuclideanSpace ℝ (Fin 2) → ℝ, ContinuousOn f unitSquare →
      ShortArcs (graphPt f '' unitSquare) → lebesgueGraphArea unitSquare f < ⊤ := by
  sorry

/-- Sanity check: horizontal planes have the short-arc property (straight segments). -/
@[category test, AMS 26 28]
theorem scottish_book_53.test_const_shortArcs (c : ℝ) :
    ShortArcs (graphPt (fun _ ↦ c) '' unitSquare) := by
  intro ε hε
  refine ⟨ε, hε, ?_⟩
  rintro _ ⟨p, hp, rfl⟩ _ ⟨q, hq, rfl⟩ hab
  set a := graphPt (fun _ ↦ c) p
  set b := graphPt (fun _ ↦ c) q
  have hlip : LipschitzWith ‖b - a‖₊ (fun t : ℝ ↦ a + t • (b - a)) := by
    refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
    rw [dist_eq_norm, dist_eq_norm, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs, coe_nnnorm, mul_comm]
  refine ⟨fun t ↦ a + t • (b - a), hlip.continuous.continuousOn, by simp, by simp, ?_, ?_⟩
  · intro t ht
    refine ⟨p + t • (q - p), ?_, ?_⟩
    · obtain ⟨⟨hp0, hp0'⟩, hp1, hp1'⟩ := hp
      obtain ⟨⟨hq0, hq0'⟩, hq1, hq1'⟩ := hq
      obtain ⟨ht0, ht1⟩ := ht
      refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> simp only [PiLp.add_apply, PiLp.smul_apply, PiLp.sub_apply,
        smul_eq_mul] <;> nlinarith [mul_nonneg ht0 (sub_nonneg.2 ht1)]
    · ext i
      fin_cases i <;> simp [a, b, graphPt]
  · have h1 := hlip.lipschitzOnWith (s := univ) |>.comp_eVariationOn_le (g := id)
      (s := Icc (0 : ℝ) 1) (mapsTo_univ _ _)
    have h2 : eVariationOn (id : ℝ → ℝ) (Icc 0 1) = ENNReal.ofReal 1 := by
      have := (monotone_id.monotoneOn (Icc (0 : ℝ) 1)).eVariationOn_eq
        (a := 0) (b := 1) (by simp) (by simp)
      rwa [inter_self, id, id, sub_zero] at this
    calc eVariationOn (fun t : ℝ ↦ a + t • (b - a)) (Icc 0 1)
        ≤ ‖b - a‖₊ * eVariationOn (id : ℝ → ℝ) (Icc 0 1) := h1
      _ = ENNReal.ofReal (dist a b) := by
        rw [h2, ENNReal.ofReal_one, mul_one, dist_comm, dist_eq_norm, ← coe_nnnorm,
          ENNReal.ofReal_coe_nnreal]
      _ < ENNReal.ofReal ε := (ENNReal.ofReal_lt_ofReal_iff hε).2 hab

/-- Sanity check: the unit square has area `1`. -/
@[category test, AMS 28]
theorem scottish_book_53.test_volume_unitSquare : volume unitSquare = 1 := by
  have hs : unitSquare = (WithLp.ofLp : EuclideanSpace ℝ (Fin 2) → Fin 2 → ℝ) ⁻¹'
      Icc (fun _ ↦ 0) (fun _ ↦ 1) := by
    ext p
    simp only [unitSquare, mem_ofPred_eq, mem_preimage, mem_Icc, Pi.le_def, Fin.forall_fin_two]
    tauto
  rw [hs, (PiLp.volume_preserving_ofLp (Fin 2)).measure_preimage measurableSet_Icc.nullMeasurableSet,
    Real.volume_Icc_pi]
  simp

/-- Sanity check: horizontal planes over the unit square have finite Lebesgue area, so together
with `test_const_shortArcs` the universal claim is not false for a trivial reason. -/
@[category test, AMS 28]
theorem scottish_book_53.test_const_area (c : ℝ) :
    lebesgueGraphArea unitSquare (fun _ ↦ c) < ⊤ := by
  rw [lebesgueGraphArea_const, scottish_book_53.test_volume_unitSquare]
  exact ENNReal.one_lt_top

end ScottishBook53
