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
# Scottish Book Problem 50 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 50, p. 127, with
  the second edition commentary by A. S. Kechris, pp. 127–129.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 50,
  [OSTI 7218289](https://www.osti.gov/servlets/purl/7218289).
- R. Dougherty, A. S. Kechris, *The complexity of antidifferentiation*, Adv. Math. 88 (1991),
  145–169.
- R. A. Gordon, *The Integrals of Lebesgue, Denjoy, Perron, and Henstock*, Graduate Studies in
  Mathematics 4, Amer. Math. Soc. (1994), Chapter 7 (the Denjoy integral, cited in the commentary)
  and Chapter 11 (equivalence of the Denjoy, Perron and Henstock integrals).

*The entry.* Banach asks to prove that the Denjoy integral is not a Baire functional in the space
of measurable functions. The 1977 report prints "is a Baire functional"; the 2015 edition adds an
editor's note that the word "not" was left out.

*Status.* Kechris's commentary calls the formulation vague, gives a precise interpretation and
explains how the results of Dougherty and Kechris (1991) answer it positively: the Denjoy integral
`I : DI → ℝ` is not a Borel function (equivalently, not of any Baire class) on the space `DI` of
Denjoy integrable functions. The argument: the map sending a pointwise convergent sequence of
continuous functions to the class of its limit is Borel; composing with `I` on the sequences whose
limit is a derivative would make a set Borel which Dougherty and Kechris prove is not. The
commentary also records (Ajtai, unpublished) that `DI` is coanalytic and that preimages of open sets
under `I` are both analytic and coanalytic in `DI`. None of this is formalised here.

*Formalisation (Kechris's interpretation).*
- `S` is the space of Lebesgue measurable functions on `[0, 1]` modulo equality a.e., with the
  metric `d(f, g) = ∫₀¹ |f - g| / (1 + |f - g|)` of the commentary (library:
  `MeasureTheory.L0`), and its Borel σ-algebra. Functions on `ℝ` modulo equality a.e. on `[0, 1]`
  are the same as functions on `[0, 1]` modulo equality a.e.
- The Denjoy integral (in the restricted sense, the one which recovers the primitive of every
  derivative) coincides on compact intervals with the Perron and the Henstock–Kurzweil integral
  (Gordon 1994, Chapter 11). We use the Henstock–Kurzweil integral of Mathlib's box integrals
  (`BoxIntegral.IntegrationParams.Henstock`) on the box `[0, 1] ⊆ ℝ¹`.
- `DI` is the set of classes whose canonical representative is Henstock–Kurzweil integrable on
  `[0, 1]`, and `I` maps such a class to the integral. Henstock–Kurzweil integrability and the
  integral do not depend on the representative (Mathlib's `BoxIntegral.HasIntegral.congr_ae`;
  test `hasIntegral_congr` below), so these are Kechris's `DI` and `I`. The property of the Denjoy
  integral used in the commentary (it recovers the primitive of every derivative) is proved for this
  encoding (test `hasIntegral_of_hasDerivWithinAt`).
- `DI` carries the subspace σ-algebra of the Borel σ-algebra of `S`, which is the Borel σ-algebra
  of the subspace topology.
- The main statement is "`I` is not Borel"; the variant `not_baire_class` is the literal "`I` is
  not of a Baire class", with the Baire class defined inductively (smallest class containing the
  continuous functions and closed under pointwise limits of sequences). On a metrisable space the
  two are equivalent (Lebesgue–Hausdorff); the implication used here, Baire class ⇒ Borel, is
  proved below (`IsBaireFunction.measurable`), so the variant follows from the main statement.
-/

@[expose] public section

namespace ScottishBook50

open MeasureTheory BoxIntegral Filter Topology

/-- The unit interval as a box in `ℝ¹ = Fin 1 → ℝ`. -/
def unitBox : Box (Fin 1) := ⟨fun _ ↦ 0, fun _ ↦ 1, fun _ ↦ zero_lt_one⟩

/-- `f` is Henstock–Kurzweil (equivalently, Denjoy in the restricted sense) integrable on
`[0, 1]`. -/
def IsDenjoyIntegrable (f : ℝ → ℝ) : Prop :=
  BoxIntegral.Integrable unitBox IntegrationParams.Henstock (fun x : Fin 1 → ℝ ↦ f (x 0))
    BoxAdditiveMap.volume

/-- The definite Denjoy (= Henstock–Kurzweil) integral `∫₀¹ f`. -/
noncomputable def denjoyIntegral (f : ℝ → ℝ) : ℝ :=
  BoxIntegral.integral unitBox IntegrationParams.Henstock (fun x : Fin 1 → ℝ ↦ f (x 0))
    BoxAdditiveMap.volume

/-- The space `S` of Lebesgue measurable functions on `[0, 1]` modulo equality a.e., with the
metric `d(f, g) = ∫₀¹ |f - g| / (1 + |f - g|)` of convergence in measure. -/
abbrev S : Type := L0 ℝ (volume.restrict (Set.Icc (0 : ℝ) 1))

noncomputable instance : MeasurableSpace S := borel S

instance : BorelSpace S := ⟨rfl⟩

/-- The set `DI ⊆ S` of classes of Denjoy integrable functions. -/
def DI : Set S := {F | IsDenjoyIntegrable F}

/-- The Denjoy integral `I : DI → ℝ`, `I([f]) = ∫₀¹ f`. -/
noncomputable def I (F : DI) : ℝ := denjoyIntegral (F : S)

/-- The Baire class of functions `X → ℝ`: the smallest class containing the continuous functions
and closed under pointwise limits of sequences. -/
inductive IsBaireFunction {X : Type*} [TopologicalSpace X] : (X → ℝ) → Prop
  | of_continuous {f : X → ℝ} : Continuous f → IsBaireFunction f
  | of_tendsto {f : X → ℝ} (g : ℕ → X → ℝ) : (∀ n, IsBaireFunction (g n)) →
      (∀ x, Tendsto (fun n ↦ g n x) atTop (𝓝 (f x))) → IsBaireFunction f

/--
The Denjoy integral `I : DI → ℝ` is not a Borel function on the space `DI` of Denjoy integrable
functions on `[0, 1]` (classes modulo equality a.e., with the topology of convergence in measure).

Kechris's interpretation (Mauldin 2015, pp. 127–129); answered by Dougherty and Kechris (1991).
-/
@[category research solved, AMS 3 26 28]
theorem scottish_book_50 : ¬ Measurable I := by
  sorry

/--
The literal form of Banach's question: the Denjoy integral is not a function of a Baire class on
`DI` (equivalent to `scottish_book_50` by the Lebesgue–Hausdorff theorem; it follows from it by
`IsBaireFunction.measurable`).
-/
@[category research solved, AMS 3 26 28]
theorem scottish_book_50.variants.not_baire_class : ¬ IsBaireFunction I := by
  sorry

/-- Functions of a Baire class are Borel (for real-valued functions on any topological space with
open sets measurable). -/
@[category test, AMS 26 28]
theorem IsBaireFunction.measurable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] {f : X → ℝ} (hf : IsBaireFunction f) : Measurable f := by
  induction hf with
  | of_continuous h => exact h.measurable
  | of_tendsto g _ hlim ih => exact measurable_of_tendsto_metrizable ih (tendsto_pi_nhds.2 hlim)

/-- Sanity check: Henstock–Kurzweil integrability on `[0, 1]` and the integral do not depend on the
representative modulo equality a.e. on `[0, 1]`; so `DI` and `I` are well defined on classes. -/
@[category test, AMS 26 28]
theorem hasIntegral_congr {f g : ℝ → ℝ} (h : f =ᵐ[volume.restrict (Set.Icc (0 : ℝ) 1)] g)
    {y : ℝ} (hf : HasIntegral unitBox IntegrationParams.Henstock (fun x : Fin 1 → ℝ ↦ f (x 0))
      BoxAdditiveMap.volume y) :
    HasIntegral unitBox IntegrationParams.Henstock (fun x : Fin 1 → ℝ ↦ g (x 0))
      BoxAdditiveMap.volume y := by
  refine hf.congr_ae ?_ rfl
  have h1 : ∀ᵐ x ∂volume, x ∈ Set.Icc (0 : ℝ) 1 → f x = g x :=
    (ae_restrict_iff' measurableSet_Icc).1 h
  have h2 : ∀ᵐ y : Fin 1 → ℝ ∂volume, y 0 ∈ Set.Icc (0 : ℝ) 1 → f (y 0) = g (y 0) :=
    (volume_preserving_funUnique (Fin 1) ℝ).quasiMeasurePreserving.ae h1
  show ∀ᵐ x ∂(volume.restrict (unitBox : Set (Fin 1 → ℝ))), f (x 0) = g (x 0)
  rw [ae_restrict_iff' unitBox.measurableSet_coe]
  filter_upwards [h2] with y hy hyI
  refine hy ?_
  have := (Box.mem_coe unitBox).1 hyI 0
  exact ⟨this.1.le, this.2⟩

/-- Sanity check: the class of a constant `c` lies in `DI` and its integral is `c`; so `DI` is
nonempty and `I` takes every real value. -/
@[category test, AMS 26 28]
theorem const_mem_DI (c : ℝ) :
    (L0.ofAEEqFun (AEEqFun.const ℝ c) : S) ∈ DI ∧
      denjoyIntegral (L0.ofAEEqFun (AEEqFun.const ℝ c) : S) = c := by
  have h0 : HasIntegral unitBox IntegrationParams.Henstock (fun _ : Fin 1 → ℝ ↦ c)
      BoxAdditiveMap.volume c := by
    have := hasIntegral_const (I := unitBox) (l := IntegrationParams.Henstock)
      (vol := (BoxAdditiveMap.volume : Fin 1 →ᵇᵃ (ℝ →L[ℝ] ℝ))) c
    rw [BoxAdditiveMap.volume_apply] at this
    simpa [unitBox] using this
  have h := hasIntegral_congr (g := (L0.ofAEEqFun (AEEqFun.const ℝ c) : S))
    (AEEqFun.coeFn_const ℝ c).symm h0
  exact ⟨h.integrable, h.integral_eq⟩

section Derivative

open Set

/-- The box-additive map `J ↦ F(J.upper 0) - F(J.lower 0)`. -/
noncomputable def increment (F : ℝ → ℝ) : Fin 1 →ᵇᵃ ℝ :=
  BoxAdditiveMap.ofMapSplitAdd (fun J ↦ F (J.upper 0) - F (J.lower 0)) ⊤ (by
    intro J _ i x hx
    classical
    have hi : i = 0 := Subsingleton.elim _ _
    subst hi
    rw [Box.splitLower_def hx, Box.splitUpper_def hx]
    show (F (Function.update J.upper 0 x 0) - F (J.lower 0)) +
      (F (J.upper 0) - F (Function.update J.lower 0 x 0)) = F (J.upper 0) - F (J.lower 0)
    simp only [Function.update_self]
    ring)

@[category test, AMS 26 28]
theorem increment_apply (F : ℝ → ℝ) (J : Box (Fin 1)) :
    increment F J = F (J.upper 0) - F (J.lower 0) := rfl

/-- The length of a box in `ℝ¹`. -/
@[category test, AMS 26 28]
theorem volume_box_toReal (J : Box (Fin 1)) :
    (volume (J : Set (Fin 1 → ℝ))).toReal = J.upper 0 - J.lower 0 := by
  rw [Box.coe_eq_pi, Real.volume_pi_Ioc]
  simp [(J.lower_lt_upper 0).le]

/-- Sanity check, the defining property of the Denjoy integral used in Kechris's argument: if `F` has
derivative `f` at every point of `[0, 1]` (one-sided at the end points), then `f` is
Henstock–Kurzweil integrable on `[0, 1]` with integral `F 1 - F 0`. This holds also for derivatives
which are not Lebesgue integrable, so the encoding is not the Lebesgue integral. -/
@[category test, AMS 26 28]
theorem hasIntegral_of_hasDerivWithinAt {F f : ℝ → ℝ}
    (hF : ∀ x ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (f x) (Icc 0 1) x) :
    HasIntegral unitBox IntegrationParams.Henstock (fun y : Fin 1 → ℝ ↦ f (y 0))
      BoxAdditiveMap.volume (F 1 - F 0) := by
  have key := HasIntegral.of_le_Henstock_of_forall_isLittleO (I := unitBox)
    (f := fun y : Fin 1 → ℝ ↦ f (y 0)) (vol := BoxAdditiveMap.volume) le_rfl
    ((volume : Measure (Fin 1 → ℝ)).toBoxAdditive.restrict _ le_top)
    (fun J ↦ ENNReal.toReal_nonneg) ((increment F).restrict _ le_top) ∅ countable_empty
    (fun _ x hx ↦ absurd hx.2 (notMem_empty x)) ?_
  · convert key using 1
    rw [BoxAdditiveMap.restrict_apply, increment_apply]
    rfl
  intro _ x hx ε hε
  have hx0 : x 0 ∈ Icc (0 : ℝ) 1 := by
    have h := hx.1
    rw [Box.Icc_def] at h
    exact ⟨h.1 0, h.2 0⟩
  have ho := (hasDerivWithinAt_iff_isLittleO.1 (hF _ hx0)).def hε
  rcases Metric.mem_nhdsWithin_iff.1 ho with ⟨δ, hδ, hball⟩
  refine ⟨δ / 2, half_pos hδ, fun J hJ hJx hxJ _ ↦ ?_⟩
  have hJ' := Box.le_iff_bounds.1 hJ
  have ha0 : (0 : ℝ) ≤ J.lower 0 := hJ'.1 0
  have hb1 : J.upper 0 ≤ 1 := hJ'.2 0
  have hxJ' := hxJ
  rw [Box.Icc_def] at hxJ'
  have hax : J.lower 0 ≤ x 0 := hxJ'.1 0
  have hxb : x 0 ≤ J.upper 0 := hxJ'.2 0
  have hab := (J.lower_lt_upper 0).le
  have hmem : ∀ y ∈ Box.Icc J, y 0 ∈ Metric.ball (x 0) δ ∩ Icc (0 : ℝ) 1 := by
    intro y hy
    have hy' := hy
    rw [Box.Icc_def] at hy'
    refine ⟨?_, ⟨ha0.trans (hy'.1 0), (hy'.2 0).trans hb1⟩⟩
    rw [Metric.mem_ball]
    calc dist (y 0) (x 0) ≤ dist y x := dist_le_pi_dist y x 0
      _ ≤ δ / 2 := Metric.mem_closedBall.1 (hJx hy)
      _ < δ := half_lt_self hδ
  have hA := hball (hmem _ J.lower_mem_Icc)
  have hB := hball (hmem _ J.upper_mem_Icc)
  simp only [Set.mem_ofPred_eq, Real.norm_eq_abs, smul_eq_mul] at hA hB
  rw [abs_of_nonpos (a := J.lower 0 - x 0) (by linarith)] at hA
  rw [abs_of_nonneg (a := J.upper 0 - x 0) (by linarith)] at hB
  simp only [BoxAdditiveMap.restrict_apply, increment_apply, BoxAdditiveMap.volume_apply,
    Measure.toBoxAdditive_apply, measureReal_def, volume_box_toReal, Fin.prod_univ_one, smul_eq_mul,
    Real.dist_eq]
  calc _ = |(F (J.lower 0) - F (x 0) - (J.lower 0 - x 0) * f (x 0)) -
        (F (J.upper 0) - F (x 0) - (J.upper 0 - x 0) * f (x 0))| := by congr 1; ring
    _ ≤ |F (J.lower 0) - F (x 0) - (J.lower 0 - x 0) * f (x 0)| +
        |F (J.upper 0) - F (x 0) - (J.upper 0 - x 0) * f (x 0)| := abs_sub _ _
    _ ≤ ε * -(J.lower 0 - x 0) + ε * (J.upper 0 - x 0) := add_le_add hA hB
    _ = _ := by ring

/-- Sanity check: the class of a (measurable) derivative lies in `DI`, and `I` of it is
`F 1 - F 0`. -/
@[category test, AMS 26 28]
theorem mk_mem_DI_of_hasDerivWithinAt {F f : ℝ → ℝ}
    (hF : ∀ x ∈ Set.Icc (0 : ℝ) 1, HasDerivWithinAt F (f x) (Set.Icc 0 1) x)
    (hf : AEStronglyMeasurable f (volume.restrict (Set.Icc (0 : ℝ) 1))) :
    (L0.ofAEEqFun (AEEqFun.mk f hf) : S) ∈ DI ∧
      denjoyIntegral (L0.ofAEEqFun (AEEqFun.mk f hf) : S) = F 1 - F 0 := by
  have h := hasIntegral_congr (AEEqFun.coeFn_mk f hf).symm (hasIntegral_of_hasDerivWithinAt hF)
  exact ⟨h.integrable, h.integral_eq⟩

end Derivative

end ScottishBook50
