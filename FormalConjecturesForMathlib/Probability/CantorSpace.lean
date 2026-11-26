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

public import Mathlib.Probability.Martingale.Convergence
public import Mathlib.Probability.Independence.InfinitePi
public import Mathlib.Probability.Distributions.Uniform

/-!
# The fair coin measure on Cantor space

Cantor space `ℕ → Bool` with the product of fair coin measures.

* `CantorSpace.coinMeasure`: the fair coin product measure.
* `CantorSpace.pref n x`: the first `n` coordinates of `x`; `CantorSpace.wordCylinder s`: the points
  beginning with the word `s`, of measure `2⁻¹ ^ n` (`CantorSpace.coinMeasure_wordCylinder`).
* `CantorSpace.prefixFiltration`: the filtration of the first `n` coordinates, generating the
  product σ-algebra (`CantorSpace.iSup_prefixFiltration`).
* `CantorSpace.relDensity A n s = 2 ^ n μ(A ∩ V(s))`: the relative measure of `A` in the cylinder
  `V(s)`; `relDensity A n (pref n ·)` is the conditional expectation of `𝟙_A` given the first `n`
  coordinates (`CantorSpace.relDensity_ae_eq_condExp`), so by Lévy's upward theorem it tends to
  `𝟙_A` almost everywhere (`CantorSpace.tendsto_relDensity`): the dyadic density theorem.
* `CantorSpace.iIndepFun_coord`, `CantorSpace.map_block`, `CantorSpace.indep_coordsσ`: the
  coordinates are independent, each block `i ↦ x (Nat.pair j i)` of coordinates is again
  distributed as `coinMeasure`, and coordinates in disjoint sets generate independent σ-algebras
  (an instance of `MeasureTheory.Measure.indep_iSup_comap_eval_infinitePi`, stated for any product
  of probability measures).
-/

@[expose] public section

open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped ENNReal

/-- Under a product of probability measures, the coordinates in disjoint index sets generate
independent σ-algebras. -/
theorem MeasureTheory.Measure.indep_iSup_comap_eval_infinitePi {ι : Type*} {Ω : ι → Type*}
    [∀ i, MeasurableSpace (Ω i)] (P : ∀ i, Measure (Ω i)) [∀ i, IsProbabilityMeasure (P i)]
    {S T : Set ι} (h : Disjoint S T) :
    Indep (⨆ i ∈ S, MeasurableSpace.comap (fun x : ∀ i, Ω i ↦ x i) inferInstance)
      (⨆ i ∈ T, MeasurableSpace.comap (fun x : ∀ i, Ω i ↦ x i) inferInstance)
      (Measure.infinitePi P) :=
  indep_iSup_of_disjoint (fun i ↦ (measurable_pi_apply i).comap_le)
    ((iIndepFun_iff_iIndep (fun _ ↦ inferInstance) _ _).1
      (iIndepFun_infinitePi (X := fun _ ↦ id) fun _ ↦ measurable_id)) h

namespace CantorSpace

/-- The fair coin product measure on Cantor space `ℕ → Bool`. -/
noncomputable def coinMeasure : Measure (ℕ → Bool) :=
  Measure.infinitePi fun _ : ℕ ↦ (PMF.uniformOfFintype Bool).toMeasure

instance : IsProbabilityMeasure coinMeasure := by
  unfold coinMeasure; infer_instance

/-- Restriction of a point of Cantor space to its first `n` coordinates. -/
def pref (n : ℕ) (x : ℕ → Bool) : Fin n → Bool := fun i ↦ x i

theorem measurable_pref (n : ℕ) : Measurable (pref n) :=
  measurable_pi_lambda _ fun i ↦ measurable_pi_apply (i : ℕ)

/-- The cylinder `V(s)` of the points of Cantor space that begin with the word `s`. -/
def wordCylinder {n : ℕ} (s : Fin n → Bool) : Set (ℕ → Bool) :=
  {y | ∀ i : Fin n, y i = s i}

theorem wordCylinder_eq_preimage {n : ℕ} (s : Fin n → Bool) :
    wordCylinder s = pref n ⁻¹' {s} := by
  ext y
  simp [wordCylinder, pref, funext_iff]

theorem measurableSet_wordCylinder {n : ℕ} (s : Fin n → Bool) :
    MeasurableSet (wordCylinder s) := by
  rw [wordCylinder_eq_preimage]
  exact measurable_pref n (measurableSet_singleton s)

theorem coinMeasure_wordCylinder {n : ℕ} (s : Fin n → Bool) :
    coinMeasure (wordCylinder s) = 2⁻¹ ^ n := by
  have h : wordCylinder s = Set.pi (Finset.range n : Set ℕ)
      (fun i ↦ if h : i < n then {s ⟨i, h⟩} else Set.univ) := by
    ext y
    simp only [wordCylinder, mem_ofPred_eq, Set.mem_pi, Finset.coe_range]
    constructor
    · intro hy i hi
      rw [Set.mem_Iio] at hi
      simp [hi, hy ⟨i, hi⟩]
    · intro hy i
      simpa [i.2] using hy i i.2
  rw [h, coinMeasure, Measure.infinitePi_pi]
  · rw [Finset.prod_congr rfl (g := fun _ ↦ (2⁻¹ : ℝ≥0∞))]
    · simp
    · intro i hi
      simp [Finset.mem_range.1 hi, PMF.uniformOfFintype_apply]
  · intro i _
    split_ifs <;> simp

theorem pairwise_disjoint_wordCylinder {n : ℕ} (t : Set (Fin n → Bool)) :
    t.Pairwise (Function.onFun Disjoint fun w : Fin n → Bool ↦ wordCylinder w) := by
  intro w _ w' _ h
  simp only [Function.onFun, wordCylinder_eq_preimage]
  exact (Set.disjoint_singleton.2 h).preimage _

/- ### The filtration of the first `n` coordinates -/

/-- The filtration of the first `n` coordinates. -/
def prefixFiltration : Filtration ℕ (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) where
  seq n := MeasurableSpace.comap (pref n) inferInstance
  mono' n m h := by
    have e : pref n = (fun y : Fin m → Bool ↦ fun i : Fin n ↦ y (Fin.castLE h i)) ∘ pref m := rfl
    simp only
    rw [e, ← MeasurableSpace.comap_comp]
    exact MeasurableSpace.comap_mono
      (Measurable.comap_le (measurable_pi_lambda _ fun i ↦ measurable_pi_apply _))
  le' n := (measurable_pref n).comap_le

/-- The first coordinates generate the product σ-algebra. (`prefixFiltration n` is generated by
the coordinates `< n`, so it is `MeasureTheory.Filtration.piLE (n - 1)` for `n ≥ 1`.) -/
theorem iSup_prefixFiltration :
    ⨆ n, prefixFiltration n = (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) := by
  refine le_antisymm (iSup_le prefixFiltration.le) (iSup_le fun i ↦ le_iSup_of_le (i + 1) ?_)
  have e : (fun b : ℕ → Bool ↦ b i) =
      (fun y : Fin (i + 1) → Bool ↦ y ⟨i, Nat.lt_succ_self i⟩) ∘ pref (i + 1) := rfl
  change MeasurableSpace.comap _ _ ≤ MeasurableSpace.comap (pref (i + 1)) _
  rw [e, ← MeasurableSpace.comap_comp]
  exact MeasurableSpace.comap_mono (Measurable.comap_le (measurable_pi_apply _))

theorem pi_le_iSup_prefixFiltration :
    (MeasurableSpace.pi : MeasurableSpace (ℕ → Bool)) ≤ ⨆ n, prefixFiltration n :=
  iSup_prefixFiltration.ge

/- ### The dyadic density theorem -/

variable (A : Set (ℕ → Bool))

/-- `relDensity A n s = 2 ^ n μ(A ∩ V(s))`, the relative measure of `A` in the cylinder `V(s)`. -/
noncomputable def relDensity (n : ℕ) (s : Fin n → Bool) : ℝ :=
  2 ^ n * (coinMeasure (A ∩ wordCylinder s)).toReal

theorem measurable_relDensity (n : ℕ) : Measurable fun x ↦ relDensity A n (pref n x) :=
  (measurable_of_countable (relDensity A n)).comp (measurable_pref n)

theorem setIntegral_wordCylinder_relDensity (hA : MeasurableSet A) {n : ℕ} (w : Fin n → Bool) :
    ∫ x in wordCylinder w, relDensity A n (pref n x) ∂coinMeasure =
      ∫ x in wordCylinder w, A.indicator 1 x ∂coinMeasure := by
  have hc : EqOn (fun x ↦ relDensity A n (pref n x)) (fun _ ↦ relDensity A n w)
      (wordCylinder w) := by
    intro x hx
    rw [wordCylinder_eq_preimage] at hx
    simp only [show pref n x = w from hx]
  rw [setIntegral_congr_fun (measurableSet_wordCylinder w) hc, setIntegral_const,
    setIntegral_indicator hA]
  simp only [Pi.one_apply]
  rw [setIntegral_const, measureReal_def, measureReal_def,
    coinMeasure_wordCylinder, relDensity, Set.inter_comm]
  simp only [ENNReal.toReal_pow, ENNReal.toReal_inv, smul_eq_mul, mul_one]
  rw [← mul_assoc, ← mul_pow]
  norm_num

/-- The relative density in the cylinder of length `n` is the conditional expectation of `𝟙_A`
given the first `n` coordinates. -/
theorem relDensity_ae_eq_condExp (hA : MeasurableSet A) (n : ℕ) :
    (fun x ↦ relDensity A n (pref n x)) =ᵐ[coinMeasure]
      coinMeasure[A.indicator 1 | prefixFiltration n] := by
  classical
  have hm : Measurable[prefixFiltration n] (fun x ↦ relDensity A n (pref n x)) :=
    (measurable_of_countable (relDensity A n)).comp (comap_measurable (pref n))
  have hint : Integrable (fun x ↦ relDensity A n (pref n x)) coinMeasure := by
    refine Integrable.of_bound (measurable_relDensity A n).aestronglyMeasurable
      (∑ w, ‖relDensity A n w‖) (Eventually.of_forall fun x ↦ ?_)
    exact Finset.single_le_sum (f := fun w ↦ ‖relDensity A n w‖) (fun _ _ ↦ norm_nonneg _)
      (Finset.mem_univ _)
  have hone : Integrable (A.indicator (1 : (ℕ → Bool) → ℝ)) coinMeasure :=
    (integrable_const 1).indicator hA
  refine ae_eq_condExp_of_forall_setIntegral_eq (prefixFiltration.le n) hone
    (fun s _ _ ↦ hint.integrableOn) (fun s hs _ ↦ ?_) hm.stronglyMeasurable.aestronglyMeasurable
  obtain ⟨T, -, rfl⟩ := hs
  have hT : pref n ⁻¹' T = ⋃ w ∈ Finset.univ.filter (· ∈ T), wordCylinder w := by
    ext x
    simp [wordCylinder_eq_preimage]
  rw [hT, integral_biUnion_finset _ (fun w _ ↦ measurableSet_wordCylinder w)
      (pairwise_disjoint_wordCylinder _) (fun w _ ↦ hint.integrableOn),
    integral_biUnion_finset _ (fun w _ ↦ measurableSet_wordCylinder w)
      (pairwise_disjoint_wordCylinder _) (fun w _ ↦ hone.integrableOn)]
  exact Finset.sum_congr rfl fun w _ ↦ setIntegral_wordCylinder_relDensity A hA w

/-- **Dyadic density theorem.** For a measurable set `A` of Cantor space, the relative measure of
`A` in the cylinder of the first `n` coordinates of `x` tends to `𝟙_A x` for almost every `x`. -/
theorem tendsto_relDensity (hA : MeasurableSet A) :
    ∀ᵐ x ∂coinMeasure,
      Tendsto (fun n ↦ relDensity A n (pref n x)) atTop (𝓝 (A.indicator 1 x)) := by
  have hl := Integrable.tendsto_ae_condExp (ℱ := prefixFiltration)
    ((integrable_const (μ := coinMeasure) (1 : ℝ)).indicator hA)
    ((measurable_one.indicator hA).mono pi_le_iSup_prefixFiltration le_rfl).stronglyMeasurable
  have hc : ∀ᵐ x ∂coinMeasure, ∀ n,
      relDensity A n (pref n x) = coinMeasure[A.indicator 1 | prefixFiltration n] x :=
    ae_all_iff.2 fun n ↦ relDensity_ae_eq_condExp A hA n
  filter_upwards [hl, hc] with x hx hcx
  simp_rw [hcx]
  exact hx

/- ### Independence of coordinates -/

theorem iIndepFun_coord : iIndepFun (fun (n : ℕ) (x : ℕ → Bool) ↦ x n) coinMeasure :=
  iIndepFun_infinitePi (P := fun _ ↦ (PMF.uniformOfFintype Bool).toMeasure)
    (X := fun _ ↦ (id : Bool → Bool)) fun _ ↦ measurable_id

/-- The coordinates of block `j`: `x ↦ (i ↦ x (Nat.pair j i))`. -/
def block (j : ℕ) (x : ℕ → Bool) : ℕ → Bool := fun i ↦ x (Nat.pair j i)

theorem measurable_block (j : ℕ) : Measurable (block j) :=
  measurable_pi_lambda _ fun _ ↦ measurable_pi_apply _

/-- Every block of coordinates is again distributed as the fair coin measure. -/
theorem map_block (j : ℕ) : coinMeasure.map (block j) = coinMeasure :=
  Measure.map_infinitePi_infinitePi_of_inj fun _ _ h ↦ (Nat.pair_eq_pair.1 h).2

/-- The σ-algebra of the coordinate `i`. -/
abbrev coordσ (i : ℕ) : MeasurableSpace (ℕ → Bool) :=
  MeasurableSpace.comap (fun x ↦ x i) inferInstance

/-- The σ-algebra of the coordinates in `T`. -/
abbrev coordsσ (T : Set ℕ) : MeasurableSpace (ℕ → Bool) := ⨆ i ∈ T, coordσ i

theorem coordσ_le (i : ℕ) : coordσ i ≤ MeasurableSpace.pi := (measurable_pi_apply i).comap_le

/-- Coordinates in disjoint sets generate independent σ-algebras. -/
theorem indep_coordsσ {S T : Set ℕ} (h : Disjoint S T) :
    Indep (coordsσ S) (coordsσ T) coinMeasure :=
  Measure.indep_iSup_comap_eval_infinitePi _ h

theorem coordsσ_mono {S T : Set ℕ} (h : S ⊆ T) : coordsσ S ≤ coordsσ T :=
  biSup_mono h

theorem measurable_coord_of_mem {T : Set ℕ} {i : ℕ} (hi : i ∈ T) :
    Measurable[coordsσ T] (fun x : ℕ → Bool ↦ x i) :=
  measurable_iff_comap_le.2 (le_iSup₂_of_le (f := fun i _ ↦ coordσ i) i hi le_rfl)

theorem measurable_block_coordsσ (j : ℕ) :
    Measurable[coordsσ (range (Nat.pair j))] (block j) :=
  @measurable_pi_lambda _ _ _ (coordsσ _) _ _ fun i ↦ measurable_coord_of_mem ⟨i, rfl⟩

theorem measurableSet_coordsσ_of_prefixFiltration {n : ℕ} {X : Set (ℕ → Bool)}
    (hX : MeasurableSet[prefixFiltration n] X) : MeasurableSet[coordsσ (Iio n)] X := by
  have hm : Measurable[coordsσ (Iio n)] (pref n) :=
    @measurable_pi_lambda _ _ _ (coordsσ _) _ _ fun i ↦ measurable_coord_of_mem (Set.mem_Iio.2 i.2)
  exact hm.comap_le _ hX

end CantorSpace
