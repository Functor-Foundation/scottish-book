/-
Copyright 2026 Functor Foundation.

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
import FormalConjectures.ScottishBook.«152»
import FormalConjecturesForMathlib.Analysis.Fourier.WeylTorus
import FormalConjecturesForMathlib.Analysis.SpecificLimits.ResidueAverage
import FormalConjecturesForMathlib.Topology.Instances.AddCircle.NhdsNE

/-!
# Scottish Book Problem 152: lattice points in a moving disc

Proof of `ScottishBook152.scottish_book_152.variants.equidistributed` (plan: `blueprint/152.md` in
the Funktor notes). Parts A and B are in the library
(`FormalConjecturesForMathlib/Analysis/Fourier/WeylTorus`): Weyl's criterion on the torus `(ℝ/ℤ)²`
and, for a set with null boundary, convergence of the frequency of visits to its measure. Part C
(here): the lattice count is `ℤ²`-periodic and locally constant off the unit circles around lattice
points, whose image in the torus is null; independence of `1, w₁, w₂` makes every nontrivial
character differ from `1` at `w`, and the projection from the unit square to the torus preserves
measure.

The main statement `ScottishBook152.scottish_book_152` (Steinhaus's hypotheses) is proved below as
well: if `1, w₁, w₂` are dependent over `ℚ`, then `C w₂ = A + B w₁` with integers, along each
residue class `n = C m + r` the orbit runs (mod `ℤ²`) on a line with integer direction `(C, B)`,
and the frequency along it exists by equidistribution of `m w₁` (the two-dimensional theorem
applied to `S × 𝕋` with an auxiliary `θ`); the frequencies of the residue classes average out.
-/

open MeasureTheory Filter Topology AddCircle

noncomputable section

namespace Funktor.ScottishBook152

open _root_.ScottishBook152 TorusWeyl

/-- The lattice disc condition. -/
def InDisc (c : ℝ × ℝ) (p : ℤ × ℤ) : Prop := ((p.1 : ℝ) - c.1) ^ 2 + ((p.2 : ℝ) - c.2) ^ 2 ≤ 1

lemma latticeCount_eq (c : ℝ × ℝ) : latticeCount c = Set.ncard {p : ℤ × ℤ | InDisc c p} := rfl

/-- The count is `ℤ²`-periodic. -/
lemma latticeCount_add_int (c : ℝ × ℝ) (m : ℤ × ℤ) :
    latticeCount (c + ((m.1 : ℝ), (m.2 : ℝ))) = latticeCount c := by
  rw [latticeCount_eq, latticeCount_eq]
  have : {p : ℤ × ℤ | InDisc (c + ((m.1 : ℝ), (m.2 : ℝ))) p} =
      (fun p ↦ p + m) '' {p : ℤ × ℤ | InDisc c p} := by
    ext p
    simp only [Set.mem_ofPred_eq, Set.mem_image]
    constructor
    · intro h
      refine ⟨p - m, ?_, by simp⟩
      simp only [InDisc, Prod.fst_sub, Prod.snd_sub, Int.cast_sub] at h ⊢
      simp only [Prod.fst_add, Prod.snd_add] at h
      convert h using 2 <;> ring
    · rintro ⟨q, hq, rfl⟩
      simp only [InDisc, Prod.fst_add, Prod.snd_add, Int.cast_add] at hq ⊢
      convert hq using 2 <;> ring
  rw [this, Set.ncard_image_of_injective _ (add_left_injective m)]

/-- Off the unit circles around lattice points the count is locally constant. -/
lemma eventually_latticeCount_eq {x : ℝ × ℝ}
    (hx : ∀ p : ℤ × ℤ, ((p.1 : ℝ) - x.1) ^ 2 + ((p.2 : ℝ) - x.2) ^ 2 ≠ 1) :
    ∀ᶠ y in 𝓝 x, latticeCount y = latticeCount x := by
  set F : Set (ℤ × ℤ) := {p | |(p.1 : ℝ) - x.1| ≤ 2 ∧ |(p.2 : ℝ) - x.2| ≤ 2}
  have hF : F.Finite := by
    refine ((Set.finite_Icc (⌊x.1⌋ - 2) (⌈x.1⌉ + 2)).prod
      (Set.finite_Icc (⌊x.2⌋ - 2) (⌈x.2⌉ + 2))).subset ?_
    rintro ⟨p1, p2⟩ ⟨h1, h2⟩
    rw [abs_le] at h1 h2
    have a1 := Int.floor_le x.1; have b1 := Int.le_ceil x.1
    have a2 := Int.floor_le x.2; have b2 := Int.le_ceil x.2
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> [skip; skip; skip; skip] <;> simp only at h1 h2 ⊢
    · have : ((⌊x.1⌋ - 2 : ℤ) : ℝ) ≤ p1 := by push_cast; linarith
      exact_mod_cast this
    · have : (p1 : ℝ) ≤ ((⌈x.1⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
    · have : ((⌊x.2⌋ - 2 : ℤ) : ℝ) ≤ p2 := by push_cast; linarith
      exact_mod_cast this
    · have : (p2 : ℝ) ≤ ((⌈x.2⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith
      exact_mod_cast this
  have hnear : ∀ p ∈ F, ∀ᶠ y in 𝓝 x, (InDisc y p ↔ InDisc x p) := fun p _ ↦ by
    have hc : Continuous fun y : ℝ × ℝ ↦ ((p.1 : ℝ) - y.1) ^ 2 + ((p.2 : ℝ) - y.2) ^ 2 := by
      fun_prop
    rcases lt_or_gt_of_ne (hx p) with h | h
    · filter_upwards [hc.continuousAt.eventually (gt_mem_nhds h)] with y hy
      simp only [InDisc]
      exact ⟨fun _ ↦ h.le, fun _ ↦ hy.le⟩
    · filter_upwards [hc.continuousAt.eventually (lt_mem_nhds h)] with y hy
      simp only [InDisc]
      exact ⟨fun h' ↦ absurd h' (not_le.2 hy), fun h' ↦ absurd h' (not_le.2 h)⟩
  have hfar : ∀ᶠ y in 𝓝 x, ∀ p ∉ F, ¬ InDisc y p ∧ ¬ InDisc x p := by
    filter_upwards [Metric.ball_mem_nhds x one_pos] with y hy p hp
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hy
    simp only [F, Set.mem_ofPred_eq, not_and_or, not_le] at hp
    simp only [InDisc, not_le]
    rcases hp with h | h
    · have h1 : 1 < |(p.1 : ℝ) - y.1| := by
        have := abs_sub_abs_le_abs_sub ((p.1 : ℝ) - x.1) ((p.1 : ℝ) - y.1)
        rw [show (p.1 : ℝ) - x.1 - ((p.1 : ℝ) - y.1) = y.1 - x.1 by ring] at this
        linarith [hy.1]
      constructor
      · nlinarith [sq_abs ((p.1 : ℝ) - y.1), sq_nonneg ((p.2 : ℝ) - y.2),
          abs_nonneg ((p.1 : ℝ) - y.1)]
      · nlinarith [sq_abs ((p.1 : ℝ) - x.1), sq_nonneg ((p.2 : ℝ) - x.2),
          abs_nonneg ((p.1 : ℝ) - x.1)]
    · have h1 : 1 < |(p.2 : ℝ) - y.2| := by
        have := abs_sub_abs_le_abs_sub ((p.2 : ℝ) - x.2) ((p.2 : ℝ) - y.2)
        rw [show (p.2 : ℝ) - x.2 - ((p.2 : ℝ) - y.2) = y.2 - x.2 by ring] at this
        linarith [hy.2]
      constructor
      · nlinarith [sq_abs ((p.2 : ℝ) - y.2), sq_nonneg ((p.1 : ℝ) - y.1),
          abs_nonneg ((p.2 : ℝ) - y.2)]
      · nlinarith [sq_abs ((p.2 : ℝ) - x.2), sq_nonneg ((p.1 : ℝ) - x.1),
          abs_nonneg ((p.2 : ℝ) - x.2)]
  filter_upwards [(Set.Finite.eventually_all hF).2 hnear, hfar] with y hy hy'
  rw [latticeCount_eq, latticeCount_eq]
  congr 1
  ext p
  by_cases hp : p ∈ F
  · exact hy p hp
  · simp only [Set.mem_ofPred_eq]
    exact ⟨fun h ↦ absurd h (hy' p hp).1, fun h ↦ absurd h (hy' p hp).2⟩

/-- The projection to the torus. -/
def π2 (x : ℝ × ℝ) : 𝕋 × 𝕋 := ((x.1 : 𝕋), (x.2 : 𝕋))

/-- Rational independence of `1, w₁, w₂` makes every nontrivial character nonzero at `w`. -/
lemma chi_pi2_ne_one {w : ℝ × ℝ} (hw : LinearIndependent ℚ ![(1 : ℝ), w.1, w.2]) (k : ℤ × ℤ)
    (hk : k ≠ 0) : chi k (π2 w) ≠ 1 := by
  intro h1
  simp only [chi_apply, π2, fourier_coe_apply, ← Complex.exp_add] at h1
  obtain ⟨m, hm⟩ := Complex.exp_eq_one_iff.1 h1
  have hreal : (k.1 : ℝ) * w.1 + k.2 * w.2 = m := by
    have h2 : (2 * Real.pi * Complex.I) * ((k.1 : ℂ) * w.1 + k.2 * w.2) =
        (2 * Real.pi * Complex.I) * m := by
      have hm' := hm
      simp only [Complex.ofReal_one, div_one] at hm'
      linear_combination hm'
    have hne : (2 * Real.pi * Complex.I : ℂ) ≠ 0 := by
      simp [Real.pi_ne_zero, Complex.I_ne_zero]
    have h3 := mul_left_cancel₀ hne h2
    exact_mod_cast h3
  have := Fintype.linearIndependent_iff.1 hw ![(-m : ℚ), k.1, k.2] (by
    simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
      Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def]
    push_cast
    linarith)
  apply hk
  have h1' := this 1
  have h2' := this 2
  simp at h1' h2'
  exact Prod.ext h1' h2'

/- Part C: measure of the count sets and the orbit on the torus. -/

lemma mp_mk : MeasurePreserving (fun x : ℝ ↦ (x : 𝕋)) (volume.restrict (Set.Ico 0 1))
    AddCircle.haarAddCircle := by
  have h := AddCircle.measurePreserving_mk 1 0
  rw [zero_add, ← Measure.restrict_congr_set Ico_ae_eq_Ioc, AddCircle.volume_eq_smul_haarAddCircle,
    ENNReal.ofReal_one, one_smul] at h
  exact h

lemma mp_pi2 :
    MeasurePreserving π2 (volume.restrict (Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1)) μ2 := by
  have := mp_mk.prod mp_mk
  rw [Measure.prod_restrict, ← Measure.volume_eq_prod] at this
  exact this

/-- The unit circles around all lattice points. -/
def Circ : Set (ℝ × ℝ) := {x | ∃ p : ℤ × ℤ, ((p.1 : ℝ) - x.1) ^ 2 + ((p.2 : ℝ) - x.2) ^ 2 = 1}

lemma measurableSet_Circ : MeasurableSet Circ := by
  have : Circ = ⋃ p : ℤ × ℤ, {x : ℝ × ℝ | ((p.1 : ℝ) - x.1) ^ 2 + ((p.2 : ℝ) - x.2) ^ 2 = 1} := by
    ext; simp [Circ]
  rw [this]
  exact MeasurableSet.iUnion fun p ↦ (isClosed_eq (by fun_prop) continuous_const).measurableSet

lemma finite_sq_eq (q r : ℝ) : {b : ℝ | (q - b) ^ 2 = r}.Finite := by
  refine (Set.toFinite ({q - √r, q + √r} : Set ℝ)).subset fun b hb ↦ ?_
  simp only [Set.mem_ofPred_eq] at hb
  have hr : 0 ≤ r := hb ▸ sq_nonneg _
  have : |q - b| = √r := by rw [← hb, Real.sqrt_sq_eq_abs]
  rcases abs_eq (Real.sqrt_nonneg r) |>.1 this with h | h
  · left; linarith
  · right; simp; linarith

lemma volume_Circ : volume Circ = 0 := by
  rw [Measure.volume_eq_prod, Measure.measure_prod_null measurableSet_Circ]
  refine Eventually.of_forall fun a ↦ ?_
  have hc : (Prod.mk a ⁻¹' Circ).Countable := by
    have : Prod.mk a ⁻¹' Circ ⊆
        ⋃ p : ℤ × ℤ, {b : ℝ | ((p.2 : ℝ) - b) ^ 2 = 1 - ((p.1 : ℝ) - a) ^ 2} := by
      rintro b ⟨p, hp⟩
      exact Set.mem_iUnion.2 ⟨p, by simp only [Set.mem_ofPred_eq] at hp ⊢; linarith⟩
    exact (Set.countable_iUnion fun p ↦ (finite_sq_eq _ _).countable).mono this
  simpa using hc.measure_zero volume

/-- Points with the same image in the torus differ by a lattice vector. -/
lemma exists_int_of_pi2_eq {x y : ℝ × ℝ} (h : π2 x = π2 y) :
    ∃ m : ℤ × ℤ, y = x + ((m.1 : ℝ), (m.2 : ℝ)) := by
  simp only [π2, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  rw [QuotientAddGroup.eq, AddSubgroup.mem_zmultiples_iff] at h1 h2
  obtain ⟨m1, hm1⟩ := h1
  obtain ⟨m2, hm2⟩ := h2
  refine ⟨(m1, m2), Prod.ext ?_ ?_⟩
  · simp only [zsmul_eq_mul, mul_one] at hm1; simp only [Prod.fst_add]; linarith
  · simp only [zsmul_eq_mul, mul_one] at hm2; simp only [Prod.snd_add]; linarith

lemma latticeCount_eq_of_pi2_eq {x y : ℝ × ℝ} (h : π2 x = π2 y) :
    latticeCount x = latticeCount y := by
  obtain ⟨m, rfl⟩ := exists_int_of_pi2_eq h
  exact (latticeCount_add_int x m).symm

lemma Circ_add_int {x : ℝ × ℝ} (m : ℤ × ℤ) (hx : x ∈ Circ) :
    x + ((m.1 : ℝ), (m.2 : ℝ)) ∈ Circ := by
  obtain ⟨p, hp⟩ := hx
  refine ⟨p + m, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Int.cast_add]
  convert hp using 2 <;> ring

lemma mem_Circ_of_pi2_eq {x y : ℝ × ℝ} (h : π2 x = π2 y) (hx : x ∈ Circ) : y ∈ Circ := by
  obtain ⟨m, rfl⟩ := exists_int_of_pi2_eq h
  exact Circ_add_int m hx

lemma isClosed_Circ : IsClosed Circ := by
  have hC : Circ =
      ⋃ p : ℤ × ℤ, {x : ℝ × ℝ | ((p.1 : ℝ) - x.1) ^ 2 + ((p.2 : ℝ) - x.2) ^ 2 = 1} := by
    ext; simp [Circ]
  rw [hC]
  refine LocallyFinite.isClosed_iUnion ?_ fun p ↦ isClosed_eq (by fun_prop) continuous_const
  intro x
  refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
  refine ((Set.finite_Icc (⌊x.1⌋ - 2) (⌈x.1⌉ + 2)).prod
    (Set.finite_Icc (⌊x.2⌋ - 2) (⌈x.2⌉ + 2))).subset ?_
  rintro ⟨p1, p2⟩ ⟨y, hy, hyx⟩
  simp only [Set.mem_ofPred_eq] at hy
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hyx
  have e1 : ((p1 : ℝ) - y.1) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((p2 : ℝ) - y.2)]
  have e2 : ((p2 : ℝ) - y.2) ^ 2 ≤ 1 := by nlinarith [sq_nonneg ((p1 : ℝ) - y.1)]
  have f1 : |(p1 : ℝ) - y.1| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.2 e1
  have f2 : |(p2 : ℝ) - y.2| ≤ 1 := by rw [← Real.sqrt_sq_eq_abs]; exact Real.sqrt_le_one.2 e2
  rw [abs_le] at f1 f2
  obtain ⟨g1, g3⟩ := hyx
  rw [abs_lt] at g1 g3
  have a1 := Int.floor_le x.1; have b1 := Int.le_ceil x.1
  have a2 := Int.floor_le x.2; have b2 := Int.le_ceil x.2
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  · have : ((⌊x.1⌋ - 2 : ℤ) : ℝ) ≤ p1 := by push_cast; linarith [g1.1, g1.2]
    exact_mod_cast this
  · have : (p1 : ℝ) ≤ ((⌈x.1⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [g1.1, g1.2]
    exact_mod_cast this
  · have : ((⌊x.2⌋ - 2 : ℤ) : ℝ) ≤ p2 := by push_cast; linarith [g3.1, g3.2]
    exact_mod_cast this
  · have : (p2 : ℝ) ≤ ((⌈x.2⌉ + 2 : ℤ) : ℝ) := by push_cast; linarith [g3.1, g3.2]
    exact_mod_cast this

lemma isOpenMap_pi2 : IsOpenMap π2 :=
  (QuotientAddGroup.isOpenMap_coe).prodMap QuotientAddGroup.isOpenMap_coe

lemma continuous_pi2 : Continuous π2 := by unfold π2; fun_prop

lemma surjective_pi2 : Function.Surjective π2 := fun z ↦ by
  obtain ⟨a, ha⟩ := QuotientAddGroup.mk_surjective z.1
  obtain ⟨b, hb⟩ := QuotientAddGroup.mk_surjective z.2
  exact ⟨(a, b), Prod.ext ha hb⟩

lemma preimage_image_Circ : π2 ⁻¹' (π2 '' Circ) = Circ := by
  ext y
  constructor
  · rintro ⟨x, hx, hxy⟩; exact mem_Circ_of_pi2_eq hxy hx
  · intro hy; exact ⟨y, hy, rfl⟩

lemma isClosed_image_Circ : IsClosed (π2 '' Circ) := by
  rw [← (isOpenMap_pi2.isQuotientMap continuous_pi2 surjective_pi2).isClosed_preimage,
    preimage_image_Circ]
  exact isClosed_Circ

lemma measure_image_Circ : μ2 (π2 '' Circ) = 0 := by
  rw [← mp_pi2.measure_preimage isClosed_image_Circ.measurableSet.nullMeasurableSet,
    preimage_image_Circ]
  exact nonpos_iff_eq_zero.mp ((Measure.restrict_apply_le _ _).trans volume_Circ.le)

/-- Torus points whose lifts have exactly `k` lattice points in the unit disc. -/
def Sk (k : ℕ) : Set (𝕋 × 𝕋) := π2 '' {x | latticeCount x = k}

lemma mem_Sk {k : ℕ} (x : ℝ × ℝ) : π2 x ∈ Sk k ↔ latticeCount x = k := by
  constructor
  · rintro ⟨y, hy, hyx⟩
    exact (latticeCount_eq_of_pi2_eq hyx).symm.trans hy
  · intro h
    exact ⟨x, h, rfl⟩

lemma boundary_Sk_subset (k : ℕ) : closure (Sk k) \ interior (Sk k) ⊆ π2 '' Circ := by
  rintro z ⟨hcl, hint⟩
  obtain ⟨x, rfl⟩ := surjective_pi2 z
  by_contra hx
  have hx' : ∀ p : ℤ × ℤ, ((p.1 : ℝ) - x.1) ^ 2 + ((p.2 : ℝ) - x.2) ^ 2 ≠ 1 :=
    fun p hp ↦ hx ⟨x, ⟨p, hp⟩, rfl⟩
  have hU : π2 '' {y | latticeCount y = latticeCount x} ∈ 𝓝 (π2 x) :=
    isOpenMap_pi2.image_mem_nhds (eventually_latticeCount_eq hx')
  by_cases hk : latticeCount x = k
  · apply hint
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset hU ?_
    rintro _ ⟨y, hy, rfl⟩
    exact (mem_Sk y).2 (hy.trans hk)
  · obtain ⟨_, ⟨y, hy, rfl⟩, hyS⟩ := mem_closure_iff_nhds.1 hcl _ hU
    exact hk (hy.symm.trans ((mem_Sk y).1 hyS))

lemma measure_boundary_Sk (k : ℕ) : μ2 (closure (Sk k) \ interior (Sk k)) = 0 :=
  measure_mono_null (boundary_Sk_subset k) measure_image_Circ

lemma real_Sk (k : ℕ) : μ2.real (Sk k) = volume.real {x : ℝ × ℝ |
    x ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 ∧ latticeCount x = k} := by
  have hpre : π2 ⁻¹' Sk k = {x | latticeCount x = k} := by
    ext x
    exact mem_Sk x
  have hnull : NullMeasurableSet (Sk k) μ2 := by
    have hsub : Sk k \ interior (Sk k) ⊆ closure (Sk k) \ interior (Sk k) :=
      fun z hz ↦ ⟨subset_closure hz.1, hz.2⟩
    rw [← Set.union_sdiff_cancel (interior_subset (s := Sk k))]
    exact measurableSet_interior.nullMeasurableSet.union
      (NullMeasurableSet.of_null (measure_mono_null hsub (measure_boundary_Sk k)))
  rw [measureReal_def, measureReal_def, ← mp_pi2.measure_preimage hnull, hpre,
    Measure.restrict_apply' (measurableSet_Ico.prod measurableSet_Ico), Set.inter_comm]
  rfl

lemma pi2_orbit (c w : ℝ × ℝ) (n : ℕ) : π2 c + n • π2 w = π2 (c + (n : ℝ) • w) := by
  ext <;> simp only [π2, Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] <;>
    rw [AddCircle.coe_add, ← nsmul_eq_mul, AddCircle.coe_nsmul]

/-- **Variant `equidistributed`**: if `1, w₁, w₂` are linearly independent over `ℚ`, the frequency
of the count `k` along `c + n w` is the area of the set of centres in the unit square with that
count. -/
theorem scottish_book_152.variants.equidistributed (c w : ℝ × ℝ)
    (hw : LinearIndependent ℚ ![(1 : ℝ), w.1, w.2]) (k : ℕ) :
    Tendsto (fun N ↦ freq c w k N) atTop
      (𝓝 (volume.real {x : ℝ × ℝ | x ∈ Set.Ico (0 : ℝ) 1 ×ˢ Set.Ico (0 : ℝ) 1 ∧
        latticeCount x = k})) := by
  have h := tendsto_freq (π2 c) (π2 w) (chi_pi2_ne_one hw) (Sk k) (measure_boundary_Sk k)
  rw [real_Sk] at h
  have hiff : ∀ n : ℕ, π2 c + n • π2 w ∈ Sk k ↔ latticeCount (c + (n : ℝ) • w) = k :=
    fun n ↦ by rw [pi2_orbit, mem_Sk]
  simp only [hiff] at h
  exact h

/- Main statement: the dependent case runs on lines with integer direction. -/

lemma linearIndependent_one_irrational {x : ℝ} (hx : Irrational x) :
    LinearIndependent ℚ ![(1 : ℝ), x] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  simp only [Rat.smul_def, mul_one] at hst
  by_cases ht : t = 0
  · subst ht; simp at hst; exact ⟨hst, rfl⟩
  · exact absurd hst (((hx.ratCast_mul ht).ratCast_add s).ne_zero)

lemma exists_linearIndependent_three {x : ℝ} (hx : Irrational x) :
    ∃ θ : ℝ, LinearIndependent ℚ ![(1 : ℝ), x, θ] := by
  set f : (Fin 2 → ℚ) → ℝ := fun c ↦ ∑ i, c i • ![(1 : ℝ), x] i
  obtain ⟨θ, hθ⟩ : ∃ θ, θ ∉ Set.range f := by
    by_contra h
    push Not at h
    exact Cardinal.not_countable_real ((Set.countable_range f).mono fun y _ ↦ h y)
  refine ⟨θ, ?_⟩
  have e : ![(1 : ℝ), x, θ] = Fin.snoc ![(1 : ℝ), x] θ := by
    funext i; fin_cases i <;> rfl
  rw [e, linearIndependent_finSnoc]
  refine ⟨linearIndependent_one_irrational hx, fun hmem ↦ hθ ?_⟩
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun ℚ).1 hmem
  exact ⟨c, hc⟩

/-- A rational relation between `1, w₁, w₂` with `w₁` irrational has the form `C w₂ = A + B w₁`. -/
lemma exists_int_relation {w : ℝ × ℝ} (h1 : Irrational w.1)
    (h : ¬ LinearIndependent ℚ ![(1 : ℝ), w.1, w.2]) :
    ∃ C : ℕ, 0 < C ∧ ∃ A B : ℤ, (C : ℝ) * w.2 = A + B * w.1 := by
  obtain ⟨g, hg, i, hi⟩ := Fintype.not_linearIndependent_iff.1 h
  simp only [Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons, Rat.smul_def, mul_one] at hg
  have h2 : g 2 ≠ 0 := by
    intro h2
    rw [h2, Rat.cast_zero, zero_mul, add_zero] at hg
    have := (LinearIndependent.pair_iff.1 (linearIndependent_one_irrational h1)) (g 0) (g 1)
      (by simpa [Rat.smul_def] using hg)
    fin_cases i
    · exact hi this.1
    · exact hi this.2
    · exact hi h2
  set α : ℚ := -g 0 / g 2
  set β : ℚ := -g 1 / g 2
  have hw2 : w.2 = α + β * w.1 := by
    simp only [α, β, Rat.cast_div, Rat.cast_neg]
    have : (g 2 : ℝ) ≠ 0 := by exact_mod_cast h2
    field_simp
    linear_combination hg
  refine ⟨α.den * β.den, by positivity, α.num * β.den, β.num * α.den, ?_⟩
  have ha : (α : ℝ) * α.den = α.num := by exact_mod_cast Rat.mul_den_eq_num α
  have hb : (β : ℝ) * β.den = β.num := by exact_mod_cast Rat.mul_den_eq_num β
  rw [hw2]
  push_cast
  linear_combination (β.den : ℝ) * ha + (α.den : ℝ) * w.1 * hb

/-- Along `n = C m + r` the orbit is a line through `c + r w` with integer direction `(C, B)`. -/
lemma latticeCount_residue {c w : ℝ × ℝ} {C : ℕ} {A B : ℤ} (hrel : (C : ℝ) * w.2 = A + B * w.1)
    (m r : ℕ) :
    latticeCount (c + ((C * m + r : ℕ) : ℝ) • w) =
      latticeCount ((c + (r : ℝ) • w) + ((m : ℝ) * w.1) • ((C : ℝ), (B : ℝ))) := by
  conv_rhs => rw [← latticeCount_add_int _ ((0 : ℤ), (m : ℤ) * A)]
  congr 1
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, smul_eq_mul]; push_cast; ring
  · simp only [Prod.snd_add, Prod.smul_snd, smul_eq_mul]; push_cast
    linear_combination (m : ℝ) * hrel

/-- The lattice count along the line `p + s (C, B)`. -/
def lineCount (p : ℝ × ℝ) (C B : ℤ) (s : ℝ) : ℕ := latticeCount (p + s • ((C : ℝ), (B : ℝ)))

lemma lineCount_add_int (p : ℝ × ℝ) (C B : ℤ) (s : ℝ) (j : ℤ) :
    lineCount p C B (s + j) = lineCount p C B s := by
  unfold lineCount
  rw [← latticeCount_add_int (p + s • ((C : ℝ), (B : ℝ))) (j * C, j * B)]
  congr 1
  refine Prod.ext ?_ ?_ <;> simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst,
    Prod.smul_snd, smul_eq_mul] <;> push_cast <;> ring

lemma lineCount_eq_of_coe_eq (p : ℝ × ℝ) (C B : ℤ) {s t : ℝ} (h : (s : 𝕋) = t) :
    lineCount p C B s = lineCount p C B t := by
  obtain ⟨j, hj⟩ := AddSubgroup.mem_zmultiples_iff.1 (QuotientAddGroup.eq.1 h)
  simp only [zsmul_eq_mul, mul_one] at hj
  rw [show t = s + j by linarith, lineCount_add_int]

/-- Points of the circle whose lifts have count `k` along the line. -/
def lineSet (p : ℝ × ℝ) (C B : ℤ) (k : ℕ) : Set 𝕋 :=
  (fun s : ℝ ↦ (s : 𝕋)) '' {s | lineCount p C B s = k}

lemma mem_lineSet (p : ℝ × ℝ) (C B : ℤ) (k : ℕ) (s : ℝ) :
    (s : 𝕋) ∈ lineSet p C B k ↔ lineCount p C B s = k := by
  constructor
  · rintro ⟨t, ht, hts⟩
    exact (lineCount_eq_of_coe_eq p C B hts).symm.trans ht
  · intro h
    exact ⟨s, h, rfl⟩

lemma finite_quadratic (α β C B : ℝ) (hC : C ≠ 0) :
    {s : ℝ | (α - s * C) ^ 2 + (β - s * B) ^ 2 = 1}.Finite := by
  set a := C ^ 2 + B ^ 2
  have ha : 0 < a := by positivity
  set μ := (α * C + β * B) / a
  set r := (1 - α ^ 2 - β ^ 2) / a + μ ^ 2
  refine (finite_sq_eq μ r).subset fun s hs ↦ ?_
  simp only [Set.mem_ofPred_eq] at hs ⊢
  have key : a * ((μ - s) ^ 2 - r) = (α - s * C) ^ 2 + (β - s * B) ^ 2 - 1 := by
    simp only [μ, r, a]
    field_simp
    ring
  rw [hs, sub_self] at key
  have := (mul_eq_zero.1 key).resolve_left ha.ne'
  linarith

lemma countable_line_Circ (p : ℝ × ℝ) (C B : ℤ) (hC : C ≠ 0) :
    {s : ℝ | p + s • ((C : ℝ), (B : ℝ)) ∈ Circ}.Countable := by
  refine (Set.countable_iUnion fun q : ℤ × ℤ ↦ (finite_quadratic ((q.1 : ℝ) - p.1)
    ((q.2 : ℝ) - p.2) C B (by exact_mod_cast hC)).countable).mono fun s hs ↦ ?_
  obtain ⟨q, hq⟩ := hs
  refine Set.mem_iUnion.2 ⟨q, ?_⟩
  simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul] at hq
  simp only [Set.mem_ofPred_eq]
  convert hq using 2 <;> ring

lemma boundary_lineSet_subset (p : ℝ × ℝ) (C B : ℤ) (k : ℕ) :
    closure (lineSet p C B k) \ interior (lineSet p C B k) ⊆
      (fun s : ℝ ↦ (s : 𝕋)) '' {s : ℝ | p + s • ((C : ℝ), (B : ℝ)) ∈ Circ} := by
  rintro z ⟨hcl, hint⟩
  obtain ⟨s, rfl⟩ := QuotientAddGroup.mk_surjective z
  by_contra hs
  set ℓ : ℝ → ℝ × ℝ := fun t ↦ p + t • ((C : ℝ), (B : ℝ))
  have hx' : ∀ q : ℤ × ℤ, ((q.1 : ℝ) - (ℓ s).1) ^ 2 + ((q.2 : ℝ) - (ℓ s).2) ^ 2 ≠ 1 :=
    fun q hq ↦ hs ⟨s, ⟨q, hq⟩, rfl⟩
  have hℓ : Continuous ℓ := by fun_prop
  have hev : ∀ᶠ t in 𝓝 s, lineCount p C B t = lineCount p C B s :=
    (hℓ.tendsto s).eventually (eventually_latticeCount_eq hx')
  have hU : (fun t : ℝ ↦ (t : 𝕋)) '' {t | lineCount p C B t = lineCount p C B s} ∈
      𝓝 ((s : ℝ) : 𝕋) :=
    QuotientAddGroup.isOpenMap_coe.image_mem_nhds hev
  by_cases hk : lineCount p C B s = k
  · apply hint
    rw [mem_interior_iff_mem_nhds]
    refine Filter.mem_of_superset hU ?_
    rintro _ ⟨t, ht, rfl⟩
    exact (mem_lineSet p C B k t).2 (ht.trans hk)
  · obtain ⟨_, ⟨t, ht, rfl⟩, htS⟩ := mem_closure_iff_nhds.1 hcl _ hU
    exact hk (ht.symm.trans ((mem_lineSet p C B k t).1 htS))

lemma haar_boundary_lineSet (p : ℝ × ℝ) (C B : ℤ) (hC : C ≠ 0) (k : ℕ) :
    AddCircle.haarAddCircle (closure (lineSet p C B k) \ interior (lineSet p C B k)) = 0 :=
  measure_mono_null (boundary_lineSet_subset p C B k)
    (((countable_line_Circ p C B hC).image _).measure_zero _)

/-- Along the line, the frequency of the count `k` at the points `m x` (`x` irrational) exists. -/
lemma exists_tendsto_line (p : ℝ × ℝ) (C B : ℤ) (hC : C ≠ 0) {x : ℝ} (hx : Irrational x)
    (k : ℕ) : ∃ L : ℝ, Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M,
      if lineCount p C B (m * x) = k then (1 : ℝ) else 0) / M) atTop (𝓝 L) := by
  obtain ⟨θ, hθ⟩ := exists_linearIndependent_three hx
  set W : 𝕋 × 𝕋 := π2 (x, θ)
  have hW : ∀ l : ℤ × ℤ, l ≠ 0 → chi l W ≠ 1 := chi_pi2_ne_one (w := (x, θ)) hθ
  set S' : Set (𝕋 × 𝕋) := lineSet p C B k ×ˢ Set.univ
  have hbd : μ2 (closure S' \ interior S') = 0 := by
    have hsub : closure S' \ interior S' ⊆
        (closure (lineSet p C B k) \ interior (lineSet p C B k)) ×ˢ Set.univ := by
      rintro z ⟨hz1, hz2⟩
      rw [closure_prod_eq, closure_univ] at hz1
      rw [interior_prod_eq, interior_univ] at hz2
      exact ⟨⟨hz1.1, fun h ↦ hz2 ⟨h, Set.mem_univ _⟩⟩, Set.mem_univ _⟩
    refine measure_mono_null hsub ?_
    show (AddCircle.haarAddCircle.prod AddCircle.haarAddCircle) _ = 0
    rw [Measure.prod_prod, haar_boundary_lineSet p C B hC k, zero_mul]
  have h := tendsto_freq 0 W hW S' hbd
  refine ⟨_, h.congr fun M ↦ ?_⟩
  rw [Finset.card_filter, Nat.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun m _ ↦ ?_
  have e : (m • W).1 = (((m : ℝ) * x : ℝ) : 𝕋) := by
    simp only [W, π2, Prod.smul_fst]
    rw [← nsmul_eq_mul, AddCircle.coe_nsmul]
  have hiff : (m • W ∈ S') ↔ lineCount p C B (m * x) = k := by
    simp only [S', Set.mem_prod, Set.mem_univ, and_true]
    rw [e, mem_lineSet]
  by_cases hm : lineCount p C B (m * x) = k
  · simp [hiff.2 hm, hm]
  · simp [mt hiff.1 hm, hm]

/-- **Problem 152** (Steinhaus): under Steinhaus's hypotheses the frequency of every count exists.
If `1, w₁, w₂` are independent over `ℚ` this is `variants.equidistributed`; otherwise
`C w₂ = A + B w₁`, and along each residue class `n = C m + r` the orbit runs on a line with integer
direction, where the frequency exists by equidistribution of `m w₁`. Only the irrationality of `w₁`
is used. -/
theorem scottish_book_152 (c w : ℝ × ℝ) (h1 : Irrational w.1) (_h2 : Irrational w.2)
    (_h12 : Irrational (w.1 / w.2)) (k : ℕ) :
    ∃ L : ℝ, Tendsto (fun N ↦ freq c w k N) atTop (𝓝 L) := by
  by_cases hli : LinearIndependent ℚ ![(1 : ℝ), w.1, w.2]
  · exact ⟨_, scottish_book_152.variants.equidistributed c w hli k⟩
  obtain ⟨C, hC, A, B, hrel⟩ := exists_int_relation h1 hli
  set a : ℕ → ℝ := fun n ↦ if latticeCount (c + (n : ℝ) • w) = k then 1 else 0
  have hres : ∀ r : ℕ, ∃ L : ℝ,
      Tendsto (fun M : ℕ ↦ (∑ m ∈ Finset.range M, a (C * m + r)) / M) atTop (𝓝 L) := by
    intro r
    obtain ⟨L, hL⟩ := exists_tendsto_line (c + (r : ℝ) • w) C B (by exact_mod_cast hC.ne') h1 k
    refine ⟨L, hL.congr fun M ↦ ?_⟩
    congr 1
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    simp only [a, lineCount, Int.cast_natCast]
    rw [latticeCount_residue hrel m r]
  choose L hL using hres
  have ha0 : ∀ n, 0 ≤ a n := fun n ↦ by simp only [a]; split_ifs <;> norm_num
  have ha1 : ∀ n, a n ≤ 1 := fun n ↦ by simp only [a]; split_ifs <;> norm_num
  have := tendsto_average_of_residues a ha0 ha1 hC L fun r _ ↦ hL r
  refine ⟨_, this.congr fun N ↦ ?_⟩
  simp only [freq, a, Finset.card_filter, Nat.cast_sum, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]

end Funktor.ScottishBook152
