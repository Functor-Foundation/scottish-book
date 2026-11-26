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
import FormalConjectures.ScottishBook.«40»
import FormalConjecturesForMathlib.MeasureTheory.Constructions.Polish.ProjectiveClosure

/-!
# Scottish Book Problem 40 (Banach, Ulam): proof of Mauldin's theorem

If the reals carry a well-ordering `≺` of type `ω₁` whose graph is projective, there is no
countably additive extension of Lebesgue measure to the projective subsets of `(0, 1)` (Mauldin,
Colloq. Math. 46 (1982)). The proof is an Ulam matrix built from projective sets.

* Every initial segment `{x | x ≺ y}` is countable, so it is enumerated by a sequence of reals,
  coded by one real `z` through a Borel isomorphism `ℝ ≃ (ℕ → ℝ)`; let `z(y)` be the `≺`-least
  code of the segment of `y`, and `i(y, x)` the first index at which `x` appears.
* `C n x = {y ∈ (0, 1) | x ≺ y, i(y, x) = n}` is projective: it is defined from `≺`, Borel sets
  and quantifiers over the reals.
* For fixed `n` the sets `C n x` are pairwise disjoint; for fixed `x` they partition
  `{y ∈ (0, 1) | x ≺ y}`, which is co-countable in `(0, 1)` and so has measure `1`.
* Hence each `x` has `n` and `k ≠ 0` with `μ (C n x) > 1 / k`; uncountably many `x` share the
  same `(n, k)`, and `k` of them give disjoint sets of total measure `> 1` inside `(0, 1)`.

The congruence requirement of the problem is not used, and of Lebesgue measure only `μ (0, 1) = 1`
and `μ C = 0` for countable `C` are: this is `scottish_book_40.variants.diffuse`.
-/

open Set MeasureTheory Function
open scoped ENNReal

namespace Funktor.ScottishBook40

open _root_.ScottishBook40 (IsBanachUlamMeasure ProjectiveWellOrderOmegaOne)

/-- If every projective set is Lebesgue measurable, Lebesgue measure is a Banach–Ulam measure. -/
theorem scottish_book_40.variants.of_nullMeasurableSet :
    type_of% _root_.ScottishBook40.scottish_book_40.variants.of_nullMeasurableSet := by
  intro h
  refine ⟨fun s ↦ volume s, ?_, fun A _ _ ↦ rfl, ?_⟩
  · intro A _ hproj hdisj _
    exact measure_iUnion₀ (hdisj.mono fun i j hij ↦ hij.aedisjoint) fun k ↦ h _ (hproj k)
  · rintro A B - - - - g hg rfl
    exact (_root_.ScottishBook40.volume_isometry_invariant A g hg).symm

section Measure

variable {μ : Set ℝ → ℝ≥0∞}

/-- `U = (0, 1)`. -/
local notation "U" => Ioo (0 : ℝ) 1

/-- The hypotheses of `scottish_book_40.variants.diffuse`: countable additivity on projective
subsets of `(0, 1)`, total mass `1`, and vanishing on countable sets. -/
def IsDiffuseProb (μ : Set ℝ → ℝ≥0∞) : Prop :=
  (∀ A : ℕ → Set ℝ, (∀ k, A k ⊆ U) → (∀ k, IsProjective (A k)) →
      Pairwise (Disjoint on A) → IsProjective (⋃ k, A k) → μ (⋃ k, A k) = ∑' k, μ (A k)) ∧
    μ U = 1 ∧ ∀ C ⊆ U, C.Countable → μ C = 0

theorem isDiffuseProb_of_isBanachUlamMeasure (hμ : IsBanachUlamMeasure μ) : IsDiffuseProb μ :=
  ⟨hμ.1, by rw [hμ.2.1 _ subset_rfl measurableSet_Ioo, Real.volume_Ioo]; simp,
    fun C hC hc ↦ by rw [hμ.2.1 C hC hc.measurableSet, hc.measure_zero]⟩

namespace IsDiffuseProb

theorem empty (hμ : IsDiffuseProb μ) : μ ∅ = 0 :=
  hμ.2.2 ∅ (empty_subset _) countable_empty

/-- Finite additivity on projective subsets of `(0, 1)`. -/
theorem union (hμ : IsDiffuseProb μ) {A B : Set ℝ} (hA : A ⊆ U) (hB : B ⊆ U)
    (hAp : IsProjective A) (hBp : IsProjective B) (hAB : Disjoint A B) :
    μ (A ∪ B) = μ A + μ B := by
  let S : ℕ → Set ℝ := fun k ↦ if k = 0 then A else if k = 1 then B else ∅
  have hS : ∀ k, S k ⊆ U ∧ IsProjective (S k) := by
    intro k; simp only [S]; split_ifs <;> simp_all
  have hU : ⋃ k, S k = A ∪ B := by
    refine Subset.antisymm (iUnion_subset fun k ↦ ?_)
      (union_subset (subset_iUnion S 0) (subset_iUnion S 1))
    simp only [S]; split_ifs <;> simp
  have hd : Pairwise (Disjoint on S) := by
    intro i j hij
    simp only [onFun, S]
    split_ifs <;> first | exact hAB | exact hAB.symm | simp_all
  rw [← hU, hμ.1 S (fun k ↦ (hS k).1) (fun k ↦ (hS k).2) hd (hU ▸ hAp.union hBp),
    tsum_eq_sum (s := {0, 1}) fun k hk ↦ ?_]
  · simp [S]
  · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    simp [S, hk.1, hk.2, hμ.empty]

theorem mono (hμ : IsDiffuseProb μ) {A B : Set ℝ} (hB : B ⊆ U)
    (hAp : IsProjective A) (hBp : IsProjective B) (hAB : A ⊆ B) : μ A ≤ μ B := by
  rw [← union_sdiff_cancel hAB,
    hμ.union (hAB.trans hB) (sdiff_subset.trans hB) hAp (hBp.diff hAp) disjoint_sdiff_right]
  exact le_self_add

/-- Finite additivity over a finset of pairwise disjoint projective subsets of `(0, 1)`. -/
theorem biUnion (hμ : IsDiffuseProb μ) {D : ℝ → Set ℝ} (hD : ∀ x, D x ⊆ U)
    (hDp : ∀ x, IsProjective (D x)) (hdisj : Pairwise (Disjoint on D)) (T : Finset ℝ) :
    IsProjective (⋃ x ∈ T, D x) ∧ μ (⋃ x ∈ T, D x) = ∑ x ∈ T, μ (D x) := by
  classical
  induction T using Finset.induction_on with
  | empty => simp [hμ.empty]
  | insert a s ha ih =>
    rw [Finset.set_biUnion_insert, Finset.sum_insert ha]
    refine ⟨(hDp a).union ih.1, ?_⟩
    rw [hμ.union (hD a) (iUnion₂_subset fun x _ ↦ hD x) (hDp a) ih.1
      (disjoint_iUnion₂_right.mpr fun x hx ↦ hdisj (by rintro rfl; exact ha hx)), ih.2]

end IsDiffuseProb

end Measure

section Matrix

theorem not_countable_seq : ¬ Countable (ℕ → ℝ) := fun _ ↦
  not_countable (α := ℝ) (Injective.countable (f := fun x (_ : ℕ) ↦ x) fun _ _ h ↦ congrFun h 0)

/-- A Borel isomorphism coding sequences of reals by reals. -/
noncomputable def E : ℝ ≃ᵐ (ℕ → ℝ) :=
  PolishSpace.measurableEquivOfNotCountable not_countable not_countable_seq

@[fun_prop]
theorem measurable_E_apply (n : ℕ) : Measurable fun z ↦ E z n :=
  (measurable_pi_apply n).comp E.measurable

variable (r : ℝ → ℝ → Prop) [IsWellOrder ℝ r]

/-- `z` codes a sequence listing every predecessor of `y`. -/
def Codes (y z : ℝ) : Prop := ∀ x, r x y → ∃ n, E z n = x

/-- `z` is the least code of the predecessors of `y`. -/
def LeastCode (y z : ℝ) : Prop := Codes r y z ∧ ∀ z', r z' z → ¬ Codes r y z'

/-- The sets `M n x`: codes whose sequence lists `x` first at index `n`. -/
def M (n : ℕ) (x : ℝ) : Set ℝ := {z | E z n = x ∧ ∀ m < n, E z m ≠ x}

/-- The Ulam matrix: `y ∈ C n x` iff `y ∈ (0, 1)`, `x ≺ y` and `x` first appears at index `n` in
the least code of the predecessors of `y`. -/
def C (n : ℕ) (x : ℝ) : Set ℝ :=
  Ioo 0 1 ∩ {y | r x y} ∩ Prod.fst '' ({p : ℝ × ℝ | LeastCode r p.1 p.2} ∩ Prod.snd ⁻¹' M n x)

variable {r}

theorem countable_seg (hr : Ordinal.type r = (Cardinal.aleph 1).ord) (y : ℝ) :
    {x | r x y}.Countable := by
  rw [← Cardinal.le_aleph0_iff_set_countable, ← Cardinal.lt_aleph_one_iff]
  have h := Ordinal.typein_lt_type r y
  rwa [hr, Cardinal.lt_ord, Ordinal.card_typein] at h

theorem exists_codes (hr : Ordinal.type r = (Cardinal.aleph 1).ord) (y : ℝ) :
    ∃ z, Codes r y z := by
  rcases {x | r x y}.eq_empty_or_nonempty with h | h
  · exact ⟨0, fun x hx ↦ (h.subset hx).elim⟩
  · obtain ⟨f, hf⟩ := (countable_seg hr y).exists_eq_range h
    refine ⟨E.symm f, fun x hx ↦ ?_⟩
    obtain ⟨n, rfl⟩ : x ∈ range f := hf ▸ hx
    exact ⟨n, by simp⟩

theorem exists_leastCode (hr : Ordinal.type r = (Cardinal.aleph 1).ord) (y : ℝ) :
    ∃ z, LeastCode r y z := by
  obtain ⟨z, hz, hmin⟩ :=
    (IsWellFounded.wf : WellFounded r).has_min {z | Codes r y z} (exists_codes hr y)
  exact ⟨z, hz, fun z' hz' hc ↦ hmin z' hc hz'⟩

theorem LeastCode.unique {y z z' : ℝ} (h : LeastCode r y z) (h' : LeastCode r y z') : z = z' := by
  rcases trichotomous_of r z z' with hzz | hzz | hzz
  · exact (h'.2 z hzz h.1).elim
  · exact hzz
  · exact (h.2 z' hzz h'.1).elim

omit [IsWellOrder ℝ r] in
theorem mem_C {n : ℕ} {x y : ℝ} :
    y ∈ C r n x ↔ y ∈ Ioo 0 1 ∧ r x y ∧ ∃ z, LeastCode r y z ∧ z ∈ M n x := by
  simp only [C, mem_inter_iff, mem_ofPred_eq, mem_image, mem_preimage, Prod.exists, and_assoc]
  constructor
  · rintro ⟨h1, h2, a, b, h3, h4, rfl⟩
    exact ⟨h1, h2, b, h3, h4⟩
  · rintro ⟨h1, h2, z, h3, h4⟩
    exact ⟨h1, h2, y, z, h3, h4, rfl⟩

omit [IsWellOrder ℝ r] in
theorem C_subset (n : ℕ) (x : ℝ) : C r n x ⊆ Ioo 0 1 := fun _ hy ↦ (mem_C.mp hy).1

theorem disjoint_C_left (n : ℕ) : Pairwise (Disjoint on fun x ↦ C r n x) := by
  intro x x' hxx'
  refine disjoint_left.mpr fun y hy hy' ↦ hxx' ?_
  obtain ⟨-, -, z, hz, hzM⟩ := mem_C.mp hy
  obtain ⟨-, -, z', hz', hzM'⟩ := mem_C.mp hy'
  rw [hz.unique hz'] at hzM
  exact hzM.1.symm.trans hzM'.1

theorem disjoint_C_right (x : ℝ) : Pairwise (Disjoint on fun n ↦ C r n x) :=
  (pairwise_disjoint_on _).2 fun n m hnm ↦ disjoint_left.mpr fun y hy hy' ↦ by
    obtain ⟨-, -, z, hz, hzM⟩ := mem_C.mp hy
    obtain ⟨-, -, z', hz', hzM'⟩ := mem_C.mp hy'
    rw [hz.unique hz'] at hzM
    exact hzM'.2 n hnm hzM.1

theorem iUnion_C (hr : Ordinal.type r = (Cardinal.aleph 1).ord) (x : ℝ) :
    ⋃ n, C r n x = Ioo 0 1 ∩ {y | r x y} := by
  classical
  refine Subset.antisymm (iUnion_subset fun n y hy ↦ ⟨(mem_C.mp hy).1, (mem_C.mp hy).2.1⟩) ?_
  rintro y ⟨h1, h2⟩
  obtain ⟨z, hz⟩ := exists_leastCode hr y
  have hex : ∃ n, E z n = x := hz.1 x h2
  exact mem_iUnion.2 ⟨Nat.find hex,
    mem_C.mpr ⟨h1, h2, z, hz, Nat.find_spec hex, fun m hm ↦ Nat.find_min hex hm⟩⟩

/- ### Projectivity -/

variable (hG : IsProjective {p : ℝ × ℝ | r p.1 p.2})
include hG

omit [IsWellOrder ℝ r] in
theorem isProjective_seg (x : ℝ) : IsProjective {y | r x y} :=
  hG.preimage (f := fun y : ℝ ↦ (x, y)) (by fun_prop)

omit [IsWellOrder ℝ r] in
theorem isProjective_codes : IsProjective {p : ℝ × ℝ | Codes r p.1 p.2} := by
  have hN : MeasurableSet {q : (ℝ × ℝ) × ℝ | ∀ n, E q.1.2 n ≠ q.2} := by measurability
  have : {p : ℝ × ℝ | Codes r p.1 p.2} = (Prod.fst '' ((fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.1)) ⁻¹'
      {p : ℝ × ℝ | r p.1 p.2} ∩ {q : (ℝ × ℝ) × ℝ | ∀ n, E q.1.2 n ≠ q.2}))ᶜ := by
    ext ⟨y, z⟩
    simp [Codes]
  rw [this]
  exact ((hG.preimage (by fun_prop)).inter hN.isProjective).image_fst.compl

omit [IsWellOrder ℝ r] in
theorem isProjective_leastCode : IsProjective {p : ℝ × ℝ | LeastCode r p.1 p.2} := by
  have hK := isProjective_codes hG
  have hR : IsProjective ((fun q : (ℝ × ℝ) × ℝ ↦ (q.2, q.1.2)) ⁻¹' {p : ℝ × ℝ | r p.1 p.2} ∩
      (fun q : (ℝ × ℝ) × ℝ ↦ (q.1.1, q.2)) ⁻¹' {p : ℝ × ℝ | Codes r p.1 p.2})ᶜ :=
    ((hG.preimage (by fun_prop)).inter (hK.preimage (by fun_prop))).compl
  convert hK.inter hR.forall_snd using 1
  ext ⟨y, z⟩
  simp [LeastCode]

omit [IsWellOrder ℝ r] in
theorem isProjective_C (n : ℕ) (x : ℝ) : IsProjective (C r n x) := by
  have hM : MeasurableSet (M n x) := by
    simp only [M, ofPred_and, ofPred_forall]
    measurability
  exact (isOpen_Ioo.isProjective.inter (isProjective_seg hG x)).inter
    ((isProjective_leastCode hG).inter (hM.preimage measurable_snd).isProjective).image_fst

end Matrix

/-- Under a projective well-ordering of the reals of type `ω₁`, no countably additive function on
the projective subsets of `(0, 1)` has total mass `1` and vanishes on countable sets. -/
theorem scottish_book_40.variants.diffuse :
    type_of% _root_.ScottishBook40.scottish_book_40.variants.diffuse := by
  classical
  rintro ⟨r, hwo, hr, hG⟩ ⟨μ, hμ⟩
  replace hμ : IsDiffuseProb μ := hμ
  have hU := isOpen_Ioo (a := (0 : ℝ)) (b := 1) |>.isProjective
  -- each `x` has an entry of the matrix of measure `> 1 / k`
  have hrow (x : ℝ) : ∃ n k : ℕ, (k : ℝ≥0∞)⁻¹ < μ (C r n x) := by
    have hS : μ (Ioo 0 1 ∩ {y | r x y}) = 1 := by
      have hc : (Ioo (0 : ℝ) 1 \ {y | r x y}).Countable := by
        refine ((countable_seg hr x).insert x).mono fun y hy ↦ ?_
        rcases trichotomous_of r x y with h | rfl | h
        · exact (hy.2 h).elim
        · exact mem_insert _ _
        · exact mem_insert_of_mem _ h
      have h := hμ.union inter_subset_left sdiff_subset (hU.inter (isProjective_seg hG x))
        (hU.diff (isProjective_seg hG x)) disjoint_sdiff_inter.symm
      rwa [inter_union_sdiff, hμ.2.1, hμ.2.2 _ sdiff_subset hc, add_zero, eq_comm] at h
    have hsum : ∑' n, μ (C r n x) = 1 := by
      rw [← hS, ← iUnion_C hr x]
      exact (hμ.1 _ (fun n ↦ C_subset n x) (fun n ↦ isProjective_C hG n x) (disjoint_C_right x)
        (iUnion_C hr x ▸ hU.inter (isProjective_seg hG x))).symm
    obtain ⟨n, hn⟩ : ∃ n, μ (C r n x) ≠ 0 := by
      by_contra! h
      simp [h] at hsum
    obtain ⟨k, hk⟩ := ENNReal.exists_inv_nat_lt hn
    exact ⟨n, k, hk⟩
  choose nf kf hk using hrow
  -- some pair `(n, k)` is shared by infinitely many `x`
  obtain ⟨⟨n, k⟩, hp⟩ := Cardinal.exists_uncountable_fiber (fun x ↦ (nf x, kf x))
    (by simp [Cardinal.aleph0_lt_continuum])
  have hp : ((fun x ↦ (nf x, kf x)) ⁻¹' {(n, k)}).Infinite := infinite_coe_iff.1 inferInstance
  have hkx {x : ℝ} (hx : x ∈ (fun x ↦ (nf x, kf x)) ⁻¹' {(n, k)}) :
      (k : ℝ≥0∞)⁻¹ < μ (C r n x) := by
    simp only [mem_preimage, mem_singleton_iff, Prod.mk.injEq] at hx
    simpa [hx.1, hx.2] using hk x
  obtain ⟨x₀, hx₀⟩ := hp.nonempty
  have hk0 : k ≠ 0 := by
    rintro rfl
    simpa using hkx hx₀
  obtain ⟨T, hTs, hTc⟩ := hp.exists_subset_card_eq k
  have hT : T.Nonempty := by rw [← Finset.card_pos, hTc]; exact Nat.pos_of_ne_zero hk0
  have hbig := hμ.biUnion (D := fun x ↦ C r n x) (C_subset n) (isProjective_C hG n)
    (disjoint_C_left n) T
  have hle : μ (⋃ x ∈ T, C r n x) ≤ 1 :=
    hμ.2.1 ▸ hμ.mono subset_rfl hbig.1 hU (iUnion₂_subset fun x _ ↦ C_subset n x)
  have hlt : ∑ _ ∈ T, (k : ℝ≥0∞)⁻¹ < ∑ x ∈ T, μ (C r n x) :=
    ENNReal.sum_lt_sum_of_nonempty hT fun x hx ↦ hkx (hTs hx)
  rw [Finset.sum_const, hTc, nsmul_eq_mul, ENNReal.mul_inv_cancel (by exact_mod_cast hk0)
    (ENNReal.natCast_ne_top k), ← hbig.2] at hlt
  exact hle.not_gt hlt

/-- **Mauldin's theorem** (1982): under a projective well-ordering of the reals of type `ω₁`, no
countably additive measure on the projective subsets of `(0, 1)` extends Lebesgue measure. -/
theorem scottish_book_40 : type_of% _root_.ScottishBook40.scottish_book_40 :=
  fun h ⟨μ, hμ⟩ ↦ scottish_book_40.variants.diffuse h ⟨μ, isDiffuseProb_of_isBanachUlamMeasure hμ⟩

end Funktor.ScottishBook40
