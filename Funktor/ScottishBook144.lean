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
import FormalConjectures.ScottishBook.«144»
import FormalConjecturesForMathlib.SetTheory.Cardinal.DisjointSubsets
import FormalConjecturesForMathlib.Topology.MetricSpace.Cardinality
import FormalConjecturesForMathlib.MeasureTheory.Measure.Lebesgue.CantorSet
import FormalConjecturesForMathlib.Topology.Instances.CantorSetCardinal
import Mathlib.MeasureTheory.Constructions.Polish.Basic

/-!
# Scottish Book Problem 144: a one-to-one map of the ball with fat images of open sets

Proofs of `ScottishBook144.scottish_book_144` and `variants.closed_ball` (our own cardinal
construction, not Mauldin's Borel map; no measurability is claimed for the map built there) and
of `variants.measurable` (a Borel variant of the same gluing, with standard tools: a different
argument from Mauldin's route through Mazurkiewicz's theorem).

Cardinal construction. A nontrivial separable normed space has `𝔠` points, and so does each
nonempty open subset. The basic balls `Vₙ` (centres in a dense sequence, radii `1 / (k + 1)`) form
a countable π-base. A greedy choice along a well-order of `ℕ × E` of minimal order type gives
pairwise disjoint `Cₙ ⊆ Vₙ` with `𝔠` points each. Then `Cₙ` is mapped bijectively onto the
interval `(2^{-n-2}, 2^{-n-1})` and the remaining points injectively into `(1/2, 1)`. Every
nonempty open `U` contains some `Cₙ`, so its image contains an interval
(`exists_injective_Ioo_subset_image`; completeness is not used).

Borel construction. Now `Cₙ` is a scaled copy of the Cantor set on a segment inside `Vₙ` minus
the earlier pieces (`exists_good`, `acc_spec`): compact, uncountable and with empty interior
(the Cantor set has measure zero), so finitely many pieces never fill a ball. Each `Cₙ` is Borel
isomorphic to its interval (Borel isomorphism theorem), the rest of the space is mapped into
`(1/2, 1)` by a Borel injection, and the glued map is Borel
(`exists_measurable_injective_Ioo_subset_image`). Images of open sets are Borel by the
Lusin–Souslin theorem.
-/

namespace Funktor.ScottishBook144

open Set Cardinal MeasureTheory

/-- The target intervals `(2^{-n-2}, 2^{-n-1})`. -/
noncomputable def I (n : ℕ) : Set ℝ := Ioo ((1 / 2 : ℝ) ^ (n + 2)) ((1 / 2) ^ (n + 1))

lemma I_lt (n : ℕ) : (1 / 2 : ℝ) ^ (n + 2) < (1 / 2) ^ (n + 1) := by
  rw [pow_succ _ (n + 1)]
  exact mul_lt_of_lt_one_right (by positivity) (by norm_num)

lemma I_subset (n : ℕ) : I n ⊆ Ioo 0 (1 / 2) := fun t ht ↦
  ⟨lt_trans (by positivity) ht.1, ht.2.trans_le (by
    simpa using pow_le_pow_of_le_one (by norm_num : (0 : ℝ) ≤ 1 / 2) (by norm_num)
      (Nat.le_add_left 1 n))⟩

lemma eq_of_mem_I {n m : ℕ} {t : ℝ} (hn : t ∈ I n) (hm : t ∈ I m) : n = m := by
  have key : ∀ {a b : ℕ}, a < b → t ∈ I a → t ∈ I b → False := by
    intro a b hab ha hb
    have : (1 / 2 : ℝ) ^ (b + 1) ≤ (1 / 2) ^ (a + 2) :=
      pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega)
    exact absurd (ha.1.trans (hb.2.trans_le this)) (lt_irrefl _)
  rcases lt_trichotomy n m with h | h | h
  · exact (key h hn hm).elim
  · exact h
  · exact (key h hm hn).elim

/-- In a nontrivial separable real normed space there is an injective map into `(0, 1)` under
which the image of every nonempty open set contains a nondegenerate open interval. -/
theorem exists_injective_Ioo_subset_image (E : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace.SeparableSpace E] [Nontrivial E] :
    ∃ f : E → ℝ, Function.Injective f ∧ (∀ x, f x ∈ Ioo 0 1) ∧
      ∀ U : Set E, IsOpen U → U.Nonempty → ∃ a b, a < b ∧ Ioo a b ⊆ f '' U := by
  classical
  have hE : #E = 𝔠 := le_antisymm (mk_le_continuum_of_separableSpace E) (by
    simpa [mk_univ] using continuum_le_cardinal_of_isOpen ℝ (E := E) isOpen_univ univ_nonempty)
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  -- the basic balls
  set V : ℕ → Set E := fun n ↦ Metric.ball (u n.unpair.1) (1 / (n.unpair.2 + 1)) with hV
  have hVcard : ∀ n, #(V n) = #E := fun n ↦ le_antisymm (mk_set_le _) (hE ▸
    continuum_le_cardinal_of_isOpen ℝ Metric.isOpen_ball
      (Metric.nonempty_ball.2 Nat.one_div_pos_of_nat))
  obtain ⟨C, hCV, hCdisj, hCcard⟩ :=
    exists_pairwise_disjoint_subsets V (hE ▸ aleph0_le_continuum) hVcard
  have he : ∀ n, Nonempty (C n ≃ I n) := fun n ↦
    Cardinal.eq.1 ((hCcard n).trans (hE.trans (mk_Ioo_real (I_lt n)).symm))
  have e := fun n ↦ (he n).some
  obtain ⟨g⟩ := (le_def E (Ioo (1 / 2 : ℝ) 1)).1
    (hE.trans_le (mk_Ioo_real (by norm_num : (1 / 2 : ℝ) < 1)).ge)
  have hC1 : ∀ {x n m}, x ∈ C n → x ∈ C m → n = m := fun hn hm ↦ by
    by_contra h
    exact Set.disjoint_left.1 (hCdisj h) hn hm
  -- the glued map
  let f : E → ℝ := fun x ↦ if h : ∃ n, x ∈ C n then (e h.choose ⟨x, h.choose_spec⟩ : ℝ) else g x
  have hf1 : ∀ n x (hx : x ∈ C n), f x = e n ⟨x, hx⟩ := by
    intro n x hx
    have h : ∃ n, x ∈ C n := ⟨n, hx⟩
    simp only [f, dif_pos h]
    obtain rfl := hC1 h.choose_spec hx
    rfl
  have hf2 : ∀ x, (¬ ∃ n, x ∈ C n) → f x = g x := fun x hx ↦ by simp only [f, dif_neg hx]
  refine ⟨f, fun x y hxy ↦ ?_, fun x ↦ ?_, fun U hU hUne ↦ ?_⟩
  · by_cases hx : ∃ n, x ∈ C n <;> by_cases hy : ∃ n, y ∈ C n
    · obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      rw [hf1 n x hn, hf1 m y hm] at hxy
      obtain rfl : n = m := eq_of_mem_I (e n ⟨x, hn⟩).2 (hxy ▸ (e m ⟨y, hm⟩).2)
      exact congrArg Subtype.val ((e n).injective (Subtype.ext hxy))
    · obtain ⟨n, hn⟩ := hx
      rw [hf1 n x hn, hf2 y hy] at hxy
      have h1 := (I_subset n (e n ⟨x, hn⟩).2).2
      have h2 := (g y).2.1
      linarith
    · obtain ⟨m, hm⟩ := hy
      rw [hf2 x hx, hf1 m y hm] at hxy
      have h1 := (I_subset m (e m ⟨y, hm⟩).2).2
      have h2 := (g x).2.1
      linarith
    · rw [hf2 x hx, hf2 y hy] at hxy
      exact g.injective (Subtype.ext hxy)
  · by_cases hx : ∃ n, x ∈ C n
    · obtain ⟨n, hn⟩ := hx
      rw [hf1 n x hn]
      have := I_subset n (e n ⟨x, hn⟩).2
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    · rw [hf2 x hx]
      exact ⟨lt_trans (by norm_num) (g x).2.1, (g x).2.2⟩
  · obtain ⟨x, hx⟩ := hUne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.1 hu x (1 / (k + 1)) Nat.one_div_pos_of_nat
    have hCU : C (Nat.pair m k) ⊆ U := fun y hy ↦ by
      have hy := hCV _ hy
      simp only [hV, Nat.unpair_pair, Metric.mem_ball] at hy
      refine hball (Metric.mem_ball.2 ?_)
      calc dist y x ≤ dist y (u m) + dist x (u m) := dist_triangle_right _ _ _
        _ < 1 / (k + 1) + 1 / (k + 1) := add_lt_add hy hm
        _ < r := by linarith
    refine ⟨_, _, I_lt (Nat.pair m k), fun t ht ↦ ?_⟩
    set y := (e (Nat.pair m k)).symm ⟨t, ht⟩
    exact ⟨y.1, hCU y.2, by rw [hf1 _ y.1 y.2, Subtype.coe_eta, Equiv.apply_symm_apply]⟩

lemma volume_pos_of_Ioo_subset {S : Set ℝ} {a b : ℝ} (hab : a < b) (h : Ioo a b ⊆ S) :
    0 < volume S :=
  (by simpa using hab : 0 < volume (Ioo a b)).trans_le (measure_mono h)

theorem scottish_book_144 : type_of% ScottishBook144.scottish_book_144 := by
  intro E _ _ _ _ _
  obtain ⟨f, hinj, hmaps, hI⟩ := exists_injective_Ioo_subset_image E
  refine ⟨f, hinj.injOn, fun x _ ↦ hmaps x, fun U hU _ hne ↦ ?_⟩
  obtain ⟨a, b, hab, hsub⟩ := hI U hU hne
  exact volume_pos_of_Ioo_subset hab hsub

theorem scottish_book_144_closed_ball :
    type_of% ScottishBook144.scottish_book_144.variants.closed_ball := by
  intro E _ _ _ _ _
  obtain ⟨f, hinj, hmaps, hI⟩ := exists_injective_Ioo_subset_image E
  refine ⟨f, hinj.injOn, fun x _ ↦ hmaps x, fun W hW hne ↦ ?_⟩
  rw [← closure_ball (0 : E) one_ne_zero] at hne
  obtain ⟨a, b, hab, hsub⟩ := hI _ (hW.inter Metric.isOpen_ball)
    ((closure_inter_open_nonempty_iff hW).1 (inter_comm W _ ▸ hne) |>.mono fun _ h ↦ ⟨h.2, h.1⟩)
  refine volume_pos_of_Ioo_subset hab (hsub.trans ?_)
  exact image_mono (inter_subset_inter_right _ Metric.ball_subset_closedBall)

section Measurable

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- A compact uncountable subset of `W` with empty interior. -/
def Good (W K : Set E) : Prop := IsCompact K ∧ K ⊆ W ∧ interior K = ∅ ∧ ¬ K.Countable

/-- Every nonempty open set contains a compact uncountable set with empty interior: a scaled copy
of the Cantor set on a segment. -/
lemma exists_good [Nontrivial E] {W : Set E} (hW : IsOpen W) (hne : W.Nonempty) :
    ∃ K, Good W K := by
  obtain ⟨x, hx⟩ := hne
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hW x hx
  obtain ⟨v, hv⟩ := exists_norm_eq E (zero_le_one : (0 : ℝ) ≤ 1)
  have hv0 : v ≠ 0 := by rintro rfl; simp at hv
  set φ : ℝ → E := fun t ↦ x + (t * (r / 2)) • v with hφ
  have hφc : Continuous φ := by fun_prop
  have hφi : Function.Injective φ := by
    intro s t hst
    have h1 : (s * (r / 2)) • v = (t * (r / 2)) • v := add_left_cancel hst
    exact mul_right_cancel₀ (by positivity) (smul_left_injective ℝ hv0 h1)
  refine ⟨φ '' cantorSet, isCompact_cantorSet.image hφc, ?_, ?_, ?_⟩
  · rintro _ ⟨t, ht, rfl⟩
    apply hball
    have h01 := cantorSet_subset_unitInterval ht
    rw [Metric.mem_ball, dist_eq_norm]
    simp only [φ, add_sub_cancel_left, norm_smul, hv, mul_one, Real.norm_eq_abs]
    rw [abs_of_nonneg (mul_nonneg h01.1 (by positivity))]
    nlinarith [h01.1, h01.2]
  · rw [eq_empty_iff_forall_notMem]
    intro y hy
    obtain ⟨t, -, rfl⟩ := interior_subset hy
    have hO : IsOpen (φ ⁻¹' interior (φ '' cantorSet)) := isOpen_interior.preimage hφc
    have hsub : φ ⁻¹' interior (φ '' cantorSet) ⊆ cantorSet := fun s hs ↦ by
      obtain ⟨s', hs', he⟩ := interior_subset hs
      exact hφi he ▸ hs'
    have h1 : 0 < volume (φ ⁻¹' interior (φ '' cantorSet)) := hO.measure_pos volume ⟨t, hy⟩
    have h2 := h1.trans_le (measure_mono hsub)
    simp [Real.volume_cantorSet] at h2
  · intro hc
    exact not_countable_cantorSet ((hc.preimage hφi).mono (subset_preimage_image _ _))

open Classical in
/-- A chosen `Good` subset of `W` (empty if there is none). -/
noncomputable def pick (W : Set E) : Set E := if h : ∃ K, Good W K then h.choose else ∅

lemma good_pick [Nontrivial E] {W : Set E} (hW : IsOpen W) (hne : W.Nonempty) :
    Good W (pick W) := by
  have h := exists_good hW hne
  rw [pick, dif_pos h]
  exact h.choose_spec

/-- The union of the pieces chosen before step `n`. -/
noncomputable def acc (V : ℕ → Set E) : ℕ → Set E
  | 0 => ∅
  | n + 1 => acc V n ∪ pick (V n \ acc V n)

/-- The `n`-th piece: a `Good` subset of `V n` avoiding the earlier pieces. -/
noncomputable def piece (V : ℕ → Set E) (n : ℕ) : Set E := pick (V n \ acc V n)

lemma acc_spec [Nontrivial E] {V : ℕ → Set E} (hV : ∀ n, IsOpen (V n) ∧ (V n).Nonempty)
    (n : ℕ) : IsClosed (acc V n) ∧ interior (acc V n) = ∅ ∧ Good (V n \ acc V n) (piece V n) := by
  have hgood : ∀ n, IsClosed (acc V n) → interior (acc V n) = ∅ →
      Good (V n \ acc V n) (piece V n) := fun n hc hi ↦ by
    refine good_pick ((hV n).1.sdiff hc) ?_
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have := interior_maximal h (hV n).1
    rw [hi, subset_empty_iff] at this
    exact (hV n).2.ne_empty this
  induction n with
  | zero => exact ⟨isClosed_empty, interior_empty, hgood 0 isClosed_empty interior_empty⟩
  | succ n ih =>
    obtain ⟨hc, hi, hg⟩ := ih
    have hc' : IsClosed (acc V (n + 1)) := hc.union hg.1.isClosed
    have hi' : interior (acc V (n + 1)) = ∅ := by
      change interior (acc V n ∪ piece V n) = ∅
      rw [union_comm, interior_union_isClosed_of_interior_empty hg.1.isClosed hi, hg.2.2.1]
    exact ⟨hc', hi', hgood _ hc' hi'⟩

omit [NormedSpace ℝ E] in
lemma acc_mono (V : ℕ → Set E) : Monotone (acc V) :=
  monotone_nat_of_le_succ fun _ ↦ subset_union_left

lemma piece_disjoint [Nontrivial E] {V : ℕ → Set E} (hV : ∀ n, IsOpen (V n) ∧ (V n).Nonempty)
    {m n : ℕ} (h : m ≠ n) : Disjoint (piece V m) (piece V n) := by
  have key : ∀ {a b : ℕ}, a < b → Disjoint (piece V a) (piece V b) := fun {a b} hab ↦ by
    have h1 : piece V a ⊆ acc V b :=
      (subset_union_right : piece V a ⊆ acc V (a + 1)).trans (acc_mono V hab)
    have h2 : piece V b ⊆ V b \ acc V b := (acc_spec hV b).2.2.2.1
    exact Set.disjoint_left.2 fun x hx hx' ↦ (h2 hx').2 (h1 hx)
  rcases lt_or_gt_of_ne h with h | h
  · exact key h
  · exact (key h).symm

/-- In a nontrivial separable Banach space there is a Borel injection into `(0, 1)` under which
the image of every nonempty open set contains a nondegenerate open interval. -/
theorem exists_measurable_injective_Ioo_subset_image (E : Type) [NormedAddCommGroup E]
    [NormedSpace ℝ E] [CompleteSpace E] [TopologicalSpace.SeparableSpace E] [Nontrivial E]
    [MeasurableSpace E] [BorelSpace E] :
    ∃ f : E → ℝ, Measurable f ∧ Function.Injective f ∧ (∀ x, f x ∈ Ioo 0 1) ∧
      ∀ U : Set E, IsOpen U → U.Nonempty → ∃ a b, a < b ∧ Ioo a b ⊆ f '' U := by
  classical
  obtain ⟨u, hu⟩ := TopologicalSpace.exists_dense_seq E
  set V : ℕ → Set E := fun n ↦ Metric.ball (u n.unpair.1) (1 / (n.unpair.2 + 1)) with hV
  have hVo : ∀ n, IsOpen (V n) ∧ (V n).Nonempty := fun n ↦
    ⟨Metric.isOpen_ball, Metric.nonempty_ball.2 Nat.one_div_pos_of_nat⟩
  set C : ℕ → Set E := piece V with hCdef
  have hC : ∀ n, Good (V n \ acc V n) (C n) := fun n ↦ (acc_spec hVo n).2.2
  have hCV : ∀ n, C n ⊆ V n := fun n ↦ (hC n).2.1.trans sdiff_subset
  have hCm : ∀ n, MeasurableSet (C n) := fun n ↦ (hC n).1.isClosed.measurableSet
  have hC1 : ∀ {x n m}, x ∈ C n → x ∈ C m → n = m := fun hn hm ↦ by
    by_contra h
    exact Set.disjoint_left.1 (piece_disjoint hVo h) hn hm
  -- Borel isomorphisms of the pieces onto the target intervals
  have hIc : ∀ {a b : ℝ}, a < b → ¬ Countable (Ioo a b) := fun hab hc ↦ by
    have := (Set.countable_coe_iff.1 hc).measure_zero volume
    simp at this
    linarith
  have e : ∀ n, C n ≃ᵐ I n := fun n ↦ by
    haveI : PolishSpace (C n) := (hC n).1.isClosed.polishSpace
    haveI : PolishSpace (I n) := isOpen_Ioo.polishSpace
    exact PolishSpace.measurableEquivOfNotCountable
      (fun h ↦ (hC n).2.2.2 (Set.countable_coe_iff.1 h)) (hIc (I_lt n))
  -- a Borel injection of the rest into `(1/2, 1)`
  obtain ⟨g₀, hg₀m, hg₀i⟩ := MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated E
  have : PolishSpace (Ioo (1 / 2 : ℝ) 1) := isOpen_Ioo.polishSpace
  set j := (PolishSpace.measurableEquivNatBoolOfNotCountable
    (hIc (by norm_num : (1 / 2 : ℝ) < 1))).symm
  set g : E → Ioo (1 / 2 : ℝ) 1 := fun x ↦ j (g₀ x) with hg
  have hgm : Measurable g := j.measurable.comp hg₀m
  have hgi : Function.Injective g := j.injective.comp hg₀i
  -- the glued map
  let f : E → ℝ := fun x ↦ if h : ∃ n, x ∈ C n then (e h.choose ⟨x, h.choose_spec⟩ : ℝ) else g x
  have hf1 : ∀ n x (hx : x ∈ C n), f x = e n ⟨x, hx⟩ := by
    intro n x hx
    have h : ∃ n, x ∈ C n := ⟨n, hx⟩
    simp only [f, dif_pos h]
    obtain rfl := hC1 h.choose_spec hx
    rfl
  have hf2 : ∀ x, (¬ ∃ n, x ∈ C n) → f x = g x := fun x hx ↦ by simp only [f, dif_neg hx]
  refine ⟨f, fun A hA ↦ ?_, fun x y hxy ↦ ?_, fun x ↦ ?_, fun U hU hUne ↦ ?_⟩
  · have hpre : f ⁻¹' A = (⋃ n, Subtype.val '' ((fun y : C n ↦ (e n y : ℝ)) ⁻¹' A)) ∪
        ((⋃ n, C n)ᶜ ∩ (fun x ↦ (g x : ℝ)) ⁻¹' A) := by
      ext x
      by_cases hx : ∃ n, x ∈ C n
      · obtain ⟨n, hn⟩ := hx
        simp only [mem_preimage, hf1 n x hn, mem_union, mem_iUnion, mem_image, mem_inter_iff,
          mem_compl_iff]
        constructor
        · exact fun h ↦ Or.inl ⟨n, ⟨x, hn⟩, h, rfl⟩
        · rintro (⟨m, ⟨y, hy⟩, hyA, rfl⟩ | ⟨h, -⟩)
          · obtain rfl := hC1 hy hn
            exact hyA
          · exact (h ⟨n, hn⟩).elim
      · simp only [mem_preimage, hf2 x hx, mem_union, mem_iUnion, mem_image, mem_inter_iff,
          mem_compl_iff]
        constructor
        · exact fun h ↦ Or.inr ⟨hx, h⟩
        · rintro (⟨m, ⟨y, hy⟩, -, rfl⟩ | ⟨-, h⟩)
          · exact (hx ⟨m, hy⟩).elim
          · exact h
    rw [hpre]
    refine (MeasurableSet.iUnion fun n ↦ (hCm n).subtype_image ?_).union
      ((MeasurableSet.iUnion hCm).compl.inter ?_)
    · exact (measurable_subtype_coe.comp (e n).measurable) hA
    · exact (measurable_subtype_coe.comp hgm) hA
  · by_cases hx : ∃ n, x ∈ C n <;> by_cases hy : ∃ n, y ∈ C n
    · obtain ⟨n, hn⟩ := hx
      obtain ⟨m, hm⟩ := hy
      rw [hf1 n x hn, hf1 m y hm] at hxy
      obtain rfl : n = m := eq_of_mem_I (e n ⟨x, hn⟩).2 (hxy ▸ (e m ⟨y, hm⟩).2)
      exact congrArg Subtype.val ((e n).injective (Subtype.ext hxy))
    · obtain ⟨n, hn⟩ := hx
      rw [hf1 n x hn, hf2 y hy] at hxy
      have h1 := (I_subset n (e n ⟨x, hn⟩).2).2
      have h2 := (g y).2.1
      linarith
    · obtain ⟨m, hm⟩ := hy
      rw [hf2 x hx, hf1 m y hm] at hxy
      have h1 := (I_subset m (e m ⟨y, hm⟩).2).2
      have h2 := (g x).2.1
      linarith
    · rw [hf2 x hx, hf2 y hy] at hxy
      exact hgi (Subtype.ext hxy)
  · by_cases hx : ∃ n, x ∈ C n
    · obtain ⟨n, hn⟩ := hx
      rw [hf1 n x hn]
      have := I_subset n (e n ⟨x, hn⟩).2
      exact ⟨this.1, this.2.trans (by norm_num)⟩
    · rw [hf2 x hx]
      exact ⟨lt_trans (by norm_num) (g x).2.1, (g x).2.2⟩
  · obtain ⟨x, hx⟩ := hUne
    obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 hU x hx
    obtain ⟨k, hk⟩ := exists_nat_one_div_lt (half_pos hr)
    obtain ⟨m, hm⟩ := Metric.denseRange_iff.1 hu x (1 / (k + 1)) Nat.one_div_pos_of_nat
    have hCU : C (Nat.pair m k) ⊆ U := fun y hy ↦ by
      have hy := hCV _ hy
      simp only [hV, Nat.unpair_pair, Metric.mem_ball] at hy
      refine hball (Metric.mem_ball.2 ?_)
      calc dist y x ≤ dist y (u m) + dist x (u m) := dist_triangle_right _ _ _
        _ < 1 / (k + 1) + 1 / (k + 1) := add_lt_add hy hm
        _ < r := by linarith
    refine ⟨_, _, I_lt (Nat.pair m k), fun t ht ↦ ?_⟩
    set y := (e (Nat.pair m k)).symm ⟨t, ht⟩
    exact ⟨y.1, hCU y.2, by rw [hf1 _ y.1 y.2, Subtype.coe_eta, MeasurableEquiv.apply_symm_apply]⟩

end Measurable

theorem scottish_book_144_variants_measurable :
    type_of% ScottishBook144.scottish_book_144.variants.measurable := by
  intro E _ _ _ _ _ _ _
  obtain ⟨f, hm, hinj, hmaps, hI⟩ := exists_measurable_injective_Ioo_subset_image E
  refine ⟨f, hm, hinj.injOn, fun x _ ↦ hmaps x, fun U hU _ hne ↦
    ⟨hU.measurableSet.image_of_measurable_injOn hm hinj.injOn, ?_⟩⟩
  obtain ⟨a, b, hab, hsub⟩ := hI U hU hne
  exact volume_pos_of_Ioo_subset hab hsub

end Funktor.ScottishBook144
