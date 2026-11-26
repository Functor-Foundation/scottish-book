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

public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Cut
public import FormalConjecturesForMathlib.MeasureTheory.Measure.OxtobyUlam.Glue

/-!
# One step of the construction

The state at level `K`: cuts below level `K`, two homeomorphisms `χ₁, χ₂` (charts on the two sides,
the identity off the open unit cube). `Inv` asks that the images of the boundaries of boxes of level
at most `K` be null and that the masses of corresponding cells agree up to the factor
`cst k = 2 - (1/2) ^ k`. `Inv.step` cuts every box of level `K` (wall null for the read side `ρ₂`),
corrects the moving side `χ₁` by the glued approximate cuts, and keeps all cells of level `≤ K`.
The new cuts come from `Valid.exists_succ_null_walls`, which chooses them with
`exists_update_of_length_eq` (redefine a function on the words of one length) and checks validity
with `Valid.succ_of_agree`. The pullback of the children of a box by the glued map,
`glue_preimage_box_cons`, rests on `box_cons_false_set_eq_inter` and `box_cons_true_set_eq_inter`
(the children are the parts of the box below and above the cut) and on `glue_preimage_box_inter`
(inside a box of level `K` the glued map pulls back like the local map of that box).

The proof of `Inv.step` is split as follows. `exists_homeomorph_split_boxes` glues the approximate
cuts of all boxes of level `K` into one homeomorphism that is the identity off the open cube and
keeps the boxes of level at most `K` and their boundaries (`glue_apply_eq_self_of_notMem_cubeIoo`,
`glue_preimage_box_set`, `glue_preimage_box_bdry`); inside a box it pulls the children back as the
local cut does (`measureReal_glue_preimage_box_cons`). `exists_homeomorph_ratio_children` aims
these cuts at the proportional shares and obtains the ratio bound `cst (K + 1)` for the children;
`Inv.step` applies it to the image `ρ₁.map χ₁.symm` of the moving measure
(`nullSingletonClass_map_symm`, `measureReal_map_symm_apply`). `Inv.succ_of_children` reduces the
invariant at level `K + 1` to the children of the boxes of level `K`, using
`List.forall_length_le_add_one` (words of length at most `K + 1`), `le_cst_mul_of_length_le_add_one`
(ratio bounds on those words) and `measure_image_box_cons_bdry_null`,
`measure_image_box_bdry_null_succ` (null boundaries of children). The arithmetic is in
`mul_div_mem_Ioo_of_add_eq` (the proportional share), `cst_add_le_cst_succ` and
`ratio_step_children_cst` (the ratio bound with the constants `cst`), and
`Homeomorph.symm_trans_image` rewrites the images under the corrected chart.
-/

@[expose] public section

open MeasureTheory Measure Set Function

namespace OxtobyUlam

variable {n : ℕ} [NeZero n]

/-- The open unit cube. -/
def cubeIoo : Set (Fin n → ℝ) := Set.pi univ fun _ ↦ Ioo 0 1

theorem box_nil_ioo (cut : List Bool → ℝ) : (box (n := n) cut []).ioo = cubeIoo := by
  simp [box, BoxC.ioo, cubeIoo]

/-- Positivity on nonempty open subsets of the open cube. -/
def PosOnCube (ρ : Measure (Fin n → ℝ)) : Prop :=
  ∀ U : Set (Fin n → ℝ), IsOpen U → U.Nonempty → U ⊆ cubeIoo → 0 < ρ U

/-- The ratio constant at level `k`. -/
noncomputable def cst (k : ℕ) : ℝ := 2 - (1 / 2 : ℝ) ^ k

theorem one_le_cst (k : ℕ) : 1 ≤ cst k := by
  have : (1 / 2 : ℝ) ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  unfold cst; linarith

theorem cst_le_two (k : ℕ) : cst k ≤ 2 := by
  have : 0 ≤ (1 / 2 : ℝ) ^ k := by positivity
  unfold cst; linarith

theorem cst_zero : cst 0 = 1 := by norm_num [cst]

theorem cst_succ_eq (k : ℕ) : cst k + 4 * (1 / 2 : ℝ) ^ (k + 3) = cst (k + 1) := by
  unfold cst; ring

/-- The arithmetic of one step: a mass within `ε` (relative) of the proportional share keeps the
ratio bound with the next constant. -/
theorem ratio_step {A B r a c c' ε : ℝ} (hA : 0 < A) (hB : 0 < B) (hr : 0 < r)
    (h1 : A ≤ c * B) (h2 : B ≤ c * A) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2)
    (hc : c + 2 * ε * c ≤ c') (ha : |a - A * r / B| ≤ ε * (A * r / B)) :
    a ≤ c' * r ∧ r ≤ c' * a := by
  set α := A * r / B with hα
  have hα0 : 0 < α := by positivity
  rw [abs_le] at ha
  have hαc : α ≤ c * r := by
    rw [hα, div_le_iff₀ hB]; nlinarith
  have hrα : r ≤ c * α := by
    rw [hα, mul_div_assoc', le_div_iff₀ hB]; nlinarith
  constructor
  · nlinarith
  · -- a ≥ (1 - ε) α, and (1 - ε)(1 + 2ε) ≥ 1
    have ha' : (1 - ε) * α ≤ a := by linarith
    have ha0 : 0 ≤ a := le_trans (mul_nonneg (by linarith) hα0.le) ha'
    have h3 : (c + 2 * ε * c) * ((1 - ε) * α) ≤ (c + 2 * ε * c) * a :=
      mul_le_mul_of_nonneg_left ha' (by positivity)
    have h4 : c * α ≤ (c + 2 * ε * c) * ((1 - ε) * α) := by
      nlinarith [mul_nonneg (mul_nonneg hc0 hα0.le)
        (mul_nonneg hε0 (by linarith : (0 : ℝ) ≤ 1 - 2 * ε))]
    have h5 : (c + 2 * ε * c) * a ≤ c' * a := mul_le_mul_of_nonneg_right hc ha0
    linarith

/-- The invariant of the construction at level `K`. -/
structure Inv (ρ₁ ρ₂ : Measure (Fin n → ℝ)) (cut : List Bool → ℝ)
    (χ₁ χ₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (K : ℕ) : Prop where
  valid : Valid (n := n) cut K
  fix₁ : ∀ x, x ∉ cubeIoo → χ₁ x = x
  fix₂ : ∀ x, x ∉ cubeIoo → χ₂ x = x
  bd₁ : ∀ s : List Bool, s.length ≤ K → ρ₁ (χ₁ '' (box cut s).bdry) = 0
  bd₂ : ∀ s : List Bool, s.length ≤ K → ρ₂ (χ₂ '' (box cut s).bdry) = 0
  le₁ : ∀ s : List Bool, s.length ≤ K →
    ρ₁.real (χ₁ '' (box cut s).set) ≤ cst s.length * ρ₂.real (χ₂ '' (box cut s).set)
  le₂ : ∀ s : List Bool, s.length ≤ K →
    ρ₂.real (χ₂ '' (box cut s).set) ≤ cst s.length * ρ₁.real (χ₁ '' (box cut s).set)

variable {ρ₁ ρ₂ : Measure (Fin n → ℝ)} {cut : List Bool → ℝ} {χ₁ χ₂ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
  {K : ℕ}

theorem Inv.symm (h : Inv ρ₁ ρ₂ cut χ₁ χ₂ K) : Inv ρ₂ ρ₁ cut χ₂ χ₁ K :=
  ⟨h.valid, h.fix₂, h.fix₁, h.bd₂, h.bd₁, h.le₂, h.le₁⟩

omit [NeZero n] in
/-- A homeomorphism fixing the complement of the open cube maps the open cube into itself. -/
theorem mapsTo_cubeIoo {χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (hfix : ∀ x, x ∉ cubeIoo → χ x = x)
    {x : Fin n → ℝ} (hx : x ∈ cubeIoo) : χ x ∈ cubeIoo := by
  by_contra h
  have := hfix (χ x) h
  exact h (by rw [χ.injective this]; exact hx)

/-- Cells have positive mass. -/
theorem pos_real_image (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ] (hp : PosOnCube ρ)
    {χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} (hfix : ∀ x, x ∉ cubeIoo → χ x = x)
    (hv : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K) :
    0 < ρ.real (χ '' (box cut s).set) := by
  have hlt := box_lt hv s hs
  have hne : (box (n := n) cut s).ioo.Nonempty :=
    ⟨fun j ↦ ((box cut s).1 j + (box cut s).2 j) / 2, fun j _ ↦
      ⟨by linarith [hlt j], by linarith [hlt j]⟩⟩
  have hsub : (box (n := n) cut s).ioo ⊆ cubeIoo := by
    have := box_ioo_subset_of_suffix hv (s := []) s (by simpa using hs)
    simpa [box_nil_ioo] using this
  have hpos := hp (χ '' (box cut s).ioo) (χ.isOpenMap _ (BoxC.isOpen_ioo _)) (hne.image _)
    (image_subset_iff.2 fun x hx ↦ mapsTo_cubeIoo hfix (hsub hx))
  exact ENNReal.toReal_pos (lt_of_lt_of_le hpos (measure_mono (image_mono
    (BoxC.ioo_subset_set _)))).ne' (measure_ne_top _ _)

omit [NeZero n] in
theorem map_symm_apply (ρ : Measure (Fin n → ℝ)) (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) : ρ.map χ.symm S = ρ (χ '' S) := by
  have := MeasurableEquiv.map_apply (μ := ρ) χ.symm.toMeasurableEquiv S
  simpa [Homeomorph.preimage_symm] using this

omit [NeZero n] in
/-- A level avoiding the countably many charged walls, in the middle third. -/
theorem exists_good_cut (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ]
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (B : BoxC n) (i : Fin n) (hB : B.1 i < B.2 i) :
    ∃ c, B.1 i + (B.2 i - B.1 i) / 3 < c ∧ c < B.1 i + 2 * (B.2 i - B.1 i) / 3 ∧
      ρ (χ '' (B.set ∩ {x | x i = c})) = 0 := by
  have hmeas : ∀ c : ℝ, MeasurableSet (χ '' (B.set ∩ {x | x i = c})) := fun c ↦
    (χ.isClosedMap _ (B.isClosed_set.inter (isClosed_eq (continuous_apply i)
      continuous_const))).measurableSet
  have hdisj : Pairwise (Disjoint on fun c : ℝ ↦ χ '' (B.set ∩ {x | x i = c})) := by
    intro c c' hcc'
    refine (Set.disjoint_image_iff χ.injective).2 (Set.disjoint_left.2 fun x hx hx' ↦ hcc' ?_)
    exact hx.2.symm.trans hx'.2
  obtain ⟨c, hcI, hc⟩ := exists_mem_measure_eq_zero_of_pairwise_disjoint ρ hmeas hdisj isOpen_Ioo
    (nonempty_Ioo.2 (by linarith :
      B.1 i + (B.2 i - B.1 i) / 3 < B.1 i + 2 * (B.2 i - B.1 i) / 3))
  exact ⟨c, hcI.1, hcI.2, hc⟩

omit [NeZero n] in
theorem measureReal_image_union_of_inter_null (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ]
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) {P R : Set (Fin n → ℝ)} (hR : IsClosed R)
    (h0 : ρ (χ '' (P ∩ R)) = 0) :
    ρ.real (χ '' (P ∪ R)) = ρ.real (χ '' P) + ρ.real (χ '' R) := by
  have := measureReal_union_add_inter₀ (μ := ρ) (s := χ '' P)
    (χ.isClosedMap _ hR).measurableSet.nullMeasurableSet (measure_ne_top _ _) (measure_ne_top _ _)
  have h0' : ρ.real (χ '' P ∩ χ '' R) = 0 := by
    rw [← image_inter χ.injective, measureReal_def, h0, ENNReal.toReal_zero]
  rw [h0', add_zero, ← image_union] at this
  exact this

omit [NeZero n] in
theorem image_eq_self_of_fix {f : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)} {S : Set (Fin n → ℝ)}
    (h : ∀ x ∈ S, f x = x) : f '' S = S := by
  ext y
  constructor
  · rintro ⟨x, hx, rfl⟩; rw [h x hx]; exact hx
  · intro hy; exact ⟨y, hy, h y hy⟩

theorem children_inter (hv : Valid (n := n) cut (K + 1)) {s : List Bool} (hs : s.length ≤ K) :
    (box (n := n) cut (false :: s)).set ∩ (box cut (true :: s)).set =
      (box cut s).set ∩ {x | x (coordAt s.length) = cut s} := by
  obtain ⟨hc1, hc2⟩ := hv.cut_mem (s := s) (by omega)
  ext x
  change x ∈ (child false _ _ _).set ∩ (child true _ _ _).set ↔ _
  rw [mem_inter_iff, mem_child_set_false _ _ _ hc2.le, mem_child_set_true _ _ _ hc1.le]
  constructor
  · rintro ⟨⟨h, h1⟩, -, h2⟩; exact ⟨h, le_antisymm h1 h2⟩
  · rintro ⟨h, (h1 : x _ = _)⟩; exact ⟨⟨h, h1.le⟩, h, h1.ge⟩

/-- Redefining a function on the words of one length: if every word of length `K` admits a value
with property `P`, some `cut'` agrees with `cut` off length `K` and satisfies `P` on length `K`. -/
theorem exists_update_of_length_eq {α β : Type*} (cut : List α → β) {P : List α → β → Prop}
    (h : ∀ s : List α, s.length = K → ∃ c, P s c) :
    ∃ cut' : List α → β, (∀ s : List α, s.length ≠ K → cut' s = cut s) ∧
      ∀ s : List α, s.length = K → P s (cut' s) := by
  choose c hc using h
  refine ⟨fun s ↦ if hs : s.length = K then c s hs else cut s, fun s hs ↦ dif_neg hs,
    fun s hs ↦ ?_⟩
  simp only [dif_pos hs]
  exact hc s hs

/-- Validity one level up: if `cut'` agrees with the valid `cut` below level `K` and puts every cut
of level `K` in the middle third of its box, then `cut'` is valid up to level `K + 1`. -/
theorem Valid.succ_of_agree {cut' : List Bool → ℝ} (hv : Valid (n := n) cut K)
    (hagree : ∀ s : List Bool, s.length < K → cut' s = cut s)
    (hK : ∀ s : List Bool, s.length = K →
      (box (n := n) cut s).1 (coordAt s.length) +
          ((box (n := n) cut s).2 (coordAt s.length) -
            (box (n := n) cut s).1 (coordAt s.length)) / 3 < cut' s ∧
        cut' s < (box (n := n) cut s).1 (coordAt s.length) +
          2 * ((box (n := n) cut s).2 (coordAt s.length) -
            (box (n := n) cut s).1 (coordAt s.length)) / 3) :
    Valid (n := n) cut' (K + 1) := by
  intro s hs
  rw [box_congr hagree s (by omega)]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | hs
  · rw [hagree s hs]; exact hv s hs
  · exact hK s hs

/-- **Choice of the cuts of level `K`.** Every box of level `K` gets a cut in the middle third whose
wall is null for `ρ` seen through `χ`; the cuts below level `K` do not change. -/
theorem Valid.exists_succ_null_walls (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ]
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hv : Valid (n := n) cut K) :
    ∃ cut' : List Bool → ℝ, (∀ s : List Bool, s.length < K → cut' s = cut s) ∧
      Valid (n := n) cut' (K + 1) ∧ ∀ t : List Bool, t.length = K →
        ρ (χ '' ((box (n := n) cut' t).set ∩ {x | x (coordAt t.length) = cut' t})) = 0 := by
  obtain ⟨cut', hoff, hK⟩ := exists_update_of_length_eq cut fun s (hs : s.length = K) ↦
    exists_good_cut ρ χ (box (n := n) cut s) (coordAt s.length) (box_lt hv s hs.le _)
  have hagree : ∀ s : List Bool, s.length < K → cut' s = cut s := fun s hs ↦ hoff s hs.ne
  refine ⟨cut', hagree, hv.succ_of_agree hagree fun s hs ↦ ⟨(hK s hs).1, (hK s hs).2.1⟩,
    fun t ht ↦ ?_⟩
  rw [box_congr hagree t ht.le]
  exact (hK t ht).2.2

/-- The two children of a box whose wall is null share its mass. -/
theorem measureReal_image_box_cons_add (ρ : Measure (Fin n → ℝ)) [IsFiniteMeasure ρ]
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hv : Valid (n := n) cut (K + 1)) {t : List Bool}
    (ht : t.length ≤ K)
    (h0 : ρ (χ '' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t})) = 0) :
    ρ.real (χ '' (box (n := n) cut (false :: t)).set) +
      ρ.real (χ '' (box (n := n) cut (true :: t)).set) =
        ρ.real (χ '' (box (n := n) cut t).set) := by
  have := measureReal_image_union_of_inter_null ρ χ (P := (box (n := n) cut (false :: t)).set)
    (box (n := n) cut (true :: t)).isClosed_set (by rw [children_inter hv ht]; exact h0)
  rw [box_cons_union hv (s := t) (by omega)] at this
  exact this.symm

/-- The graph of `g` over a closed set `B` splits it into the closed parts `f ≤ g` and `g ≤ f`;
if the graph `f = g` is null, the two parts share the mass of `B`. -/
theorem measureReal_inter_le_add_inter_ge {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    [OpensMeasurableSpace X] (μ : Measure X) [IsFiniteMeasure μ] {B : Set X} (hB : IsClosed B)
    {f g : X → ℝ} (hf : Continuous f) (hg : Continuous g) (h0 : μ (B ∩ {x | f x = g x}) = 0) :
    μ.real (B ∩ {x | f x ≤ g x}) + μ.real (B ∩ {x | g x ≤ f x}) = μ.real B := by
  have hcl : IsClosed (B ∩ {x | g x ≤ f x}) := hB.inter (isClosed_le hg hf)
  have := measureReal_union_add_inter₀ (μ := μ) (s := B ∩ {x | f x ≤ g x})
    hcl.measurableSet.nullMeasurableSet (measure_ne_top _ _) (measure_ne_top _ _)
  have hu : B ∩ {x | f x ≤ g x} ∪ B ∩ {x | g x ≤ f x} = B := by
    rw [← inter_union_distrib_left]
    exact inter_eq_left.2 fun x _ ↦ le_total (f x) (g x)
  have hi : B ∩ {x | f x ≤ g x} ∩ (B ∩ {x | g x ≤ f x}) = B ∩ {x | f x = g x} := by
    ext x
    simp only [mem_inter_iff, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨h, h1⟩, -, h2⟩; exact ⟨h, le_antisymm h1 h2⟩
    · rintro ⟨h, h1⟩; exact ⟨⟨h, h1.le⟩, h, h1.ge⟩
  have hi0 : μ.real (B ∩ {x | f x = g x}) = 0 := by
    rw [measureReal_def, h0, ENNReal.toReal_zero]
  rw [hu, hi, hi0, add_zero] at this
  exact this.symm

/-- **A local approximate cut** of the box of `s`: a homeomorphism fixing the complement of the
open box sends the graph of a continuous function to the cut hyperplane; the graph is null for `m`
and the part below it has mass within `ζ` of `α`. -/
theorem exists_splitData_box (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m] [NullSingletonClass m]
    (hv : Valid (n := n) cut (K + 1)) {s : List Bool} (hs : s.length ≤ K)
    (hbd : m (box (n := n) cut s).bdry = 0) {α ζ : ℝ} (hα0 : 0 < α)
    (hα1 : α < m.real (box (n := n) cut s).set) (hζ : 0 < ζ) :
    ∃ d : SplitData n, d.i = coordAt s.length ∧ d.c = cut s ∧
      (∀ x, x ∉ (box (n := n) cut s).ioo → d.homeo x = x) ∧
      |m.real ((box (n := n) cut s).set ∩ {x | x (coordAt s.length) ≤ d.φ x}) - α| ≤ ζ ∧
      m ((box (n := n) cut s).set ∩ {x | x (coordAt s.length) = d.φ x}) = 0 := by
  obtain ⟨hc1, hc2⟩ := hv.cut_mem (s := s) (by omega)
  obtain ⟨d, hdi, -, -, hdc, hfix, hmass, hgraph⟩ :=
    exists_cut m (box_lt hv s (by omega)) hbd (coordAt s.length) hc1 hc2 hα0 hα1 hζ
  exact ⟨d, hdi, hdc, hfix, hmass, hgraph⟩

/-- The first child of a box of a valid tree is the part of the box below the cut. -/
theorem box_cons_false_set_eq_inter (h : Valid (n := n) cut K) {s : List Bool}
    (hs : s.length < K) :
    (box (n := n) cut (false :: s)).set =
      (box (n := n) cut s).set ∩ {y | y (coordAt s.length) ≤ cut s} := by
  ext y; exact mem_child_set_false _ _ _ (h.cut_mem hs).2.le

/-- The second child of a box of a valid tree is the part of the box above the cut. -/
theorem box_cons_true_set_eq_inter (h : Valid (n := n) cut K) {s : List Bool}
    (hs : s.length < K) :
    (box (n := n) cut (true :: s)).set =
      (box (n := n) cut s).set ∩ {y | cut s ≤ y (coordAt s.length)} := by
  ext y; exact mem_child_set_true _ _ _ (h.cut_mem hs).1.le

/-- Inside a box of level `K`, the glued map pulls back the trace of any set on the box as the
local map of that box does. -/
theorem glue_preimage_box_inter (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)
    (hv : Valid (n := n) cut K) {t : List Bool} (ht : t.length = K) (S : Set (Fin n → ℝ)) :
    glue g K ⁻¹' ((box (n := n) cut t).set ∩ S) = (box (n := n) cut t).set ∩ g t ⁻¹' S := by
  rw [glue_preimage_eq g hfix hv ht inter_subset_left, preimage_inter, preimage_set_eq g hfix ht]

/-- Inside a box of level `K`, the glued map pulls the two children and the wall back to the two
sides of the graph of the local cut and to the graph itself. -/
theorem glue_preimage_box_cons (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)
    (hv : Valid (n := n) cut (K + 1)) {t : List Bool} (ht : t.length = K) {d : SplitData n}
    (hg : g t = d.homeo) (hdi : d.i = coordAt t.length) (hdc : d.c = cut t) :
    glue g K ⁻¹' (box (n := n) cut (false :: t)).set =
        (box (n := n) cut t).set ∩ {x | x (coordAt t.length) ≤ d.φ x} ∧
      glue g K ⁻¹' (box (n := n) cut (true :: t)).set =
        (box (n := n) cut t).set ∩ {x | d.φ x ≤ x (coordAt t.length)} ∧
      glue g K ⁻¹' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t}) =
        (box (n := n) cut t).set ∩ {x | x (coordAt t.length) = d.φ x} := by
  have hloc := glue_preimage_box_inter g hfix (hv.mono K.le_succ) ht
  rw [box_cons_false_set_eq_inter hv (by omega), box_cons_true_set_eq_inter hv (by omega), hloc,
    hloc, hloc, hg, ← hdi, ← hdc, d.preimage_le, d.preimage_ge, d.preimage_eq]
  exact ⟨rfl, rfl, rfl⟩

/-- The arithmetic of one step for both children: if the moving side cuts off the proportional
share `α = A r₁ / B` within `ε · min α (A - α)`, both children keep the ratio bound. -/
theorem ratio_step_children {A B r₁ r₂ a₁ a₂ c c' ε : ℝ} (hA : 0 < A) (hB : 0 < B)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ + r₂ = B) (ha : a₁ + a₂ = A) (h1 : A ≤ c * B)
    (h2 : B ≤ c * A) (hc0 : 0 ≤ c) (hε0 : 0 ≤ ε) (hε : ε ≤ 1 / 2) (hc : c + 2 * ε * c ≤ c')
    (hd : |a₁ - A * r₁ / B| ≤ ε * min (A * r₁ / B) (A - A * r₁ / B)) :
    (a₁ ≤ c' * r₁ ∧ r₁ ≤ c' * a₁) ∧ (a₂ ≤ c' * r₂ ∧ r₂ ≤ c' * a₂) := by
  have hα' : A * r₂ / B = A - A * r₁ / B := by
    rw [eq_sub_iff_add_eq, ← add_div, ← mul_add, add_comm r₂ r₁, hr, mul_div_assoc,
      div_self hB.ne', mul_one]
  rw [abs_le] at hd
  refine ⟨ratio_step hA hB hr₁ h1 h2 hc0 hε0 hε hc ?_, ratio_step hA hB hr₂ h1 h2 hc0 hε0 hε hc ?_⟩
  · have : ε * min (A * r₁ / B) (A - A * r₁ / B) ≤ ε * (A * r₁ / B) :=
      mul_le_mul_of_nonneg_left (min_le_left _ _) hε0
    rw [abs_le]; constructor <;> linarith [hd.1, hd.2]
  · have : ε * min (A * r₁ / B) (A - A * r₁ / B) ≤ ε * (A - A * r₁ / B) :=
      mul_le_mul_of_nonneg_left (min_le_right _ _) hε0
    rw [hα', abs_le]; constructor <;> linarith [hd.1, hd.2]

/- ### Auxiliary facts for one step -/

/-- A property of all words of length at most `K + 1` follows from the property on the words of
length at most `K` and on the words `b :: t` with `t` of length `K`. -/
theorem _root_.List.forall_length_le_add_one {α : Type*} {P : List α → Prop} {K : ℕ}
    (h₀ : ∀ s : List α, s.length ≤ K → P s)
    (h₁ : ∀ (b : α) (t : List α), t.length = K → P (b :: t)) (s : List α)
    (hs : s.length ≤ K + 1) : P s := by
  rcases Nat.lt_succ_iff_lt_or_eq.1 (Nat.lt_succ_of_le hs) with hs | hs
  · exact h₀ s (Nat.lt_succ_iff.1 hs)
  · obtain ⟨b, t, rfl⟩ := List.exists_cons_of_length_eq_add_one hs
    exact h₁ b t (by simpa using hs)

omit [NeZero n] in
/-- The image of a set under `G.symm` followed by `χ` is the image under `χ` of its preimage
under `G`. -/
theorem _root_.Homeomorph.symm_trans_image (G χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) : (G.symm.trans χ) '' S = χ '' (G ⁻¹' S) := by
  rw [show ⇑(G.symm.trans χ) = χ ∘ G.symm from rfl, image_comp, Homeomorph.image_symm]

/-- The proportional share `A r₁ / B` of a positive `A`, where `B = r₁ + r₂` with `r₁, r₂`
positive, lies strictly between `0` and `A`. -/
theorem mul_div_mem_Ioo_of_add_eq {A r₁ r₂ B : ℝ} (hA : 0 < A) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂)
    (hr : r₁ + r₂ = B) : A * r₁ / B ∈ Ioo 0 A := by
  have hB : 0 < B := hr ▸ add_pos hr₁ hr₂
  refine ⟨by positivity, ?_⟩
  rw [div_lt_iff₀ hB]
  nlinarith

/-- The step of the constants: `cst K` enlarged by the relative error `2 (1/2) ^ (K + 3)` stays
below `cst (K + 1)`. -/
theorem cst_add_le_cst_succ (K : ℕ) :
    cst K + 2 * (1 / 2 : ℝ) ^ (K + 3) * cst K ≤ cst (K + 1) := by
  have h := cst_succ_eq K
  have h0 : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ (K + 3) := by positivity
  nlinarith [cst_le_two K]

/-- `ratio_step_children` with the constants of the construction: relative error
`(1/2) ^ (K + 3)`, ratio bound `cst K` for the parent and `cst (K + 1)` for the children. -/
theorem ratio_step_children_cst {A B r₁ r₂ a₁ a₂ : ℝ} (K : ℕ) (hA : 0 < A) (hB : 0 < B)
    (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) (hr : r₁ + r₂ = B) (ha : a₁ + a₂ = A) (h1 : A ≤ cst K * B)
    (h2 : B ≤ cst K * A)
    (hd : |a₁ - A * r₁ / B| ≤ (1 / 2 : ℝ) ^ (K + 3) * min (A * r₁ / B) (A - A * r₁ / B)) :
    (a₁ ≤ cst (K + 1) * r₁ ∧ r₁ ≤ cst (K + 1) * a₁) ∧
      (a₂ ≤ cst (K + 1) * r₂ ∧ r₂ ≤ cst (K + 1) * a₂) := by
  have hε : (1 / 2 : ℝ) ^ (K + 3) ≤ 1 / 2 :=
    (pow_le_pow_of_le_one (by norm_num) (by norm_num) (by omega : 1 ≤ K + 3)).trans_eq
      (pow_one _)
  exact ratio_step_children hA hB hr₁ hr₂ hr ha h1 h2 (zero_le_one.trans (one_le_cst K))
    (by positivity) hε (cst_add_le_cst_succ K) hd

/-- The boundary of a child is null (seen through `χ`) when the boundary of its parent and the
wall between the two children are. -/
theorem measure_image_box_cons_bdry_null (ρ : Measure (Fin n → ℝ))
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hv : Valid (n := n) cut (K + 1)) {t : List Bool}
    (ht : t.length ≤ K) (b : Bool) (h₁ : ρ (χ '' (box (n := n) cut t).bdry) = 0)
    (h₂ : ρ (χ '' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t})) = 0) :
    ρ (χ '' (box (n := n) cut (b :: t)).bdry) = 0 := by
  refine measure_mono_null (image_mono (box_cons_bdry hv (by omega) b)) ?_
  rw [image_union]
  exact measure_union_null h₁ h₂

/-- A ratio bound `f s ≤ cst s.length * g s` holds on the words of length at most `K + 1` if it
holds on the words of length at most `K` and, with the constant `cst (K + 1)`, on the words `b :: t`
with `t` of length `K`. -/
theorem le_cst_mul_of_length_le_add_one {α : Type*} {f g : List α → ℝ}
    (h₀ : ∀ s : List α, s.length ≤ K → f s ≤ cst s.length * g s)
    (h₁ : ∀ (b : α) (t : List α), t.length = K → f (b :: t) ≤ cst (K + 1) * g (b :: t))
    (s : List α) (hs : s.length ≤ K + 1) : f s ≤ cst s.length * g s :=
  List.forall_length_le_add_one h₀ (fun b t ht ↦ by
    simpa only [List.length_cons, ht] using h₁ b t ht) s hs

/-- The boundaries of the boxes of level at most `K + 1` are null (seen through `χ`) if those of
level at most `K` and the walls of level `K` are. -/
theorem measure_image_box_bdry_null_succ (ρ : Measure (Fin n → ℝ))
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) (hv : Valid (n := n) cut (K + 1))
    (hbd : ∀ s : List Bool, s.length ≤ K → ρ (χ '' (box (n := n) cut s).bdry) = 0)
    (hwall : ∀ t : List Bool, t.length = K →
      ρ (χ '' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t})) = 0)
    (s : List Bool) (hs : s.length ≤ K + 1) : ρ (χ '' (box (n := n) cut s).bdry) = 0 :=
  List.forall_length_le_add_one hbd (fun b t ht ↦
    measure_image_box_cons_bdry_null ρ χ hv ht.le b (hbd t ht.le) (hwall t ht)) s hs

omit [NeZero n] in
/-- The image of a measure without atoms under a homeomorphism has no atoms. -/
theorem nullSingletonClass_map_symm (ρ : Measure (Fin n → ℝ)) [NullSingletonClass ρ]
    (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)) : NullSingletonClass (ρ.map χ.symm) :=
  ⟨fun x ↦ by rw [map_symm_apply, image_singleton, measure_singleton]⟩

omit [NeZero n] in
/-- `map_symm_apply` for the real-valued measure. -/
theorem measureReal_map_symm_apply (ρ : Measure (Fin n → ℝ)) (χ : (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (S : Set (Fin n → ℝ)) : (ρ.map χ.symm).real S = ρ.real (χ '' S) := by
  simp only [measureReal_def, map_symm_apply]

/-- The glued map is the identity off the open cube. -/
theorem glue_apply_eq_self_of_notMem_cubeIoo (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)
    (hv : Valid (n := n) cut K) {x : Fin n → ℝ} (hx : x ∉ cubeIoo) : glue g K x = x :=
  glue_apply_eq_self_of_not_mem_cube g hfix hv (by rwa [box_nil_ioo])

/-- The glued map pulls every box of level at most `K` back to itself. -/
theorem glue_preimage_box_set (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)
    (hv : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K) :
    glue g K ⁻¹' (box (n := n) cut s).set = (box cut s).set := by
  rw [← Homeomorph.image_symm]
  exact glue_symm_image g hfix hv hs

/-- The glued map pulls the boundary of every box of level at most `K` back to itself. -/
theorem glue_preimage_box_bdry (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)
    (hv : Valid (n := n) cut K) {s : List Bool} (hs : s.length ≤ K) :
    glue g K ⁻¹' (box (n := n) cut s).bdry = (box cut s).bdry := by
  rw [← Homeomorph.image_symm]
  exact image_eq_self_of_fix fun x hx ↦ glue_symm_apply_of_mem_bdry g hfix hv hs hx

/-- Let the local map of the box of `t` (of length `K`) be the map of an approximate cut `d` of
that box whose graph is null. The glued map pulls the first child of the box back to a set of the
mass of the part of the box below the graph, the two children back to sets sharing the mass of the
box, and the wall back to a null set. -/
theorem measureReal_glue_preimage_box_cons (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    (g : List Bool → (Fin n → ℝ) ≃ₜ (Fin n → ℝ))
    (hfix : ∀ s : List Bool, s.length = K → ∀ x, x ∉ (box (n := n) cut s).ioo → g s x = x)
    (hv : Valid (n := n) cut (K + 1)) {t : List Bool} (ht : t.length = K) {d : SplitData n}
    (hg : g t = d.homeo) (hdi : d.i = coordAt t.length) (hdc : d.c = cut t)
    (h0 : m ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = d.φ x}) = 0) :
    m.real (glue g K ⁻¹' (box (n := n) cut (false :: t)).set) =
        m.real ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) ≤ d.φ x}) ∧
      m.real (glue g K ⁻¹' (box (n := n) cut (false :: t)).set) +
        m.real (glue g K ⁻¹' (box (n := n) cut (true :: t)).set) = m.real (box cut t).set ∧
      m (glue g K ⁻¹' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t})) = 0 := by
  obtain ⟨h₀, h₁, h₂⟩ := glue_preimage_box_cons g hfix hv ht hg hdi hdc
  rw [h₀, h₁, h₂]
  exact ⟨rfl, measureReal_inter_le_add_inter_ge m (box (n := n) cut t).isClosed_set
    (continuous_apply _) d.continuous_φ h0, h0⟩

/-- **Approximate splitting of all boxes of level `K`.** Let `m` be a finite measure without atoms
for which the boxes of level at most `K` have null boundaries, and let `0 < α t < m (box t)` and
`0 < ζ t` for the words `t` of length `K`. Some homeomorphism `G`, the identity off the open cube,
keeps every box of level at most `K` and its boundary, and pulls the children of the box of each
`t` of length `K` back to two sets sharing the mass of the box with a null pulled back wall, the
first one of mass within `ζ t` of `α t`. -/
theorem exists_homeomorph_split_boxes (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    [NullSingletonClass m] (hv : Valid (n := n) cut (K + 1))
    (hbd : ∀ s : List Bool, s.length ≤ K → m (box (n := n) cut s).bdry = 0)
    {α ζ : List Bool → ℝ} (hα0 : ∀ t : List Bool, t.length = K → 0 < α t)
    (hα1 : ∀ t : List Bool, t.length = K → α t < m.real (box (n := n) cut t).set)
    (hζ : ∀ t : List Bool, t.length = K → 0 < ζ t) :
    ∃ G : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∀ x, x ∉ cubeIoo → G x = x) ∧
      (∀ s : List Bool, s.length ≤ K → G ⁻¹' (box (n := n) cut s).set = (box cut s).set) ∧
      (∀ s : List Bool, s.length ≤ K → G ⁻¹' (box (n := n) cut s).bdry = (box cut s).bdry) ∧
      ∀ t : List Bool, t.length = K →
        |m.real (G ⁻¹' (box (n := n) cut (false :: t)).set) - α t| ≤ ζ t ∧
        m.real (G ⁻¹' (box (n := n) cut (false :: t)).set) +
          m.real (G ⁻¹' (box (n := n) cut (true :: t)).set) = m.real (box (n := n) cut t).set ∧
        m (G ⁻¹' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t})) = 0 := by
  obtain ⟨d, -, hd⟩ := exists_update_of_length_eq (fun _ ↦ SplitData.trivial)
    fun s (hs : s.length = K) ↦ exists_splitData_box m hv hs.le (hbd s hs.le) (hα0 s hs)
      (hα1 s hs) (hζ s hs)
  have hfix := fun s (hs : s.length = K) ↦ (hd s hs).2.2.1
  have hvK := hv.mono K.le_succ
  refine ⟨glue (fun s ↦ (d s).homeo) K, fun x ↦ glue_apply_eq_self_of_notMem_cubeIoo _ hfix hvK,
    fun s ↦ glue_preimage_box_set _ hfix hvK, fun s ↦ glue_preimage_box_bdry _ hfix hvK,
    fun t ht ↦ ?_⟩
  obtain ⟨hdi, hdc, -, hmass, hnull⟩ := hd t ht
  obtain ⟨h₀, h⟩ := measureReal_glue_preimage_box_cons m _ hfix hv ht rfl hdi hdc hnull
  exact ⟨h₀ ▸ hmass, h⟩

/-- **Correction of the moving side.** Let `m` be a finite measure without atoms for which the
boxes of level at most `K` have null boundaries, and let `r` be positive masses on the words of
length at most `K + 1`, additive over the two children of each word `t` of length `K`, such that
the box of `t` has positive mass within the factor `cst K` of `r t`. Some homeomorphism `G`, the
identity off the open cube, keeps the boxes of level at most `K` and their boundaries, pulls the
walls of level `K` back to null sets, and pulls each child `b :: t` back to a set of mass within
the factor `cst (K + 1)` of `r (b :: t)`. -/
theorem exists_homeomorph_ratio_children (m : Measure (Fin n → ℝ)) [IsFiniteMeasure m]
    [NullSingletonClass m] (hv : Valid (n := n) cut (K + 1))
    (hbd : ∀ s : List Bool, s.length ≤ K → m (box (n := n) cut s).bdry = 0) {r : List Bool → ℝ}
    (hr0 : ∀ s : List Bool, s.length ≤ K + 1 → 0 < r s)
    (hr : ∀ t : List Bool, t.length = K → r (false :: t) + r (true :: t) = r t)
    (hm0 : ∀ t : List Bool, t.length = K → 0 < m.real (box (n := n) cut t).set)
    (hle : ∀ t : List Bool, t.length = K → m.real (box (n := n) cut t).set ≤ cst K * r t ∧
      r t ≤ cst K * m.real (box (n := n) cut t).set) :
    ∃ G : (Fin n → ℝ) ≃ₜ (Fin n → ℝ), (∀ x, x ∉ cubeIoo → G x = x) ∧
      (∀ s : List Bool, s.length ≤ K → G ⁻¹' (box (n := n) cut s).set = (box cut s).set) ∧
      (∀ s : List Bool, s.length ≤ K → G ⁻¹' (box (n := n) cut s).bdry = (box cut s).bdry) ∧
      ∀ t : List Bool, t.length = K →
        m (G ⁻¹' ((box (n := n) cut t).set ∩ {x | x (coordAt t.length) = cut t})) = 0 ∧
        ∀ b : Bool, m.real (G ⁻¹' (box (n := n) cut (b :: t)).set) ≤ cst (K + 1) * r (b :: t) ∧
          r (b :: t) ≤ cst (K + 1) * m.real (G ⁻¹' (box (n := n) cut (b :: t)).set) := by
  have hα := fun t (ht : t.length = K) ↦ mul_div_mem_Ioo_of_add_eq (hm0 t ht)
    (hr0 _ (by simp [ht])) (hr0 _ (by simp [ht])) (hr t ht)
  have hζ := fun t (ht : t.length = K) ↦ mul_pos (pow_pos (one_half_pos (α := ℝ)) (K + 3))
    (lt_min (hα t ht).1 (sub_pos.2 (hα t ht).2))
  obtain ⟨G, hGfix, hGset, hGbdry, hG⟩ := exists_homeomorph_split_boxes m hv hbd
    (fun t ht ↦ (hα t ht).1) (fun t ht ↦ (hα t ht).2) fun t ht ↦ hζ t ht
  exact ⟨G, hGfix, hGset, hGbdry, fun t ht ↦ ⟨(hG t ht).2.2, Bool.forall_bool.2 <|
    ratio_step_children_cst K (hm0 t ht) (hr0 t (by omega)) (hr0 _ (by simp [ht]))
      (hr0 _ (by simp [ht])) (hr t ht) (hG t ht).2.1 (hle t ht).1 (hle t ht).2 (hG t ht).1⟩⟩

/-- **The invariant one level up.** Let `cut'` agree with `cut` below level `K` and be valid up to
level `K + 1`. If the new moving chart `χ₁'` is the identity off the open cube and has the images
of `χ₁` on the cells of level at most `K` and on their boundaries, both charts see the walls of
level `K` as null, and the children of the boxes of level `K` keep the ratio bound `cst (K + 1)`,
then the invariant holds at level `K + 1`. -/
theorem Inv.succ_of_children {cut' : List Bool → ℝ} {χ₁' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ)}
    (hI : Inv ρ₁ ρ₂ cut χ₁ χ₂ K) (hagree : ∀ s : List Bool, s.length < K → cut' s = cut s)
    (hv : Valid (n := n) cut' (K + 1)) (hfix : ∀ x, x ∉ cubeIoo → χ₁' x = x)
    (hset : ∀ s : List Bool, s.length ≤ K →
      χ₁' '' (box (n := n) cut' s).set = χ₁ '' (box cut' s).set)
    (hbdry : ∀ s : List Bool, s.length ≤ K →
      χ₁' '' (box (n := n) cut' s).bdry = χ₁ '' (box cut' s).bdry)
    (hwall₁ : ∀ t : List Bool, t.length = K →
      ρ₁ (χ₁' '' ((box (n := n) cut' t).set ∩ {x | x (coordAt t.length) = cut' t})) = 0)
    (hwall₂ : ∀ t : List Bool, t.length = K →
      ρ₂ (χ₂ '' ((box (n := n) cut' t).set ∩ {x | x (coordAt t.length) = cut' t})) = 0)
    (hle : ∀ (b : Bool) (t : List Bool), t.length = K →
      ρ₁.real (χ₁' '' (box cut' (b :: t)).set) ≤
          cst (K + 1) * ρ₂.real (χ₂ '' (box cut' (b :: t)).set) ∧
        ρ₂.real (χ₂ '' (box cut' (b :: t)).set) ≤
          cst (K + 1) * ρ₁.real (χ₁' '' (box cut' (b :: t)).set)) :
    Inv ρ₁ ρ₂ cut' χ₁' χ₂ (K + 1) := by
  have hbox := box_congr (n := n) hagree
  refine ⟨hv, hfix, hI.fix₂, measure_image_box_bdry_null_succ ρ₁ χ₁' hv (fun s hs ↦ by
      rw [hbdry s hs, hbox s hs]; exact hI.bd₁ s hs) hwall₁,
    measure_image_box_bdry_null_succ ρ₂ χ₂ hv (fun s hs ↦ hbox s hs ▸ hI.bd₂ s hs) hwall₂,
    le_cst_mul_of_length_le_add_one (fun s hs ↦ by rw [hset s hs, hbox s hs]; exact hI.le₁ s hs)
      fun b t ht ↦ (hle b t ht).1,
    le_cst_mul_of_length_le_add_one (fun s hs ↦ by rw [hset s hs, hbox s hs]; exact hI.le₂ s hs)
      fun b t ht ↦ (hle b t ht).2⟩

/- ### One step -/

/-- **One step.** Cut every box of level `K` (walls null for the read side) and correct the moving
side by glued approximate cuts; the cells of level at most `K` do not change. -/
theorem Inv.step [IsFiniteMeasure ρ₁] [IsFiniteMeasure ρ₂] [NullSingletonClass ρ₁]
    (hp₁ : PosOnCube ρ₁) (hp₂ : PosOnCube ρ₂) (hI : Inv ρ₁ ρ₂ cut χ₁ χ₂ K) :
    ∃ cut' : List Bool → ℝ, ∃ χ₁' : (Fin n → ℝ) ≃ₜ (Fin n → ℝ),
      (∀ s : List Bool, s.length < K → cut' s = cut s) ∧ Inv ρ₁ ρ₂ cut' χ₁' χ₂ (K + 1) ∧
      ∀ s : List Bool, s.length ≤ K → χ₁' '' (box cut' s).set = χ₁ '' (box cut s).set := by
  obtain ⟨cut', hagree, hv', hwall₂⟩ := hI.valid.exists_succ_null_walls ρ₂ χ₂
  have hbox : ∀ s : List Bool, s.length ≤ K → box (n := n) cut' s = box cut s := box_congr hagree
  have := nullSingletonClass_map_symm ρ₁ χ₁
  have hm := measureReal_map_symm_apply ρ₁ χ₁
  obtain ⟨G, hGfix, hGset, hGbdry, hG⟩ := exists_homeomorph_ratio_children (ρ₁.map χ₁.symm) hv'
    (fun s hs ↦ by rw [map_symm_apply, hbox s hs]; exact hI.bd₁ s hs)
    (fun s hs ↦ pos_real_image ρ₂ hp₂ hI.fix₂ hv' hs)
    (fun t ht ↦ measureReal_image_box_cons_add ρ₂ χ₂ hv' ht.le (hwall₂ t ht))
    (fun t ht ↦ by rw [hm]; exact pos_real_image ρ₁ hp₁ hI.fix₁ hv' (by omega)) fun t ht ↦ by
      simpa only [hm, ht, hbox t ht.le] using And.intro (hI.le₁ t ht.le) (hI.le₂ t ht.le)
  have himg := Homeomorph.symm_trans_image G χ₁
  refine ⟨cut', G.symm.trans χ₁, hagree, hI.succ_of_children hagree hv' (fun x hx ↦ ?_)
    (fun s hs ↦ by rw [himg, hGset s hs]) (fun s hs ↦ by rw [himg, hGbdry s hs])
    (fun t ht ↦ by rw [himg, ← map_symm_apply]; exact (hG t ht).1) hwall₂ fun b t ht ↦ ?_,
    fun s hs ↦ by rw [himg, hGset s hs, hbox s hs]⟩
  · rw [Homeomorph.trans_apply, (Homeomorph.symm_apply_eq G).2 (hGfix x hx).symm, hI.fix₁ x hx]
  · simpa only [himg, ← hm] using (hG t ht).2 b

end OxtobyUlam
