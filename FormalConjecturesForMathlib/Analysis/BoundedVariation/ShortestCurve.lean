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

public import FormalConjecturesForMathlib.Topology.MetricSpace.LipschitzCurveLimit
public import Mathlib.Analysis.ConstantSpeed
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Topology.EMetricSpace.BoundedVariation
public import Mathlib.Topology.MetricSpace.Lipschitz
public import Mathlib.Topology.MetricSpace.UniformConvergence
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.UnitInterval

/-!
# Curves of least length through a given set

Let `R` be a subset of a metric space `E` which is the image of `[0, 1]` under a map continuous and
of bounded variation on `[0, 1]`. Among all such descriptions of `R` there is one of least length
(variation on `[0, 1]`). This answers the second question of Problem 93 of the Scottish Book
(Mazur) affirmatively.

## Main results

* `BoundedVariationOn.continuousOn_variationOnFromTo`: the variation function of a map continuous
  and of bounded variation on `s` is continuous on `s`.
* `HasConstantSpeedOnWith.lipschitzOnWith`: a map of constant speed `l` on `s` is `l`-Lipschitz
  on `s`.
* `BoundedVariationOn.image_variationOnFromTo_Icc`: the variation function maps `[a, b]` onto
  `[0, V]`.
* `BoundedVariationOn.exists_lipschitzWith_image_Icc_eq_of_continuousOn`: a map continuous and of
  bounded variation `V` on `[0, 1]` has a `V`-Lipschitz reparametrization with the same image
  (constant speed, through `naturalParameterization`).
* `LipschitzWith.eVariationOn_Icc_le`: a `K`-Lipschitz map has variation at most `K (b - a)` on
  `[a, b]`.
* `eVariationOn_le_of_tendsto`: lower semicontinuity of the variation under pointwise convergence,
  in the form `≤ L` for minimizing sequences.
* `ContinuousOn.exists_lipschitzWith_image_Icc_eq_of_eVariationOn_le`: a Lipschitz
  reparametrization with a uniform constant and no larger variation.
* `exists_subseq_tendsto_lipschitzWith_of_image_Icc_eq`: uniformly Lipschitz maps onto the same
  compact set have a subsequence converging pointwise to a Lipschitz map onto that set.
* `ENNReal.exists_seq_eventually_lt_of_iInf_eq`: minimizing sequences for a finite infimum.
* `exists_continuousOn_image_Icc_eq_eVariationOn_le`: a description of least length exists.

## Proof

Take descriptions whose lengths tend to the infimum `L`, reparametrize them with constant speed (so
they are uniformly Lipschitz), extract a uniformly convergent subsequence by Arzelà–Ascoli; the
image of the limit is still `R`, and its length is at most `L` by lower semicontinuity of the
variation under pointwise convergence (`eVariationOn.lowerSemicontinuous_aux`).

## References

* S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 93.
* R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 93.
-/

@[expose] public section

open Set Filter Topology
open scoped ENNReal NNReal BoundedContinuousFunction

variable {E : Type*} [MetricSpace E]



/-- The variation function of a map continuous and of bounded variation on `[a, b]` is continuous
on `[a, b]`. -/
theorem BoundedVariationOn.continuousOn_variationOnFromTo {γ : ℝ → E} {s : Set ℝ}
    (hb : BoundedVariationOn γ s) (hc : ContinuousOn γ s) {a : ℝ} (ha : a ∈ s) :
    ContinuousOn (variationOnFromTo γ s a) s := by
  intro x hx
  have hl := hb.locallyBoundedVariationOn
  have hL := hb.tendsto_eVariationOn_Icc_zero_left ((hc x hx).mono inter_subset_left)
  have hR := hb.tendsto_eVariationOn_Icc_zero_right x ((hc x hx).mono inter_subset_left)
  have hsum : Tendsto (fun y ↦ (eVariationOn γ (s ∩ Icc y x)).toReal +
      (eVariationOn γ (s ∩ Icc x y)).toReal) (𝓝[s] x) (𝓝 0) := by
    have h1 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hL
    have h2 := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hR
    simpa using h1.add h2
  rw [ContinuousWithinAt, tendsto_iff_dist_tendsto_zero]
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ dist_nonneg) ?_ hsum
  filter_upwards [self_mem_nhdsWithin] with y hy
  rw [Real.dist_eq, ← variationOnFromTo.add hl ha hx hy, add_sub_cancel_left]
  rcases le_total x y with hxy | hxy
  · rw [variationOnFromTo.eq_of_le γ s hxy, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_add_of_nonneg_left ENNReal.toReal_nonneg
  · rw [variationOnFromTo.eq_of_ge γ s hxy, abs_neg, abs_of_nonneg ENNReal.toReal_nonneg]
    exact le_add_of_nonneg_right ENNReal.toReal_nonneg

/-- A map of constant speed `l` on a set `s` is `l`-Lipschitz on `s`. -/
theorem HasConstantSpeedOnWith.lipschitzOnWith {f : ℝ → E} {s : Set ℝ} {l : ℝ≥0}
    (h : HasConstantSpeedOnWith f s l) : LipschitzOnWith l f s := by
  intro x hx y hy
  wlog hxy : x ≤ y generalizing x y
  · rw [edist_comm, edist_comm x]; exact this hy hx (le_of_not_ge hxy)
  calc edist (f x) (f y) ≤ eVariationOn f (s ∩ Icc x y) :=
        eVariationOn.edist_le f ⟨hx, le_rfl, hxy⟩ ⟨hy, hxy, le_rfl⟩
    _ = ENNReal.ofReal (l * (y - x)) := h hx hy
    _ = l * edist x y := by
        rw [edist_comm, edist_dist, Real.dist_eq, abs_of_nonneg (sub_nonneg.2 hxy),
          ENNReal.ofReal_mul (NNReal.coe_nonneg l), ENNReal.ofReal_coe_nnreal]

/-- The variation function of a map continuous and of bounded variation on `[a, b]` maps `[a, b]`
onto `[0, V]`, where `V` is the variation on `[a, b]`. -/
theorem BoundedVariationOn.image_variationOnFromTo_Icc {γ : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hb : BoundedVariationOn γ (Icc a b)) (hc : ContinuousOn γ (Icc a b)) :
    variationOnFromTo γ (Icc a b) a '' Icc a b = Icc 0 (eVariationOn γ (Icc a b)).toReal := by
  have ha : a ∈ Icc a b := left_mem_Icc.2 hab
  have hb' : b ∈ Icc a b := right_mem_Icc.2 hab
  have hφa : variationOnFromTo γ (Icc a b) a a = 0 := variationOnFromTo.self γ _ a
  have hφb : variationOnFromTo γ (Icc a b) a b = (eVariationOn γ (Icc a b)).toReal := by
    rw [variationOnFromTo.eq_of_le γ _ hab, inter_self]
  have hmono := variationOnFromTo.monotoneOn hb.locallyBoundedVariationOn ha
  apply Subset.antisymm
  · rintro _ ⟨t, ht, rfl⟩
    exact ⟨hφa ▸ hmono ha ht ht.1, hφb ▸ hmono ht hb' ht.2⟩
  · rw [← hφa, ← hφb]
    exact intermediate_value_Icc hab (hb.continuousOn_variationOnFromTo hc ha)

/-- For `K ≥ 0` there is a `K`-Lipschitz map of `ℝ` into `[0, K]` sending `[0, 1]` onto `[0, K]`
(the map `u ↦ K * projIcc 0 1 u`). -/
theorem exists_lipschitzWith_mapsTo_image_Icc (K : ℝ≥0) :
    ∃ q : ℝ → ℝ, LipschitzWith K q ∧ MapsTo q univ (Icc 0 (K : ℝ)) ∧
      q '' Icc 0 1 = Icc 0 (K : ℝ) := by
  refine ⟨fun u ↦ K * (projIcc (0 : ℝ) 1 zero_le_one u : ℝ), ?_, fun u _ ↦ ?_, ?_⟩
  · refine LipschitzWith.of_dist_le_mul fun u v ↦ ?_
    simp only [Real.dist_eq, ← mul_sub, abs_mul, NNReal.abs_eq]
    have := (LipschitzWith.projIcc (zero_le_one' ℝ)).dist_le_mul u v
    rw [NNReal.coe_one, one_mul, Subtype.dist_eq, Real.dist_eq] at this
    exact mul_le_mul_of_nonneg_left this K.2
  · have := (projIcc (0 : ℝ) 1 zero_le_one u).2
    exact ⟨mul_nonneg K.2 this.1, mul_le_of_le_one_right K.2 this.2⟩
  · rw [image_congr (g := ((K : ℝ) * ·)) fun u hu ↦ by simp [projIcc_of_mem _ hu]]
    simpa using image_mul_left_Icc (NNReal.coe_nonneg K) (zero_le_one' ℝ)

/-- A map continuous and of bounded variation `V` on `[0, 1]` has a `V`-Lipschitz
reparametrization with the same image of `[0, 1]` (constant speed). -/
theorem BoundedVariationOn.exists_lipschitzWith_image_Icc_eq_of_continuousOn {γ : ℝ → E}
    (hb : BoundedVariationOn γ (Icc 0 1)) (hc : ContinuousOn γ (Icc 0 1)) :
    ∃ p : ℝ → E, LipschitzWith (eVariationOn γ (Icc 0 1)).toNNReal p ∧
      p '' Icc 0 1 = γ '' Icc 0 1 := by
  have h0 : (0 : ℝ) ∈ Icc 0 1 := left_mem_Icc.2 zero_le_one
  have hl := hb.locallyBoundedVariationOn
  have himg := hb.image_variationOnFromTo_Icc zero_le_one hc
  rw [← ENNReal.coe_toNNReal_eq_toReal] at himg
  set K := (eVariationOn γ (Icc 0 1)).toNNReal
  set g := naturalParameterization γ (Icc 0 1) 0
  have hgL : LipschitzOnWith 1 g (Icc 0 (K : ℝ)) := by
    have := has_unit_speed_naturalParameterization γ hl h0
    rw [himg] at this
    exact this.lipschitzOnWith
  have hgimg : g '' Icc 0 (K : ℝ) = γ '' Icc 0 1 := by
    rw [← himg, image_image]
    exact image_congr fun t ht ↦
      edist_eq_zero.1 (edist_naturalParameterization_eq_zero hl h0 ht)
  obtain ⟨q, hqL, hqmaps, hqimg⟩ := exists_lipschitzWith_mapsTo_image_Icc K
  refine ⟨g ∘ q, fun u v ↦ ?_, by rw [image_comp, hqimg, hgimg]⟩
  calc edist (g (q u)) (g (q v)) ≤ 1 * edist (q u) (q v) :=
        hgL (hqmaps (mem_univ u)) (hqmaps (mem_univ v))
    _ ≤ _ := by rw [one_mul]; exact hqL u v


/-- A `K`-Lipschitz map of `ℝ` has variation at most `K (b - a)` on `[a, b]`. -/
theorem LipschitzWith.eVariationOn_Icc_le {f : ℝ → E} {K : ℝ≥0} (hf : LipschitzWith K f)
    {a b : ℝ} (hab : a ≤ b) : eVariationOn f (Icc a b) ≤ K * ENNReal.ofReal (b - a) := by
  have h := (hf.lipschitzOnWith (s := univ)).comp_eVariationOn_le (g := id) (s := Icc a b)
    (mapsTo_univ _ _)
  have hid := (monotoneOn_id (s := Icc a b)).eVariationOn_eq (left_mem_Icc.2 hab)
    (right_mem_Icc.2 hab)
  rw [inter_self] at hid
  rwa [Function.comp_id, hid] at h

/-- Lower semicontinuity of the variation in the form used for minimizing sequences: if `F i`
tends to `f` pointwise on `s` and the variations of `F i` are eventually below every `v > L`,
then the variation of `f` is at most `L`. -/
theorem eVariationOn_le_of_tendsto {ι : Type*} {F : ι → ℝ → E} {p : Filter ι} [p.NeBot]
    {f : ℝ → E} {s : Set ℝ} (hF : ∀ x ∈ s, Tendsto (fun i ↦ F i x) p (𝓝 (f x))) {L : ℝ≥0∞}
    (hL : ∀ v, L < v → ∀ᶠ i in p, eVariationOn (F i) s < v) : eVariationOn f s ≤ L := by
  refine le_of_not_gt fun hlt ↦ ?_
  obtain ⟨v, hLv, hv⟩ := exists_between hlt
  obtain ⟨i, h1, h2⟩ := ((eVariationOn.lowerSemicontinuous_aux hF hv).and (hL v hLv)).exists
  exact lt_asymm h1 h2

/-- A map continuous on `[0, 1]` with variation at most `M ≠ ∞` there has an `M`-Lipschitz
reparametrization with the same image of `[0, 1]` and no larger variation on `[0, 1]`. -/
theorem ContinuousOn.exists_lipschitzWith_image_Icc_eq_of_eVariationOn_le {γ : ℝ → E}
    (hc : ContinuousOn γ (Icc 0 1)) {M : ℝ≥0∞} (hM : M ≠ ⊤)
    (hγM : eVariationOn γ (Icc 0 1) ≤ M) :
    ∃ p : ℝ → E, LipschitzWith M.toNNReal p ∧ p '' Icc 0 1 = γ '' Icc 0 1 ∧
      eVariationOn p (Icc 0 1) ≤ eVariationOn γ (Icc 0 1) := by
  have hb : BoundedVariationOn γ (Icc 0 1) := ne_top_of_le_ne_top hM hγM
  obtain ⟨p, hp, hpR⟩ := hb.exists_lipschitzWith_image_Icc_eq_of_continuousOn hc
  refine ⟨p, hp.weaken (ENNReal.toNNReal_mono hM hγM), hpR, ?_⟩
  have := hp.eVariationOn_Icc_le zero_le_one
  rwa [sub_zero, ENNReal.ofReal_one, mul_one, ENNReal.coe_toNNReal hb] at this

/-- Uniformly `K`-Lipschitz maps all sending `[0, 1]` onto the same compact set `R` have a
subsequence converging pointwise on `[0, 1]` to a `K`-Lipschitz map sending `[0, 1]` onto `R`. -/
theorem exists_subseq_tendsto_lipschitzWith_of_image_Icc_eq {R : Set E} (hR : IsCompact R)
    {K : ℝ≥0} {p : ℕ → ℝ → E} (hp : ∀ m, LipschitzWith K (p m))
    (hpR : ∀ m, p m '' Icc 0 1 = R) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∃ q : ℝ → E, LipschitzWith K q ∧ q '' Icc 0 1 = R ∧
      ∀ x ∈ Icc (0 : ℝ) 1, Tendsto (fun m ↦ p (φ m) x) atTop (𝓝 (q x)) :=
  exists_subseq_tendsto_lipschitzWith_image_Icc_eq hR hR.isClosed hp
    (fun k t ht ↦ hpR k ▸ mem_image_of_mem _ ht) tendsto_const_nhds tendsto_const_nhds
    (fun k t ht ↦ ⟨p k t, hpR k ▸ mem_image_of_mem _ ht, by simp⟩) fun k x hx ↦ by
      obtain ⟨t, ht, rfl⟩ := (hpR k).symm ▸ hx
      exact ⟨t, ht, by simp⟩

/-- A minimizing sequence for a finite infimum `L` of `f` over `{a | P a}` in `ℝ≥0∞`: its values
are at most `L + 1` and eventually below every `v > L`. -/
theorem ENNReal.exists_seq_eventually_lt_of_iInf_eq {α : Type*} {P : α → Prop} {f : α → ℝ≥0∞}
    {L : ℝ≥0∞} (hL : ⨅ (a) (_ : P a), f a = L) (hLtop : L ≠ ⊤) :
    ∃ x : ℕ → α, (∀ k, P (x k)) ∧ (∀ k, f (x k) ≤ L + 1) ∧
      ∀ v, L < v → ∀ᶠ k in atTop, f (x k) < v := by
  have hseq : ∀ k : ℕ, ∃ a, P a ∧ f a < L + ((k : ℝ≥0∞) + 1)⁻¹ := fun k ↦ by
    have : L < L + ((k : ℝ≥0∞) + 1)⁻¹ := ENNReal.lt_add_right hLtop (by simp)
    simpa only [← hL, iInf_lt_iff, exists_prop] using this
  choose x hx hxL using hseq
  refine ⟨x, hx, fun k ↦ (hxL k).le.trans ?_, fun v hv ↦ ?_⟩
  · gcongr; exact ENNReal.inv_le_one.2 le_add_self
  have hlim : Tendsto (fun k : ℕ ↦ L + ((k : ℝ≥0∞) + 1)⁻¹) atTop (𝓝 L) := by
    simpa [Function.comp_def] using tendsto_const_nhds.add
      (ENNReal.tendsto_inv_nat_nhds_zero.comp (tendsto_add_atTop_nat 1))
  filter_upwards [hlim.eventually (gt_mem_nhds hv)] with k hk
  exact (hxL k).trans hk

/-- If a set `R` is the image of `[0, 1]` under a map continuous and of bounded variation on
`[0, 1]`, then among all such descriptions of `R` there is one of least length (variation). -/
theorem exists_continuousOn_image_Icc_eq_eVariationOn_le {R : Set E}
    (h : ∃ γ : ℝ → E, ContinuousOn γ (Icc 0 1) ∧ BoundedVariationOn γ (Icc 0 1) ∧
      γ '' Icc 0 1 = R) :
    ∃ γ₀ : ℝ → E, ContinuousOn γ₀ (Icc 0 1) ∧ BoundedVariationOn γ₀ (Icc 0 1) ∧
      γ₀ '' Icc 0 1 = R ∧ ∀ γ : ℝ → E, ContinuousOn γ (Icc 0 1) → γ '' Icc 0 1 = R →
        eVariationOn γ₀ (Icc 0 1) ≤ eVariationOn γ (Icc 0 1) := by
  obtain ⟨γ₁, hc₁, hb₁, hR₁⟩ := h
  set s : Set ℝ := Icc 0 1
  have hRk : IsCompact R := hR₁ ▸ isCompact_Icc.image_of_continuousOn hc₁
  set L : ℝ≥0∞ := ⨅ (γ : ℝ → E) (_ : ContinuousOn γ s ∧ γ '' s = R), eVariationOn γ s with hL
  have hLle : ∀ γ, ContinuousOn γ s → γ '' s = R → L ≤ eVariationOn γ s := fun γ hc hR ↦
    iInf₂_le γ ⟨hc, hR⟩
  have hLtop : L ≠ ⊤ := ne_top_of_le_ne_top hb₁ (hLle γ₁ hc₁ hR₁)
  obtain ⟨γ, hγ, hγK, hγL⟩ := ENNReal.exists_seq_eventually_lt_of_iInf_eq hL.symm hLtop
  choose p hp hpR hpV using fun k ↦
    (hγ k).1.exists_lipschitzWith_image_Icc_eq_of_eVariationOn_le (by simp [hLtop]) (hγK k)
  obtain ⟨φ, hφ, γ₀, hγ₀L, hγ₀R, hpt⟩ :=
    exists_subseq_tendsto_lipschitzWith_of_image_Icc_eq hRk hp fun k ↦ (hpR k).trans (hγ k).2
  refine ⟨γ₀, hγ₀L.continuous.continuousOn, ?_, hγ₀R, fun γ' hc hR ↦ ?_⟩
  · simpa using hγ₀L.locallyBoundedVariationOn univ 0 1 trivial trivial
  refine (eVariationOn_le_of_tendsto hpt fun v hv ↦ ?_).trans (hLle γ' hc hR)
  filter_upwards [hφ.tendsto_atTop.eventually (hγL v hv)] with m hm
  exact (hpV _).trans_lt hm
