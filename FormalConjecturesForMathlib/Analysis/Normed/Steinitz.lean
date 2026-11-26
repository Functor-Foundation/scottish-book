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

public import Mathlib.Analysis.Convex.KreinMilman
public import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# The Steinitz lemma

`exists_list`: vectors `v i` of norm at most one with sum zero in a real normed space of dimension
`d` can be ordered so that every partial sum has norm at most `d`.

The ordering is built from the end. Given weights `λ ∈ [0, 1]^S` with `∑ λ = #S - d` and
`∑ λᵢ vᵢ = 0`, the weights `μ ∈ [0, 1]^S` with `∑ μ = #S - d - 1` and `∑ μᵢ vᵢ = 0` form a nonempty
compact polytope; at an extreme point the vectors `(vᵢ, 1)` with `0 < μᵢ < 1` are linearly
independent, so there are at most `d + 1` of them, which forces `μᵢ = 0` for some `i`: that index
comes last. The sum over `S` equals `∑ (1 - λᵢ) vᵢ`, of norm at most `∑ (1 - λᵢ) = d`.

## Main declarations

* `Steinitz.weightPolytope v S c`: the polytope of weights above.
* `Steinitz.linearIndependent_of_mem_extremePoints`: at an extreme point the vectors `(vᵢ, 1)` with
  fractional weight are linearly independent.
* `Finset.sum_eq_card_filter_not_add_sum_filter` and `Finset.card_sub_card_filter_lt_sum`: counting
  weights equal to one, used in `Steinitz.exists_eq_zero_of_card_filter_le`.
* `Steinitz.exists_drop`: the reduction step.
* `Steinitz.norm_list_take_sum_le`, `Steinitz.nodup_append_singleton_of_toFinset_eq_erase` and
  `List.forall_take_append_singleton`: list facts used to append the last index in
  `Steinitz.exists_list_aux`.
* `Steinitz.exists_list`: the Steinitz lemma; `Steinitz.exists_list_of_norm_le` for vectors of norm
  at most `c`; `Steinitz.exists_list_of_norm_le_of_sum` for a finite family with arbitrary sum
  (subtract the average, `Steinitz.sum_sub_inv_card_smul_sum`); `Steinitz.exists_list_finset` for a
  finite set of vectors with arbitrary sum (through `List.toFinset_map_subtype_val`).

## References

* E. Steinitz, *Bedingt konvergente Reihen und konvexe Systeme*, J. Reine Angew. Math. 143 (1913),
  128–175 (the lemma with a worse constant).
* The constant `d` and the extreme-point argument are due to Grinberg and Sevast'yanov (1980).
-/

@[expose] public section

namespace Steinitz

open Finset Module

variable {ι E : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- The polytope of weights `μ ∈ [0, 1]^S`, vanishing outside `S`, with `∑ μᵢ = c` and
`∑ μᵢ vᵢ = 0`. -/
def weightPolytope (v : ι → E) (S : Finset ι) (c : ℝ) : Set (ι → ℝ) :=
  Set.Icc 0 (fun j ↦ if j ∈ S then 1 else 0) ∩ {μ | ∑ j ∈ S, μ j = c} ∩
    {μ | ∑ j ∈ S, μ j • v j = 0}

omit [Fintype ι] [FiniteDimensional ℝ E] in
lemma isCompact_weightPolytope (v : ι → E) (S : Finset ι) (c : ℝ) :
    IsCompact (weightPolytope v S c) := by
  refine (isCompact_Icc.inter_right ?_).inter_right ?_
  · exact isClosed_eq (continuous_finsetSum _ fun j _ ↦ continuous_apply j) continuous_const
  · exact isClosed_eq (continuous_finsetSum _ fun j _ ↦
      (continuous_apply j).smul continuous_const) continuous_const

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Scaling weights with sum `a` by `c / a` gives a point of `weightPolytope v S c`. -/
lemma weightPolytope_nonempty (v : ι → E) (S : Finset ι) {lam : ι → ℝ} {a c : ℝ} (ha : 0 < a)
    (hc0 : 0 ≤ c) (hca : c ≤ a) (h01 : ∀ j ∈ S, 0 ≤ lam j ∧ lam j ≤ 1)
    (hsum : ∑ j ∈ S, lam j = a) (hv : ∑ j ∈ S, lam j • v j = 0) :
    (weightPolytope v S c).Nonempty := by
  set t := c / a
  have ht0 : 0 ≤ t := div_nonneg hc0 ha.le
  have ht1 : t ≤ 1 := (div_le_one ha).2 hca
  refine ⟨fun j ↦ if j ∈ S then t * lam j else 0, ⟨⟨⟨fun j ↦ ?_, fun j ↦ ?_⟩, ?_⟩, ?_⟩⟩
  · by_cases hj : j ∈ S
    · simp only [hj, if_true, Pi.zero_apply]
      exact mul_nonneg ht0 (h01 j hj).1
    · simp [hj]
  · by_cases hj : j ∈ S
    · simp only [hj, if_true]
      exact mul_le_one₀ ht1 (h01 j hj).1 (h01 j hj).2
    · simp [hj]
  · show ∑ j ∈ S, (if j ∈ S then t * lam j else 0) = c
    rw [Finset.sum_congr rfl fun j hj ↦ if_pos hj, ← Finset.mul_sum, hsum]
    exact div_mul_cancel₀ c ha.ne'
  · show ∑ j ∈ S, (if j ∈ S then t * lam j else 0) • v j = 0
    rw [Finset.sum_congr rfl fun j hj ↦ by rw [if_pos hj, mul_smul], ← Finset.smul_sum, hv,
      smul_zero]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- Moving a point of `weightPolytope v S c` by `w` with `∑ wⱼ = 0` and `∑ wⱼ vⱼ = 0` stays in the
polytope when every moved weight stays in `[0, 1]`. -/
lemma add_mem_weightPolytope {v : ι → E} {S : Finset ι} {c : ℝ} {μ w : ι → ℝ}
    (hμ : μ ∈ weightPolytope v S c) (hw : ∑ j ∈ S, w j = 0) (hwv : ∑ j ∈ S, w j • v j = 0)
    (hle : ∀ i, w i ≠ 0 → i ∈ S ∧ |w i| ≤ μ i ∧ |w i| ≤ 1 - μ i) :
    μ + w ∈ weightPolytope v S c := by
  obtain ⟨⟨⟨hμ0, hμb⟩, hμsum⟩, hμv⟩ := hμ
  refine ⟨⟨⟨fun i ↦ ?_, fun i ↦ ?_⟩, ?_⟩, ?_⟩
  · show 0 ≤ μ i + w i
    by_cases hi : w i = 0
    · rw [hi, add_zero]; exact hμ0 i
    · linarith [(hle i hi).2.1, neg_abs_le (w i)]
  · show μ i + w i ≤ if i ∈ S then 1 else 0
    by_cases hi : w i = 0
    · rw [hi, add_zero]; exact hμb i
    · rw [if_pos (hle i hi).1]
      linarith [(hle i hi).2.2, le_abs_self (w i)]
  · show ∑ j ∈ S, (μ j + w j) = c
    rw [Finset.sum_add_distrib, hw, add_zero]; exact hμsum
  · show ∑ j ∈ S, (μ j + w j) • v j = 0
    simp only [add_smul, Finset.sum_add_distrib, hwv, add_zero]; exact hμv

/-- For finitely many indices with `0 < f i`, some `t > 0` makes every `|t * w i|` at most `f i`. -/
theorem _root_.Finset.exists_pos_forall_abs_mul_le {κ : Type*} (F : Finset κ) (w f : κ → ℝ)
    (hf : ∀ i ∈ F, 0 < f i) : ∃ t > 0, ∀ i ∈ F, |t * w i| ≤ f i := by
  have h : ∀ i ∈ F, ∀ᶠ t in nhdsWithin (0 : ℝ) (Set.Ioi 0), |t * w i| ≤ f i := fun i hi ↦ by
    have h0 : Filter.Tendsto (fun t : ℝ ↦ |t * w i|) (nhds 0) (nhds |0 * w i|) :=
      ((continuous_id.mul continuous_const).abs.tendsto (0 : ℝ))
    have : Filter.Tendsto (fun t : ℝ ↦ |t * w i|) (nhdsWithin 0 (Set.Ioi 0)) (nhds 0) := by
      simpa using h0.mono_left nhdsWithin_le_nhds
    exact this.eventually (ge_mem_nhds (hf i hi))
  obtain ⟨t, ht, ht0⟩ := ((Filter.eventually_all_finset F).2 h |>.and self_mem_nhdsWithin).exists
  exact ⟨t, ht0, ht⟩

/-- An extreme point `x` of a set containing `x + w` and `x - w` forces `w = 0`. -/
theorem _root_.eq_zero_of_mem_extremePoints_of_add_mem_of_sub_mem {F : Type*} [AddCommGroup F]
    [Module ℝ F] {A : Set F} {x w : F} (hx : x ∈ A.extremePoints ℝ) (h₁ : x + w ∈ A)
    (h₂ : x - w ∈ A) : w = 0 := by
  have hseg : x ∈ openSegment ℝ (x - w) (x + w) :=
    ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by module⟩
  simpa using hx.2 h₂ h₁ hseg

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- A linear relation between the vectors `(vⱼ, 1)`, `j ∈ F ⊆ S`, gives nonzero weights `w`
vanishing off `F` with `∑ w = 0` and `∑ w v = 0` over `S`. -/
lemma exists_weights_of_not_linearIndependent {v : ι → E} {S F : Finset ι} (hFS : F ⊆ S)
    (hLI : ¬ LinearIndependent ℝ (fun j : F ↦ ((v j, (1 : ℝ)) : E × ℝ))) :
    ∃ w : ι → ℝ, (∀ i, w i ≠ 0 → i ∈ F) ∧ ∑ i ∈ S, w i = 0 ∧ ∑ i ∈ S, w i • v i = 0 ∧ w ≠ 0 := by
  obtain ⟨g, hg, j₀, hj₀⟩ := Fintype.not_linearIndependent_iff.1 hLI
  set w : ι → ℝ := fun i ↦ if h : i ∈ F then g ⟨i, h⟩ else 0
  have hg1 : ∑ j : F, g j • v j = 0 := by simpa [Prod.fst_sum] using congrArg Prod.fst hg
  have hg2 : ∑ j : F, g j = 0 := by simpa [Prod.snd_sum] using congrArg Prod.snd hg
  refine ⟨w, fun i hi ↦ by_contra fun hiF ↦ hi (by simp [w, hiF]), ?_, ?_,
    fun h ↦ hj₀ (by simpa [w, j₀.2] using congrFun h j₀)⟩
  · rw [← Finset.sum_subset hFS (fun i _ hiF ↦ by simp [w, hiF]), ← hg2, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w, j.2]
  · rw [← Finset.sum_subset hFS (fun i _ hiF ↦ by simp [w, hiF]), ← hg1, ← Finset.sum_coe_sort F]
    exact Finset.sum_congr rfl fun j _ ↦ by simp [w, j.2]

omit [Fintype ι] [FiniteDimensional ℝ E] in
/-- At an extreme point `μ` of `weightPolytope v S c`, the vectors `(vⱼ, 1)` with `0 < μⱼ < 1` are
linearly independent: otherwise `μ` could be moved both ways along a relation between them. -/
lemma linearIndependent_of_mem_extremePoints {v : ι → E} {S : Finset ι} {c : ℝ} {μ : ι → ℝ}
    (hμ : μ ∈ Set.extremePoints ℝ (weightPolytope v S c)) :
    LinearIndependent ℝ
      (fun j : S.filter (fun j ↦ 0 < μ j ∧ μ j < 1) ↦ ((v j, (1 : ℝ)) : E × ℝ)) := by
  by_contra hLI
  obtain ⟨w, hwF, hw2, hw1, hw0⟩ :=
    exists_weights_of_not_linearIndependent (Finset.filter_subset _ _) hLI
  obtain ⟨t, ht, htw⟩ := (S.filter fun j ↦ 0 < μ j ∧ μ j < 1).exists_pos_forall_abs_mul_le w
    (fun i ↦ min (μ i) (1 - μ i)) fun i hi ↦ by
      have := (Finset.mem_filter.1 hi).2
      exact lt_min this.1 (by linarith [this.2])
  have hmem : ∀ s : ℝ, |s| = t → μ + s • w ∈ weightPolytope v S c := by
    intro s hs
    refine add_mem_weightPolytope hμ.1 ?_ ?_ fun i hi ↦ ?_
    · simp only [Pi.smul_apply, smul_eq_mul, ← Finset.mul_sum, hw2, mul_zero]
    · simp only [Pi.smul_apply, smul_eq_mul, mul_smul, ← Finset.smul_sum, hw1, smul_zero]
    · have hiF := hwF i (right_ne_zero_of_mul hi)
      have hsw : |(s • w) i| ≤ min (μ i) (1 - μ i) := by
        rw [Pi.smul_apply, smul_eq_mul, abs_mul, hs, ← abs_of_pos ht, ← abs_mul]
        exact htw i hiF
      exact ⟨Finset.filter_subset _ _ hiF, hsw.trans (min_le_left _ _),
        hsw.trans (min_le_right _ _)⟩
  have h := eq_zero_of_mem_extremePoints_of_add_mem_of_sub_mem hμ (hmem t (abs_of_pos ht))
    (by simpa [sub_eq_add_neg] using hmem (-t) (by simp [abs_of_pos ht]))
  exact hw0 ((smul_eq_zero.1 h).resolve_left ht.ne')

/-- If `f j = 1` whenever `p j` fails, then `∑_{j ∈ s} f j` is the number of `j ∈ s` with `¬ p j`
plus the sum of `f` over the `j ∈ s` with `p j`. -/
lemma _root_.Finset.sum_eq_card_filter_not_add_sum_filter {α : Type*} {s : Finset α}
    {p : α → Prop} [DecidablePred p] {f : α → ℝ} (h1 : ∀ j ∈ s, ¬ p j → f j = 1) :
    ∑ j ∈ s, f j = ((s.filter fun j ↦ ¬ p j).card : ℝ) + ∑ j ∈ s.filter p, f j := by
  rw [← Finset.sum_filter_add_sum_filter_not s p f, add_comm, Finset.card_eq_sum_ones,
    Nat.cast_sum]
  congr 1
  exact Finset.sum_congr rfl fun j hj ↦ by
    rw [Finset.mem_filter] at hj
    rw [h1 j hj.1 hj.2, Nat.cast_one]

/-- If `f > 0` on `s`, `f j = 1` whenever `p j` fails and at most `k > 0` indices of `s` satisfy
`p`, then `#s - k < ∑_{j ∈ s} f j`. -/
lemma _root_.Finset.card_sub_card_filter_lt_sum {α : Type*} {s : Finset α} {p : α → Prop}
    [DecidablePred p] {f : α → ℝ} {k : ℕ} (hpos : ∀ j ∈ s, 0 < f j)
    (h1 : ∀ j ∈ s, ¬ p j → f j = 1) (hk : (s.filter p).card ≤ k) (hk0 : 0 < k) :
    (s.card : ℝ) - k < ∑ j ∈ s, f j := by
  have hcards : ((s.filter p).card : ℝ) + ((s.filter fun j ↦ ¬ p j).card : ℝ) = s.card := by
    exact_mod_cast Finset.card_filter_add_card_filter_not p
  have hk' : ((s.filter p).card : ℝ) ≤ k := by exact_mod_cast hk
  have hk0' : (0 : ℝ) < k := by exact_mod_cast hk0
  rw [Finset.sum_eq_card_filter_not_add_sum_filter h1]
  rcases (s.filter p).eq_empty_or_nonempty with hF | hF
  · rw [hF, Finset.card_empty, Nat.cast_zero] at hcards
    rw [hF, Finset.sum_empty]
    linarith
  · have := Finset.sum_pos (fun j hj ↦ hpos j (Finset.mem_filter.1 hj).1) hF
    linarith

omit [Fintype ι] [DecidableEq ι] in
/-- Weights in `[0, 1]` on `S` with `∑ μ = #S - d - 1`, of which at most `d + 1` lie strictly
between `0` and `1`, include a zero weight. -/
lemma exists_eq_zero_of_card_filter_le {S : Finset ι} {μ : ι → ℝ} {d : ℕ}
    (h0 : ∀ j ∈ S, 0 ≤ μ j) (h1 : ∀ j ∈ S, μ j ≤ 1)
    (hsum : ∑ j ∈ S, μ j = (S.card : ℝ) - d - 1)
    (hF : (S.filter fun j ↦ 0 < μ j ∧ μ j < 1).card ≤ d + 1) : ∃ i ∈ S, μ i = 0 := by
  by_contra hall
  simp only [not_exists, not_and] at hall
  have hpos : ∀ j ∈ S, 0 < μ j := fun j hj ↦ lt_of_le_of_ne (h0 j hj) (Ne.symm (hall j hj))
  have h := Finset.card_sub_card_filter_lt_sum hpos
    (fun j hj hn ↦ le_antisymm (h1 j hj) (not_lt.1 fun h ↦ hn ⟨hpos j hj, h⟩)) hF d.succ_pos
  push_cast at h
  linarith

omit [Fintype ι] in
/-- At an extreme point of `weightPolytope v S (#S - d - 1)` some weight vanishes. -/
lemma exists_eq_zero_of_mem_extremePoints {v : ι → E} {S : Finset ι} {μ : ι → ℝ}
    (hμ : μ ∈ Set.extremePoints ℝ (weightPolytope v S ((S.card : ℝ) - finrank ℝ E - 1))) :
    ∃ i ∈ S, μ i = 0 := by
  have hcard := (linearIndependent_of_mem_extremePoints hμ).fintype_card_le_finrank
  rw [Module.finrank_prod, Module.finrank_self, Fintype.card_coe] at hcard
  obtain ⟨⟨⟨⟨hμ0, hμb⟩, hμsum⟩, -⟩, -⟩ := hμ
  exact exists_eq_zero_of_card_filter_le (fun j _ ↦ hμ0 j)
    (fun j hj ↦ by simpa [hj] using hμb j) hμsum hcard

omit [Fintype ι] in
/-- Reduction step: weights on `S` summing to `#S - d` give weights on `S` minus one index summing
to `#S - 1 - d`. -/
lemma exists_drop (v : ι → E) (S : Finset ι) (hk : finrank ℝ E + 1 ≤ S.card) (lam : ι → ℝ)
    (h01 : ∀ j ∈ S, 0 ≤ lam j ∧ lam j ≤ 1)
    (hsum : ∑ j ∈ S, lam j = (S.card : ℝ) - finrank ℝ E)
    (hv : ∑ j ∈ S, lam j • v j = 0) :
    ∃ i ∈ S, ∃ μ : ι → ℝ, (∀ j ∈ S.erase i, 0 ≤ μ j ∧ μ j ≤ 1) ∧
      ∑ j ∈ S.erase i, μ j = ((S.erase i).card : ℝ) - finrank ℝ E ∧
      ∑ j ∈ S.erase i, μ j • v j = 0 := by
  have hk' : (finrank ℝ E : ℝ) + 1 ≤ S.card := by exact_mod_cast hk
  have hne := weightPolytope_nonempty v S (a := (S.card : ℝ) - finrank ℝ E)
    (c := (S.card : ℝ) - finrank ℝ E - 1) (by linarith) (by linarith) (by linarith) h01 hsum hv
  obtain ⟨μ, hμ⟩ := (isCompact_weightPolytope v S _).extremePoints_nonempty hne
  obtain ⟨i, hiS, hi0⟩ := exists_eq_zero_of_mem_extremePoints hμ
  obtain ⟨⟨⟨⟨hμ0, hμb⟩, hμsum⟩, hμv⟩, -⟩ := hμ
  refine ⟨i, hiS, μ, fun j hj ↦ ⟨hμ0 j, ?_⟩, ?_, ?_⟩
  · simpa [Finset.mem_of_mem_erase hj] using hμb j
  · change ∑ j ∈ S, μ j = _ at hμsum
    rw [← Finset.add_sum_erase S μ hiS, hi0, zero_add] at hμsum
    rw [hμsum, Finset.card_erase_of_mem hiS, Nat.cast_sub (by omega : 1 ≤ S.card)]
    simp only [Nat.cast_one]
    ring
  · change ∑ j ∈ S, μ j • v j = 0 at hμv
    rw [← Finset.add_sum_erase S (fun j ↦ μ j • v j) hiS, hi0, zero_smul, zero_add] at hμv
    exact hμv

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- A sum of `n` vectors of norm at most one has norm at most `n`. -/
lemma norm_list_sum_le (v : ι → E) (hv1 : ∀ i, ‖v i‖ ≤ 1) (l : List ι) :
    ‖(l.map v).sum‖ ≤ l.length := by
  induction l with
  | nil => simp
  | cons a l ih =>
    simp only [List.map_cons, List.sum_cons, List.length_cons]
    calc ‖v a + (l.map v).sum‖ ≤ ‖v a‖ + ‖(l.map v).sum‖ := norm_add_le _ _
      _ ≤ 1 + l.length := add_le_add (hv1 a) ih
      _ = ((l.length + 1 : ℕ) : ℝ) := by push_cast; ring

omit [Fintype ι] in
/-- Appending `i` to a list of the indices of `S` other than `i` lists all of `S`. -/
lemma toFinset_append_singleton {l : List ι} {S : Finset ι} {i : ι}
    (hl : l.toFinset = S.erase i) (hi : i ∈ S) : (l ++ [i]).toFinset = S := by
  rw [List.toFinset_append, hl, List.toFinset_cons, List.toFinset_nil, insert_empty_eq,
    Finset.union_comm, ← Finset.insert_eq, Finset.insert_erase hi]

omit [Fintype ι] [DecidableEq ι] [FiniteDimensional ℝ E] in
/-- If `λ ∈ [0, 1]^S`, `∑ λ = #S - d` and `∑ λⱼ vⱼ = 0` for vectors of norm at most one, then
`‖∑ vⱼ‖ ≤ d`, since the sum equals `∑ (1 - λⱼ) vⱼ`. -/
lemma norm_sum_le_of_weights {v : ι → E} (hv1 : ∀ i, ‖v i‖ ≤ 1) {S : Finset ι} {lam : ι → ℝ}
    {d : ℝ} (h01 : ∀ j ∈ S, 0 ≤ lam j ∧ lam j ≤ 1) (hsum : ∑ j ∈ S, lam j = (S.card : ℝ) - d)
    (hv : ∑ j ∈ S, lam j • v j = 0) : ‖∑ j ∈ S, v j‖ ≤ d := by
  have heq : ∑ j ∈ S, v j = ∑ j ∈ S, (1 - lam j) • v j := by
    simp only [sub_smul, one_smul, Finset.sum_sub_distrib, hv, sub_zero]
  rw [heq]
  calc ‖∑ j ∈ S, (1 - lam j) • v j‖ ≤ ∑ j ∈ S, ‖(1 - lam j) • v j‖ := norm_sum_le _ _
    _ ≤ ∑ j ∈ S, (1 - lam j) := Finset.sum_le_sum fun j hj ↦ by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith [(h01 j hj).2])]
        exact mul_le_of_le_one_right (by linarith [(h01 j hj).2]) (hv1 j)
    _ = d := by
        rw [Finset.sum_sub_distrib, hsum, Finset.sum_const, nsmul_eq_mul, mul_one]
        ring

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Every partial sum of `n` vectors of norm at most one has norm at most `n`. -/
lemma norm_list_take_sum_le (v : ι → E) (hv1 : ∀ i, ‖v i‖ ≤ 1) (l : List ι) (j : ℕ) :
    ‖((l.take j).map v).sum‖ ≤ l.length :=
  (norm_list_sum_le v hv1 _).trans (by rw [List.length_take]; exact_mod_cast min_le_right _ _)

omit [Fintype ι] in
/-- Appending `i` to a duplicate-free list of the indices of `S` other than `i` gives a
duplicate-free list. -/
lemma nodup_append_singleton_of_toFinset_eq_erase {l : List ι} {S : Finset ι} {i : ι}
    (hl : l.Nodup) (hlS : l.toFinset = S.erase i) : (l ++ [i]).Nodup := by
  rw [← List.concat_eq_append, List.nodup_concat]
  exact ⟨fun h ↦ by simpa [hlS] using List.mem_toFinset.2 h, hl⟩

/-- A property of all prefixes of `l` that also holds for `l ++ [a]` holds for all prefixes of
`l ++ [a]`. -/
theorem _root_.List.forall_take_append_singleton {α : Type*} {p : List α → Prop} {l : List α}
    {a : α} (h : ∀ j ≤ l.length, p (l.take j)) (ha : p (l ++ [a])) :
    ∀ j ≤ (l ++ [a]).length, p ((l ++ [a]).take j) := by
  intro j hj
  by_cases hjl : j ≤ l.length
  · rw [List.take_append_of_le_length hjl]
    exact h j hjl
  · rw [show j = (l ++ [a]).length by simp at hj ⊢; omega, List.take_length]
    exact ha

omit [Fintype ι] in
/-- The ordering, by induction on the number of indices. -/
theorem exists_list_aux (v : ι → E) (hv1 : ∀ i, ‖v i‖ ≤ 1) :
    ∀ (n : ℕ) (S : Finset ι), S.card = n →
      (S.card ≤ finrank ℝ E ∨ ∃ lam : ι → ℝ, (∀ j ∈ S, 0 ≤ lam j ∧ lam j ≤ 1) ∧
        ∑ j ∈ S, lam j = (S.card : ℝ) - finrank ℝ E ∧ ∑ j ∈ S, lam j • v j = 0) →
      ∃ l : List ι, l.Nodup ∧ l.toFinset = S ∧
        ∀ j ≤ l.length, ‖((l.take j).map v).sum‖ ≤ finrank ℝ E := by
  intro n
  induction n with
  | zero => exact fun S hS _ ↦ ⟨[], List.nodup_nil, by simp [Finset.card_eq_zero.1 hS], by simp⟩
  | succ n ih =>
    intro S hS hcond
    by_cases hsmall : S.card ≤ finrank ℝ E
    · exact ⟨S.toList, S.nodup_toList, S.toList_toFinset, fun j _ ↦
        (norm_list_take_sum_le v hv1 _ j).trans (by simpa using hsmall)⟩
    obtain ⟨lam, h01, hsum, hvsum⟩ := hcond.resolve_left hsmall
    obtain ⟨i, hiS, μ, hμ01, hμsum, hμv⟩ := exists_drop v S (by omega) lam h01 hsum hvsum
    obtain ⟨l', hl'nd, hl'S, hl'b⟩ := ih (S.erase i)
      (by rw [Finset.card_erase_of_mem hiS, hS]; rfl) (Or.inr ⟨μ, hμ01, hμsum, hμv⟩)
    have hnd := nodup_append_singleton_of_toFinset_eq_erase hl'nd hl'S
    have hfin := toFinset_append_singleton hl'S hiS
    refine ⟨l' ++ [i], hnd, hfin, List.forall_take_append_singleton
      (p := fun l ↦ ‖(l.map v).sum‖ ≤ finrank ℝ E) hl'b ?_⟩
    rw [← List.sum_toFinset _ hnd, hfin]
    exact norm_sum_le_of_weights hv1 h01 hsum hvsum

/-- **Steinitz lemma.** Vectors of norm at most one with sum zero in a real normed space of
dimension `d` can be listed so that every partial sum has norm at most `d`. -/
theorem exists_list (v : ι → E) (hv1 : ∀ i, ‖v i‖ ≤ 1) (h0 : ∑ i, v i = 0) :
    ∃ l : List ι, l.Nodup ∧ l.toFinset = univ ∧
      ∀ j ≤ l.length, ‖((l.take j).map v).sum‖ ≤ finrank ℝ E := by
  refine exists_list_aux v hv1 _ univ rfl ?_
  by_cases h : (univ : Finset ι).card ≤ finrank ℝ E
  · exact Or.inl h
  · right
    set k := (univ : Finset ι).card
    have hk : (finrank ℝ E : ℝ) < k := by exact_mod_cast not_le.1 h
    have hk0 : (0 : ℝ) < k := lt_of_le_of_lt (Nat.cast_nonneg _) hk
    refine ⟨fun _ ↦ ((k : ℝ) - finrank ℝ E) / k, fun j _ ↦ ⟨div_nonneg (by linarith) hk0.le,
      (div_le_one hk0).2 (by linarith [(Nat.cast_nonneg (finrank ℝ E) : (0 : ℝ) ≤ _)])⟩, ?_, ?_⟩
    · rw [Finset.sum_const, nsmul_eq_mul, mul_div_cancel₀ _ hk0.ne']
    · rw [← Finset.smul_sum, h0, smul_zero]

/-- **Steinitz lemma**, scaled: vectors of norm at most `c` with sum zero can be listed so that
every partial sum has norm at most `d * c`. -/
theorem exists_list_of_norm_le (v : ι → E) {c : ℝ} (hc : 0 ≤ c) (hv : ∀ i, ‖v i‖ ≤ c)
    (h0 : ∑ i, v i = 0) :
    ∃ l : List ι, l.Nodup ∧ l.toFinset = univ ∧
      ∀ j ≤ l.length, ‖((l.take j).map v).sum‖ ≤ finrank ℝ E * c := by
  rcases hc.eq_or_lt with rfl | hc
  · refine ⟨univ.toList, nodup_toList _, toList_toFinset _, fun j _ ↦ ?_⟩
    rw [List.sum_eq_zero fun x hx ↦ ?_, norm_zero, mul_zero]
    obtain ⟨i, -, rfl⟩ := List.mem_map.1 hx
    exact norm_le_zero_iff.1 (hv i)
  have hv1 : ∀ i, ‖c⁻¹ • v i‖ ≤ 1 := fun i ↦ by
    rw [norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc, inv_mul_le_iff₀ hc, mul_one]
    exact hv i
  have h0' : ∑ i, c⁻¹ • v i = 0 := by rw [← Finset.smul_sum, h0, smul_zero]
  obtain ⟨l, hnd, hfin, hb⟩ := exists_list (fun i ↦ c⁻¹ • v i) hv1 h0'
  refine ⟨l, hnd, hfin, fun j hj ↦ ?_⟩
  have h := hb j hj
  have hmap : (l.take j).map (fun i ↦ c⁻¹ • v i) = ((l.take j).map v).map (c⁻¹ • ·) := by
    rw [List.map_map]; rfl
  rw [hmap, ← List.smul_sum, norm_smul, norm_inv, Real.norm_eq_abs, abs_of_pos hc,
    inv_mul_le_iff₀ hc] at h
  rwa [mul_comm]

omit [Fintype ι] [DecidableEq ι] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
/-- Subtracting `a` from every term of a list subtracts `length • a` from the sum. -/
lemma list_sum_map_sub {α : Type*} (l : List α) (f : α → E) (a : E) :
    (l.map fun i ↦ f i - a).sum = (l.map f).sum - l.length • a := by
  induction l with
  | nil => simp
  | cons b l ih =>
    rw [List.map_cons, List.sum_cons, ih, List.map_cons, List.sum_cons, List.length_cons,
      succ_nsmul]
    abel

omit [DecidableEq ι] [FiniteDimensional ℝ E] in
/-- Subtracting the average from every vector of a finite family gives a family with sum zero. -/
lemma sum_sub_inv_card_smul_sum (v : ι → E) :
    ∑ i, (v i - (Fintype.card ι : ℝ)⁻¹ • ∑ j, v j) = 0 := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · simp
  rw [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, ← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul, mul_inv_cancel₀ (Nat.cast_ne_zero.2 Fintype.card_ne_zero), one_smul, sub_self]

omit [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [FiniteDimensional ℝ E] in
/-- A list of elements of the subtype of a finset `A` that contains every element lists exactly
the elements of `A` after forgetting the subtype. -/
lemma _root_.List.toFinset_map_subtype_val {α : Type*} [DecidableEq α] {A : Finset α}
    {l : List A} (h : l.toFinset = univ) : (l.map Subtype.val).toFinset = A := by
  ext a
  simp only [List.mem_toFinset, List.mem_map]
  refine ⟨?_, fun ha ↦ ⟨⟨a, ha⟩, ?_, rfl⟩⟩
  · rintro ⟨x, -, rfl⟩
    exact x.2
  · rw [← List.mem_toFinset, h]
    exact Finset.mem_univ _

/-- **Steinitz lemma with a nonzero sum**, for a finite type: vectors `vᵢ` of norm at most `δ`
with sum `S` can be listed so that the `k`-th partial sum is within `d (δ + ‖S‖ / #ι)` of
`(k / #ι) S`. -/
theorem exists_list_of_norm_le_of_sum (v : ι → E) {δ : ℝ} (hδ0 : 0 ≤ δ)
    (hv : ∀ i, ‖v i‖ ≤ δ) :
    ∃ l : List ι, l.Nodup ∧ l.toFinset = univ ∧ ∀ k ≤ l.length,
      ‖((l.take k).map v).sum - ((k : ℝ) / Fintype.card ι) • ∑ i, v i‖ ≤
        finrank ℝ E * (δ + ‖∑ i, v i‖ / Fintype.card ι) := by
  set S := ∑ i, v i
  set m := Fintype.card ι
  have hw : ∀ i, ‖v i - (m : ℝ)⁻¹ • S‖ ≤ δ + ‖S‖ / m := fun i ↦ by
    refine (norm_sub_le _ _).trans ?_
    rw [norm_smul, norm_inv, Real.norm_natCast, inv_mul_eq_div]
    linarith [hv i]
  obtain ⟨l, hnd, hfin, hb⟩ :=
    exists_list_of_norm_le _ (by positivity) hw (sum_sub_inv_card_smul_sum v)
  refine ⟨l, hnd, hfin, fun k hk ↦ ?_⟩
  have h := list_sum_map_sub (l.take k) v ((m : ℝ)⁻¹ • S)
  rw [List.length_take, min_eq_left hk, ← Nat.cast_smul_eq_nsmul ℝ, smul_smul,
    ← div_eq_mul_inv] at h
  rw [← h]
  exact hb k hk

omit [Fintype ι] [DecidableEq ι] in
/-- **Steinitz lemma with a nonzero sum.** Vectors `uᵢ` (`i ∈ A`) of norm at most `δ` with sum `S`
can be listed so that the `k`-th partial sum is within `d (δ + ‖S‖ / #A)` of `(k / #A) S`. -/
theorem exists_list_finset {α : Type*} [DecidableEq α] (A : Finset α) (u : α → E) {δ : ℝ}
    (hδ0 : 0 ≤ δ) (hδ : ∀ i ∈ A, ‖u i‖ ≤ δ) :
    ∃ l : List α, l.Nodup ∧ l.toFinset = A ∧ ∀ k ≤ l.length,
      ‖((l.take k).map u).sum - ((k : ℝ) / A.card) • ∑ i ∈ A, u i‖ ≤
        finrank ℝ E * (δ + ‖∑ i ∈ A, u i‖ / A.card) := by
  obtain ⟨l, hnd, hfin, hb⟩ :=
    exists_list_of_norm_le_of_sum (fun i : A ↦ u i) hδ0 fun i ↦ hδ i i.2
  refine ⟨l.map Subtype.val, hnd.map Subtype.val_injective, List.toFinset_map_subtype_val hfin,
    fun k hk ↦ ?_⟩
  rw [List.length_map] at hk
  have h := hb k hk
  rw [Finset.sum_coe_sort A u, Fintype.card_coe] at h
  rwa [← List.map_take, List.map_map]

end Steinitz
