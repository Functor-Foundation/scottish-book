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
import FormalConjectures.ScottishBook.«48»
import FormalConjecturesForMathlib.Topology.ContinuousMap.OnePointNatCesaro
import FormalConjecturesForMathlib.Analysis.Normed.Module.WeaklyNullConvexHull

/-!
# Scottish Book Problem 48: `C(E)` need not be isomorphic to `c`

Proof of `ScottishBook48.scottish_book_48` (negative answer) by Schreier's sequence, as indicated in
J. Diestel's commentary in R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed. (2015), p. 125:
a countable compact set `K` and a bounded sequence in `C(K)` converging pointwise to `0` with no
subsequence whose Cesàro means converge in norm. The argument below avoids the Riesz
representation theorem and the Bessaga–Pełczyński classification.

* `schreier ⊆ ℕ → Bool`: indicators of Schreier sets (`#s ≤ min s`); closed, hence compact,
  countable and infinite. `E₀ = ι '' schreier ⊆ ℝ` with `ι` the ternary Cantor map; `hom`.
* `f n`: the `n`-th coordinate on `E₀`. Cesàro means of any subsequence over `2t` terms have norm
  `≥ 1 / 2` (evaluate at the Schreier set `{φ t, …, φ (2t - 1)}`, `half_le_norm_cesaro`).
* Every subsequence has convex combinations of norm `≤ 2 / r` (`exists_small_convex`: averages of
  `r` block averages, the blocks growing so fast that a Schreier set meets only one of them
  substantially), hence `f` is weakly null (`ContinuousLinearMap.tendsto_zero_of_convexHull`, in
  the library; no Riesz theorem needed).
* In `c = C(ℕ ∪ {∞}, ℝ)` every bounded pointwise null sequence has a subsequence with norm-null
  Cesàro means (`ContinuousMap.exists_strictMono_cesaro_tendsto_zero`, in the library, gliding
  hump). An isomorphism `T` would carry `f` to such a sequence (`not_nonempty_equiv`), and `T⁻¹`
  would bring the Cesàro means back to `0`.
-/

namespace Funktor.ScottishBook48

noncomputable section

open Filter Topology OnePoint

/- ### No isomorphism with `c` -/

/-- A compact space carrying a bounded sequence of continuous functions such that every subsequence
has small convex combinations, while Cesàro means of subsequences over `2t` terms have norm at least
`1 / 2`, has `C(X, ℝ)` not isomorphic to `c`. -/
lemma not_nonempty_equiv {X : Type*} [TopologicalSpace X] [CompactSpace X] (f : ℕ → C(X, ℝ))
    (hconv : ∀ ψ : ℕ → ℕ, StrictMono ψ → ∀ ε > 0,
      ∃ G ∈ convexHull ℝ (Set.range (f ∘ ψ)), ‖G‖ ≤ ε)
    (hces : ∀ φ : ℕ → ℕ, StrictMono φ → ∀ t : ℕ, 1 ≤ t →
      1 / 2 ≤ ‖((2 * t : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (2 * t), f (φ i)‖)
    (hb : ∀ n, ‖f n‖ ≤ 1) :
    ¬ Nonempty (C(X, ℝ) ≃L[ℝ] C(OnePoint ℕ, ℝ)) := by
  rintro ⟨T⟩
  set g : ℕ → C(OnePoint ℕ, ℝ) := fun n ↦ T (f n) with hg
  have hgM : ∀ n, ‖g n‖ ≤ ‖(T : C(X, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ))‖ := fun n ↦ by
    calc ‖g n‖ = ‖(T : C(X, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ)) (f n)‖ := rfl
      _ ≤ ‖(T : C(X, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ))‖ * ‖f n‖ := ContinuousLinearMap.le_opNorm _ _
      _ ≤ ‖(T : C(X, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ))‖ * 1 :=
          mul_le_mul_of_nonneg_left (hb n) (ContinuousLinearMap.opNorm_nonneg _)
      _ = _ := mul_one _
  have hpt : ∀ p, Tendsto (fun n ↦ g n p) atTop (𝓝 0) := fun p ↦
    ContinuousLinearMap.tendsto_zero_of_convexHull f hconv
      ((ContinuousMap.evalCLM ℝ p).comp (T : C(X, ℝ) →L[ℝ] C(OnePoint ℕ, ℝ)))
  obtain ⟨φ, hφ, hlim⟩ := ContinuousMap.exists_strictMono_cesaro_tendsto_zero g hgM hpt
  have hback : Tendsto (fun k : ℕ ↦ T.symm ((k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, g (φ i))) atTop
      (𝓝 0) := by
    have := (T.symm.continuous.tendsto 0).comp hlim
    rwa [map_zero] at this
  have heq : ∀ k : ℕ, T.symm ((k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, g (φ i)) =
      (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, f (φ i) := fun k ↦ by
    simp [hg, map_sum]
  simp only [heq] at hback
  have h2 : Tendsto (fun t : ℕ ↦ 2 * (t + 1)) atTop atTop :=
    tendsto_atTop_mono (fun t ↦ by show t ≤ 2 * (t + 1); omega) tendsto_id
  have := (hback.comp h2).norm
  rw [norm_zero] at this
  obtain ⟨t, ht⟩ := (this.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1 / 2))).exists
  have := hces φ hφ (t + 1) (by omega)
  simp only [Function.comp_apply] at ht
  push_cast at this ht
  linarith

/- ### The Schreier space -/

/-- Schreier sets as points of the Cantor space `ℕ → Bool`: every finite set `s` of indices where
`x` is `true` has at most `m` elements for every `m ∈ s` (that is, `#s ≤ min s`). -/
def schreier : Set (ℕ → Bool) :=
  {x | ∀ s : Finset ℕ, (∀ i ∈ s, x i = true) → ∀ m ∈ s, s.card ≤ m}

lemma isClosed_schreier : IsClosed schreier := by
  have : schreier = ⋂ s : Finset ℕ,
      {x : ℕ → Bool | (∀ i ∈ s, x i = true) → ∀ m ∈ s, s.card ≤ m} := by
    ext x; simp [schreier]
  rw [this]
  refine isClosed_iInter fun s ↦ isClosed_imp ?_ isClosed_const
  have : {x : ℕ → Bool | ∀ i ∈ s, x i = true} = ⋂ i ∈ s, (fun x : ℕ → Bool ↦ x i) ⁻¹' {true} := by
    ext x; simp
  rw [this]
  exact isOpen_biInter_finset fun i _ ↦ (isOpen_discrete _).preimage (continuous_apply i)

lemma indicator_mem_schreier (F : Finset ℕ) (hF : ∀ m ∈ F, F.card ≤ m) :
    (fun i ↦ decide (i ∈ F)) ∈ schreier := by
  intro s hs m hm
  have hsub : s ⊆ F := fun i hi ↦ by simpa using hs i hi
  exact (Finset.card_le_card hsub).trans (hF m (hsub hm))

lemma finite_of_mem_schreier {x : ℕ → Bool} (hx : x ∈ schreier) : {i | x i = true}.Finite := by
  by_contra hinf
  change Set.Infinite _ at hinf
  obtain ⟨a, ha⟩ := Set.Infinite.nonempty hinf
  obtain ⟨t, hts, htc⟩ := (hinf.sdiff (Set.finite_singleton a)).exists_subset_card_eq a
  have hat : a ∉ t := fun h ↦ (hts h).2 rfl
  have := hx (insert a t) (fun i hi ↦ ?_) a (Finset.mem_insert_self a t)
  · rw [Finset.card_insert_of_notMem hat, htc] at this; omega
  · rcases Finset.mem_insert.mp hi with rfl | hi
    · exact ha
    · exact (hts hi).1

lemma schreier_countable : schreier.Countable := by
  refine (Set.countable_range (fun F : Finset ℕ ↦ fun i ↦ decide (i ∈ F))).mono ?_
  intro x hx
  refine ⟨(finite_of_mem_schreier hx).toFinset, funext fun i ↦ ?_⟩
  cases h : x i <;> simp [h]

lemma schreier_infinite : schreier.Infinite := by
  refine Set.infinite_of_injective_forall_mem
    (f := fun n : ℕ ↦ fun i ↦ decide (i ∈ ({n + 1} : Finset ℕ)))
    (fun m n h ↦ ?_) (fun n ↦ indicator_mem_schreier _ (by simp))
  have := congrFun h (m + 1)
  simp at this
  omega

/- ### The countable compact set `E₀ ⊆ ℝ` and Schreier's sequence -/

/-- The embedding of the Cantor space into `ℝ` (ternary expansions with digits `0, 1`). -/
def ι : (ℕ → Bool) → ℝ := Cardinal.cantorFunction (1 / 3)

lemma continuous_ι : Continuous ι := by
  unfold ι Cardinal.cantorFunction
  refine continuous_tsum (u := fun n ↦ (1 / 3 : ℝ) ^ n) (fun n ↦ ?_)
    (summable_geometric_of_lt_one (by norm_num) (by norm_num)) (fun n x ↦ ?_)
  · exact (continuous_of_discreteTopology
      (f := fun b : Bool ↦ bif b then (1 / 3 : ℝ) ^ n else 0)).comp (continuous_apply n)
  · simp only [Cardinal.cantorFunctionAux]
    cases x n <;> simp

lemma injective_ι : Function.Injective ι :=
  Cardinal.cantorFunction_injective (by norm_num) (by norm_num)

/-- The countable compact set: the image of the Schreier space in `ℝ`. -/
def E₀ : Set ℝ := ι '' schreier

instance : CompactSpace schreier := isCompact_iff_compactSpace.mp isClosed_schreier.isCompact

/-- The Schreier space is homeomorphic to `E₀`. -/
def hom : schreier ≃ₜ E₀ :=
  (show Continuous (Equiv.Set.image ι schreier injective_ι) from
    (continuous_ι.comp continuous_subtype_val).subtype_mk _).homeoOfEquivCompactToT2

instance : CompactSpace E₀ := hom.compactSpace

/-- The coordinate functions on the Schreier space. -/
def coord (n : ℕ) : C(schreier, ℝ) :=
  ⟨fun x ↦ if x.1 n = true then 1 else 0,
    (continuous_of_discreteTopology (f := fun b : Bool ↦ if b = true then (1 : ℝ) else 0)).comp
      ((continuous_apply n).comp continuous_subtype_val)⟩

/-- Schreier's sequence on `E₀`. -/
def f (n : ℕ) : C(E₀, ℝ) := (coord n).comp ⟨hom.symm, hom.symm.continuous⟩

lemma f_apply (n : ℕ) (y : E₀) : f n y = if (hom.symm y).1 n = true then 1 else 0 := rfl

lemma norm_f_le (n : ℕ) : ‖f n‖ ≤ 1 := by
  rw [ContinuousMap.norm_le _ zero_le_one]
  intro y
  rw [f_apply]
  split_ifs <;> simp

/-- Cesàro means over `2t` terms of any subsequence have norm at least `1 / 2`. -/
lemma half_le_norm_cesaro (φ : ℕ → ℕ) (hφ : StrictMono φ) (t : ℕ) (ht : 1 ≤ t) :
    1 / 2 ≤ ‖((2 * t : ℕ) : ℝ)⁻¹ • ∑ i ∈ Finset.range (2 * t), f (φ i)‖ := by
  classical
  set F := (Finset.Ico t (2 * t)).image φ with hFdef
  have hcard : F.card = t := by
    rw [Finset.card_image_of_injective _ hφ.injective, Nat.card_Ico]; omega
  have hF : ∀ m ∈ F, F.card ≤ m := by
    intro m hm
    obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hm
    rw [hcard]; exact (Finset.mem_Ico.mp hi).1.trans (hφ.id_le i)
  set y : E₀ := hom ⟨_, indicator_mem_schreier F hF⟩ with hy
  refine le_trans ?_ (ContinuousMap.norm_coe_le_norm _ y)
  have hval : ∀ i, f (φ i) y = if φ i ∈ F then 1 else 0 := by
    intro i; simp [f_apply, hy]
  have hfil : (Finset.range (2 * t)).filter (fun i ↦ φ i ∈ F) = Finset.Ico t (2 * t) := by
    ext i
    simp only [Finset.mem_filter, Finset.mem_range, Finset.mem_Ico, hFdef,
      hφ.injective.mem_finset_image]
    omega
  have h2t : 2 * t - t = t := by omega
  simp only [ContinuousMap.smul_apply, ContinuousMap.coe_sum, Finset.sum_apply, smul_eq_mul, hval,
    Finset.sum_boole, hfil, Nat.card_Ico, h2t, Real.norm_eq_abs]
  have ht' : (t : ℝ) ≠ 0 := by positivity
  rw [abs_of_nonneg (by positivity)]
  push_cast
  field_simp
  norm_num

/-- Block starts: `a 0 = 0`, `a (j + 1) = a j + r * (ψ (a j) + 1)`. -/
def blockStart (ψ : ℕ → ℕ) (r : ℕ) : ℕ → ℕ
  | 0 => 0
  | j + 1 => blockStart ψ r j + r * (ψ (blockStart ψ r j) + 1)

lemma blockStart_mono (ψ : ℕ → ℕ) (r : ℕ) : Monotone (blockStart ψ r) :=
  monotone_nat_of_le_succ fun _ ↦ Nat.le_add_right _ _

/-- Every subsequence of Schreier's sequence has convex combinations of arbitrarily small norm
(two-level averages over blocks of rapidly increasing length). -/
lemma exists_small_convex (ψ : ℕ → ℕ) (hψ : StrictMono ψ) (ε : ℝ) (hε : 0 < ε) :
    ∃ G ∈ convexHull ℝ (Set.range (f ∘ ψ)), ‖G‖ ≤ ε := by
  classical
  set r : ℕ := ⌈2 / ε⌉₊ + 1 with hr
  have hr1 : 1 ≤ r := by omega
  have hrpos : (0 : ℝ) < r := by exact_mod_cast hr1
  have hrε : 2 / (r : ℝ) ≤ ε := by
    rw [div_le_iff₀ hrpos]
    have := Nat.le_ceil (2 / ε)
    have h' : (⌈2 / ε⌉₊ : ℝ) + 1 = r := by rw [hr]; push_cast; ring
    rw [div_le_iff₀ hε] at this
    nlinarith
  set a := blockStart ψ r with ha
  set L : ℕ → ℕ := fun j ↦ r * (ψ (a j) + 1) with hL
  have haL : ∀ j, a (j + 1) = a j + L j := fun j ↦ rfl
  have hLpos : ∀ j, (0 : ℝ) < L j := fun j ↦ by
    have : 0 < L j := Nat.mul_pos hr1 (Nat.succ_pos _)
    exact_mod_cast this
  have hcardB : ∀ j, (Finset.Ico (a j) (a (j + 1))).card = L j := fun j ↦ by
    rw [Nat.card_Ico, haL]; omega
  set A : ℕ → C(E₀, ℝ) := fun j ↦
    ∑ i ∈ Finset.Ico (a j) (a (j + 1)), ((L j : ℝ)⁻¹) • f (ψ i) with hA
  set G : C(E₀, ℝ) := ∑ j ∈ Finset.range r, ((r : ℝ)⁻¹) • A j with hG
  refine ⟨G, ?_, ?_⟩
  · -- `G` is a convex combination
    have hAmem : ∀ j, A j ∈ convexHull ℝ (Set.range (f ∘ ψ)) := fun j ↦ by
      refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ (inv_pos.mpr (hLpos j)).le) ?_
        (fun i _ ↦ subset_convexHull ℝ _ ⟨i, rfl⟩)
      rw [Finset.sum_const, hcardB, nsmul_eq_mul]
      exact mul_inv_cancel₀ (hLpos j).ne'
    refine (convex_convexHull ℝ _).sum_mem (fun _ _ ↦ (inv_pos.mpr hrpos).le) ?_
      (fun j _ ↦ hAmem j)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    exact mul_inv_cancel₀ hrpos.ne'
  · refine le_trans ?_ hrε
    rw [ContinuousMap.norm_le _ (by positivity)]
    intro y
    set x := (hom.symm y).1 with hxdef
    have hx : x ∈ schreier := (hom.symm y).2
    -- the count of `true` coordinates in block `j`
    set c : ℕ → ℕ := fun j ↦
      ((Finset.Ico (a j) (a (j + 1))).filter fun i ↦ x (ψ i) = true).card with hc
    set term : ℕ → ℝ := fun j ↦ (r : ℝ)⁻¹ * ((L j : ℝ)⁻¹ * c j) with hterm
    have hGy : G y = ∑ j ∈ Finset.range r, term j := by
      simp only [hG, hA, hterm, hc, ContinuousMap.coe_sum, Finset.sum_apply,
        ContinuousMap.smul_apply, smul_eq_mul, f_apply, ← hxdef]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Finset.mul_sum, Finset.sum_boole]
    have hterm0 : ∀ j, 0 ≤ term j := fun j ↦ by positivity
    have hcle : ∀ j, c j ≤ L j := fun j ↦ (hcardB j) ▸ Finset.card_filter_le _ _
    have hterm1 : ∀ j, term j ≤ (r : ℝ)⁻¹ := fun j ↦ by
      have : (L j : ℝ)⁻¹ * c j ≤ 1 := by
        rw [inv_mul_le_one₀ (hLpos j)]; exact_mod_cast hcle j
      calc term j ≤ (r : ℝ)⁻¹ * 1 :=
            mul_le_mul_of_nonneg_left this (inv_pos.mpr hrpos).le
        _ = _ := mul_one _
    -- the key estimate: after a block with a `true` coordinate, later blocks are small
    have hlate : ∀ j j', j < j' → c j ≠ 0 → term j' ≤ ((r : ℝ)⁻¹) ^ 2 := by
      intro j j' hjj' hcj
      obtain ⟨i0, hi0⟩ := Finset.card_pos.mp (Nat.pos_of_ne_zero hcj)
      rw [Finset.mem_filter, Finset.mem_Ico] at hi0
      have hi0lt : i0 < a j' := lt_of_lt_of_le hi0.1.2 (blockStart_mono ψ r (by omega))
      have hcj' : c j' ≤ ψ i0 := by
        set S := ((Finset.Ico (a j') (a (j' + 1))).filter fun i ↦ x (ψ i) = true).image ψ
        have hS := hx (insert (ψ i0) S) (fun i hi ↦ ?_) (ψ i0) (Finset.mem_insert_self _ _)
        · have h1 : S.card = c j' := Finset.card_image_of_injective _ hψ.injective
          have h2 := Finset.card_le_card (Finset.subset_insert (ψ i0) S)
          omega
        · rcases Finset.mem_insert.mp hi with rfl | hi
          · exact hi0.2
          · obtain ⟨k, hk, rfl⟩ := Finset.mem_image.mp hi
            exact (Finset.mem_filter.mp hk).2
      have hP : c j' ≤ ψ (a j') := hcj'.trans (hψ hi0lt).le
      have hPr : (c j' : ℝ) ≤ ψ (a j') := by exact_mod_cast hP
      have hL' : (L j' : ℝ) = r * (ψ (a j') + 1) := by simp [hL]
      calc term j' = (r : ℝ)⁻¹ * ((c j' : ℝ) / (r * (ψ (a j') + 1))) := by
            simp only [hterm, hL']; ring
        _ ≤ (r : ℝ)⁻¹ * (r : ℝ)⁻¹ := by
            refine mul_le_mul_of_nonneg_left ?_ (inv_pos.mpr hrpos).le
            rw [div_le_iff₀ (by positivity)]
            have : (0 : ℝ) ≤ ψ (a j') := by positivity
            field_simp
            nlinarith
        _ = ((r : ℝ)⁻¹) ^ 2 := (sq _).symm
    have hsum := Finset.sum_le_add_sum_of_pairwise (Finset.range r) term (fun _ ↦ ((r : ℝ)⁻¹) ^ 2)
      (inv_pos.mpr hrpos).le (fun j _ ↦ hterm1 j) (fun _ _ ↦ by positivity) (by
        intro j _ j' _ hne
        have aux : ∀ j j', j < j' → term j ≤ ((r : ℝ)⁻¹) ^ 2 ∨ term j' ≤ ((r : ℝ)⁻¹) ^ 2 := by
          intro j j' hlt
          by_cases hcj : c j = 0
          · left; simp [hterm, hcj]
          · right; exact hlate j j' hlt hcj
        rcases lt_or_gt_of_ne hne with h | h
        · exact aux j j' h
        · exact (aux j' j h).symm)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
    rw [Real.norm_eq_abs, hGy, abs_of_nonneg (Finset.sum_nonneg fun j _ ↦ hterm0 j)]
    calc ∑ j ∈ Finset.range r, term j ≤ (r : ℝ)⁻¹ + r * ((r : ℝ)⁻¹) ^ 2 := hsum
      _ = 2 / r := by field_simp; ring

/-- **Scottish Book Problem 48**: negative answer. -/
theorem scottish_book_48 :
    ¬ ∀ E : Set ℝ, E.Countable → IsClosed E → Bornology.IsBounded E → E.Infinite →
      Nonempty (C(E, ℝ) ≃L[ℝ] C(OnePoint ℕ, ℝ)) := by
  intro h
  have hK : IsCompact E₀ := isClosed_schreier.isCompact.image continuous_ι
  exact not_nonempty_equiv f exists_small_convex half_le_norm_cesaro norm_f_le
    (h E₀ (schreier_countable.image ι) hK.isClosed hK.isBounded
      (schreier_infinite.image injective_ι.injOn))

/-- The statement proved here is literally the one recorded in the repository. -/
example : type_of% @scottish_book_48 = type_of% @_root_.ScottishBook48.scottish_book_48 := rfl

end

end Funktor.ScottishBook48
