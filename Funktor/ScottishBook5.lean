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
import FormalConjectures.ScottishBook.«5»
import FormalConjecturesForMathlib.Data.Set.DensityLacunary
import Funktor.P5.Bounded

/-!
# Scottish Book Problem 5: Mazur's theorem on all sequences, and the bounded case

Proof of `ScottishBook5.scottish_book_5.variants.all_sequences`: no matrix method is equivalent to
asymptotic convergence on all sequences. Plan: sequences supported on a sparse set (`k j ≥ 2 ^ j`)
are asymptotically convergent to `0`; hence every row of an equivalent matrix is finitely supported;
if the supports are bounded, a sequence `(-1)ⁿ` beyond the bound is summed to `0` but is not
asymptotically convergent; otherwise a gliding hump on a sparse set gives a sequence asymptotically
convergent to `0` that the method does not sum to `0`.

The theorem for all sequences is `Funktor.SB5.all_sequences`.

`Funktor.SB5.bounded` proves the main statement `ScottishBook5.scottish_book_5`: on bounded
sequences, the matrix method `Funktor.SB5.mat` of `Funktor.P5.Bounded` is equivalent to asymptotic
convergence. This is our own construction; the positive answer is credited to Khan and Orhan
(2007) by Filipów–Tryba (2019) and Leonetti, while their paper was not read here. The same method
is permanent (`Funktor.SB5.permanent`), which refutes Mazur's addendum (2)
(`Funktor.SB5.addendum_two_false`).
-/

open ScottishBook5 Filter Topology

namespace Funktor.SB5

lemma hasDensityOne_compl_range (k : ℕ → ℕ) (hk : ∀ j, 2 ^ j ≤ k j) :
    HasDensityOne (Set.range k)ᶜ :=
  (hasDensityOne_iff _).2 (Nat.hasDensity_one_compl_range_of_pow_le one_lt_two hk)

lemma asymp_zero_of_support (k : ℕ → ℕ) (hk : ∀ j, 2 ^ j ≤ k j) (x : ℕ → ℝ)
    (hx : ∀ n, n ∉ Set.range k → x n = 0) : AsymptoticallyConverges x 0 := by
  refine ⟨(Set.range k)ᶜ, hasDensityOne_compl_range k hk, ?_⟩
  refine tendsto_const_nhds.congr' ?_
  have : ∀ᶠ n in atTop ⊓ 𝓟 (Set.range k)ᶜ, n ∈ (Set.range k)ᶜ :=
    (inf_le_right : atTop ⊓ 𝓟 (Set.range k)ᶜ ≤ _) (mem_principal_self _)
  filter_upwards [this] with n hn
  exact (hx n hn).symm

/-- A set of density one is unbounded. -/
lemma exists_gt_of_hasDensityOne {S : Set ℕ} (hS : HasDensityOne S) (B : ℕ) : ∃ n ∈ S, B < n :=
  Nat.exists_gt_of_hasDensity ((hasDensityOne_iff S).1 hS) one_ne_zero B

/-- An unbounded set contains a sparse sequence. -/
lemma exists_sparse_in {T : Set ℕ} (hT : ∀ B, ∃ n ∈ T, B < n) :
    ∃ k : ℕ → ℕ, (∀ j, 2 ^ j ≤ k j) ∧ ∀ j, k j ∈ T := by
  choose f hfT hfB using hT
  exact ⟨fun j ↦ f (2 ^ j), fun j ↦ (hfB _).le, fun j ↦ hfT _⟩

/-- Every row of a matrix equivalent to asymptotic convergence is finitely supported. -/
lemma row_finite (A : ℕ → ℕ → ℝ) (hA : ∀ x L, MatrixSums A x L ↔ AsymptoticallyConverges x L)
    (i : ℕ) : {k | A i k ≠ 0}.Finite := by
  by_contra hinf
  obtain ⟨k, hk, hkT⟩ := exists_sparse_in (fun B ↦ (Set.Infinite.exists_gt hinf B))
  classical
  set x : ℕ → ℝ := fun n ↦ if n ∈ Set.range k then (A i n)⁻¹ else 0 with hx
  have hasym : AsymptoticallyConverges x 0 :=
    asymp_zero_of_support k hk x (fun n hn ↦ by simp only [hx, hn, if_false])
  have hsum := ((hA x 0).2 hasym).1 i
  have ht := hsum.tendsto_cofinite_zero
  have hev := ht.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_cofinite] at hev
  apply (Set.infinite_of_not_bddAbove (s := Set.range k) ?_) (hev.subset ?_)
  · rintro ⟨B, hB⟩
    have h1 : 2 ^ (B + 1) ≤ B := (hk (B + 1)).trans (hB ⟨B + 1, rfl⟩)
    have h2 : B < 2 ^ (B + 1) :=
      (Nat.lt_two_pow_self).trans (Nat.pow_lt_pow_right (by norm_num) (by omega))
    omega
  · rintro _ ⟨j, rfl⟩
    have hne : A i (k j) ≠ 0 := hkT j
    simp only [Set.mem_ofPred_eq, dist_zero_right, hx, Set.mem_range_self,
      if_true, mul_inv_cancel₀ hne, norm_one]
    norm_num

/-- If all rows are supported below a common bound, the matrix sums `(-1)ⁿ` (cut off below the
bound) to `0`, although this sequence is not asymptotically convergent. -/
lemma not_bounded_support (A : ℕ → ℕ → ℝ)
    (hA : ∀ x L, MatrixSums A x L ↔ AsymptoticallyConverges x L) (B : ℕ)
    (hB : ∀ i k, A i k ≠ 0 → k ≤ B) : False := by
  set y : ℕ → ℝ := fun n ↦ if n ≤ B then 0 else (-1) ^ n with hy
  have hzero : ∀ i k, A i k * y k = 0 := by
    intro i k
    by_cases h : A i k = 0
    · simp [h]
    · simp [hy, hB i k h]
  have hms : MatrixSums A y 0 := by
    refine ⟨fun i ↦ ?_, ?_⟩
    · simp only [hzero]; exact summable_zero
    · simp only [hzero, tsum_zero]; exact tendsto_const_nhds
  obtain ⟨S, hS, hlim⟩ := (hA y 0).1 hms
  have hev := hlim.eventually (Metric.ball_mem_nhds (0 : ℝ) (by norm_num : (0 : ℝ) < 1 / 2))
  rw [Filter.eventually_inf_principal, Filter.eventually_atTop] at hev
  obtain ⟨N, hN⟩ := hev
  obtain ⟨n, hnS, hn⟩ := exists_gt_of_hasDensityOne hS (max N B)
  have := hN n (by omega) hnS
  simp only [dist_zero_right, hy, show ¬ n ≤ B by omega, if_false, norm_pow,
    norm_neg, norm_one, one_pow] at this
  norm_num at this

/-- A bound for the support of row `i` of a row-finite matrix. -/
noncomputable def rowBound (A : ℕ → ℕ → ℝ) (hfin : ∀ i, {k | A i k ≠ 0}.Finite) (i : ℕ) : ℕ :=
  (hfin i).toFinset.sup id

lemma le_rowBound (A : ℕ → ℕ → ℝ) (hfin : ∀ i, {k | A i k ≠ 0}.Finite) {i k : ℕ}
    (h : A i k ≠ 0) : k ≤ rowBound A hfin i :=
  Finset.le_sup (f := id) ((hfin i).mem_toFinset.2 h)

/-- The values of the gliding hump: `x (k j) = humpVal j`, chosen so that row `i j` sums to `1`. -/
noncomputable def humpVal (A : ℕ → ℕ → ℝ) (i k : ℕ → ℕ) (j : ℕ) : ℝ :=
  (1 - ∑ j' : Fin j, A (i j) (k j') * humpVal A i k j') / A (i j) (k j)
termination_by j
decreasing_by exact j'.isLt

lemma humpVal_spec (A : ℕ → ℕ → ℝ) (i k : ℕ → ℕ) (j : ℕ) (h : A (i j) (k j) ≠ 0) :
    ∑ j' ∈ Finset.range (j + 1), A (i j) (k j') * humpVal A i k j' = 1 := by
  rw [Finset.sum_range_succ,
    ← Fin.sum_univ_eq_sum_range (fun j' ↦ A (i j) (k j') * humpVal A i k j')]
  have e : humpVal A i k j =
      (1 - ∑ j' : Fin j, A (i j) (k j') * humpVal A i k j') / A (i j) (k j) := by
    rw [humpVal]
  rw [e]
  field_simp
  ring

/-- The gliding hump: with finite rows whose supports are not bounded together, some sequence
supported on a sparse set (hence asymptotically convergent to `0`) is not summed to `0`. -/
lemma hump (A : ℕ → ℕ → ℝ) (hA : ∀ x L, MatrixSums A x L ↔ AsymptoticallyConverges x L)
    (hfin : ∀ i, {k | A i k ≠ 0}.Finite) (hunb : ∀ B, ∃ i k, A i k ≠ 0 ∧ B < k) : False := by
  choose ci ck hc hlt using hunb
  set R := rowBound A hfin with hRdef
  let bnd : ℕ → ℕ := fun j ↦ Nat.rec 1 (fun j b ↦ max b (R (ci b)) + 2 ^ (j + 1)) j
  have hbnd0 : bnd 0 = 1 := rfl
  have hbnd_succ : ∀ j, bnd (j + 1) = max (bnd j) (R (ci (bnd j))) + 2 ^ (j + 1) := fun j ↦ rfl
  set i : ℕ → ℕ := fun j ↦ ci (bnd j) with hi
  set k : ℕ → ℕ := fun j ↦ ck (bnd j) with hk
  have hne : ∀ j, A (i j) (k j) ≠ 0 := fun j ↦ hc _
  have hk_gt : ∀ j, bnd j < k j := fun j ↦ hlt _
  have hpow : ∀ j, 2 ^ j ≤ bnd j := by
    intro j; cases j with
    | zero => simp [hbnd0]
    | succ j => rw [hbnd_succ]; omega
  have hmono : Monotone bnd := monotone_nat_of_le_succ (fun j ↦ by
    rw [hbnd_succ]; exact (le_max_left _ _).trans (Nat.le_add_right _ _))
  have hR : ∀ j, R (i j) < bnd (j + 1) := fun j ↦ by
    show R (ci (bnd j)) < bnd (j + 1)
    rw [hbnd_succ]
    have h1 := le_max_right (bnd j) (R (ci (bnd j)))
    have h2 : 1 ≤ 2 ^ (j + 1) := Nat.one_le_two_pow
    omega
  have hkR : ∀ j, k j ≤ R (i j) := fun j ↦ le_rowBound A hfin (hne j)
  have hP4 : ∀ j j', j < j' → A (i j) (k j') = 0 := by
    intro j j' hjj
    by_contra h
    have h1 : k j' ≤ R (i j) := le_rowBound A hfin h
    have h2 := hk_gt j'
    have h3 := hmono (show j + 1 ≤ j' from hjj)
    have h4 := hR j
    omega
  have hk2 : ∀ j, 2 ^ j ≤ k j := fun j ↦ (hpow j).trans (hk_gt j).le
  have hkmono : StrictMono k := strictMono_nat_of_lt_succ fun j ↦
    (hkR j).trans_lt ((hR j).trans (hk_gt (j + 1)))
  -- the sequence
  classical
  let x : ℕ → ℝ := fun n ↦ if h : ∃ j, k j = n then humpVal A i k (Nat.find h) else 0
  have hxk : ∀ j, x (k j) = humpVal A i k j := by
    intro j
    have h : ∃ j', k j' = k j := ⟨j, rfl⟩
    simp only [x, dif_pos h]
    congr 1
    exact hkmono.injective (Nat.find_spec h)
  have hx0 : ∀ n, n ∉ Set.range k → x n = 0 := by
    intro n hn
    have h : ¬ ∃ j, k j = n := fun ⟨j, hj⟩ ↦ hn ⟨j, hj⟩
    simp only [x, dif_neg h]
  -- row `i j` of `A x` equals `1`
  have hrow : ∀ j, ∑' n, A (i j) n * x n = 1 := by
    intro j
    have hsupp : ∀ n ∉ (Finset.range (j + 1)).image k, A (i j) n * x n = 0 := by
      intro n hn
      by_cases hr : n ∈ Set.range k
      · obtain ⟨j', rfl⟩ := hr
        have : j < j' := by
          by_contra hle
          exact hn (Finset.mem_image.2 ⟨j', Finset.mem_range.2 (by omega), rfl⟩)
        simp [hP4 j j' this]
      · simp [hx0 n hr]
    rw [tsum_eq_sum hsupp, Finset.sum_image (fun a _ b _ h ↦ hkmono.injective h)]
    simp only [hxk]
    exact humpVal_spec A i k j (hne j)
  -- `i` is injective, hence tends to infinity
  have hiinj : Function.Injective i := by
    intro j j' h
    by_contra hjj
    rcases lt_or_gt_of_ne hjj with hlt' | hlt'
    · exact hne j' (by rw [← h]; exact hP4 j j' hlt')
    · exact hne j (by rw [h]; exact hP4 j' j hlt')
  have hitend : Tendsto i atTop atTop := by
    rw [← Nat.cofinite_eq_atTop]; exact hiinj.tendsto_cofinite
  -- contradiction
  have hasym : AsymptoticallyConverges x 0 := asymp_zero_of_support k hk2 x hx0
  have hlim := ((hA x 0).2 hasym).2.comp hitend
  have hconst : Tendsto (fun j ↦ ∑' n, A (i j) n * x n) atTop (𝓝 1) := by
    simp only [hrow]; exact tendsto_const_nhds
  have := tendsto_nhds_unique hlim hconst
  norm_num at this


/-- **Mazur's theorem** (statement of Problem 5): on the domain of all sequences, no matrix method
is equivalent to asymptotic convergence. -/
theorem all_sequences : type_of% scottish_book_5.variants.all_sequences := by
  rintro ⟨A, hA⟩
  by_cases hb : ∃ B, ∀ i k, A i k ≠ 0 → k ≤ B
  · obtain ⟨B, hB⟩ := hb
    exact not_bounded_support A hA B hB
  · push Not at hb
    exact hump A hA (row_finite A hA) hb

/-- **Problem 5, bounded sequences**: there is a matrix method that sums a bounded sequence to `L`
exactly when it is asymptotically convergent to `L`. -/
theorem bounded : type_of% scottish_book_5 :=
  ⟨mat, fun _ hx L ↦ matrixSums_mat_iff hx L⟩

lemma cesaroDev_of_tendsto {x : ℕ → ℝ} {L : ℝ} (h : Tendsto x atTop (𝓝 L)) :
    Tendsto (cesaroDev x L) atTop (𝓝 0) := by
  have h0 : Tendsto (fun k ↦ |x k - L|) atTop (𝓝 0) := by
    have := (continuous_abs.tendsto 0).comp ((tendsto_sub_nhds_zero_iff).2 h)
    simpa [Function.comp_def] using this
  refine h0.cesaro.congr fun n ↦ ?_
  simp [cesaroDev, div_eq_inv_mul]

/-- The method `mat` is permanent: it sums every convergent sequence to its limit. -/
lemma matrixSums_mat_of_tendsto {x : ℕ → ℝ} {L : ℝ} (h : Tendsto x atTop (𝓝 L)) :
    MatrixSums mat x L :=
  ⟨summable_mat x, rows_of_cesaroDev (cesaroDev_of_tendsto h)⟩

/-- The positive answer holds with a permanent method. -/
theorem permanent : type_of% scottish_book_5.variants.permanent :=
  ⟨mat, fun _ _ hx ↦ matrixSums_mat_of_tendsto hx, fun _ hx L ↦ matrixSums_mat_iff hx L⟩

/-- Mazur's addendum (2) is false: the permanent method `mat` satisfies its hypotheses, while the
indicator of a sparse subset of any set `S` of density one is summed by `mat` and does not
converge along `S`. -/
theorem addendum_two_false : type_of% scottish_book_5.variants.addendum_two_false := by
  intro h
  obtain ⟨S, hS, hconv⟩ := h mat (fun _ _ hx ↦ matrixSums_mat_of_tendsto hx)
    (fun _ hx L hsum ↦ (matrixSums_mat_iff hx L).1 hsum)
  have hinf : S.Infinite := Nat.infinite_of_hasDensity_pos ((hasDensityOne_iff S).1 hS) one_ne_zero
  set s : ℕ → ℕ := Nat.nth (· ∈ S) with hs
  have hmono : StrictMono s := Nat.nth_strictMono hinf
  have hmem : ∀ n, s n ∈ S := fun n ↦ Nat.nth_mem_of_infinite hinf n
  set k : ℕ → ℕ := fun j ↦ s (4 ^ j) with hk
  have hk2 : ∀ j, 2 ^ j ≤ k j := fun j ↦
    (Nat.pow_le_pow_left (by norm_num) j).trans (hmono.id_le _)
  set x : ℕ → ℝ := Set.indicator (Set.range k) 1 with hx
  have hxb : BddAbove (Set.range fun n ↦ |x n|) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨n, rfl⟩
    by_cases hn : n ∈ Set.range k <;> simp [hx, hn]
  have hasym : AsymptoticallyConverges x 0 :=
    asymp_zero_of_support k hk2 x fun n hn ↦ by simp [hx, hn]
  obtain ⟨L', hL'⟩ := hconv x hxb 0 ((matrixSums_mat_iff hxb 0).2 hasym)
  -- two sequences in `S` tending to infinity, with `x = 1` and `x = 0` on them
  have hto : ∀ f : ℕ → ℕ, StrictMono f → Tendsto (fun j ↦ s (f j)) atTop (atTop ⊓ 𝓟 S) :=
    fun f hf ↦ tendsto_inf.2 ⟨(hmono.comp hf).tendsto_atTop,
      tendsto_principal.2 (Eventually.of_forall fun j ↦ hmem _)⟩
  have h1 : L' = 1 := by
    have := hL'.comp (hto (fun j ↦ 4 ^ j) (pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 4)))
    refine tendsto_nhds_unique this (tendsto_const_nhds.congr fun j ↦ ?_)
    simp [hx, hk]
  have h0 : L' = 0 := by
    have := hL'.comp (hto (fun j ↦ 2 * 4 ^ j)
      ((pow_right_strictMono₀ (by norm_num : (1 : ℕ) < 4)).const_mul (by norm_num)))
    refine tendsto_nhds_unique this (tendsto_const_nhds.congr fun j ↦ ?_)
    have : s (2 * 4 ^ j) ∉ Set.range k := by
      rintro ⟨i, hi⟩
      have := hmono.injective hi
      have e1 : (4 : ℕ) ^ i = 2 ^ (2 * i) := by rw [pow_mul]; norm_num
      have e2 : 2 * (4 : ℕ) ^ j = 2 ^ (2 * j + 1) := by rw [pow_succ, pow_mul]; norm_num; ring
      have h2 : (2 : ℕ) ^ (2 * i) = 2 ^ (2 * j + 1) := by rw [← e1, ← e2]; exact this
      have := Nat.pow_right_injective (le_refl 2) h2
      omega
    simp [hx, this]
  rw [h0] at h1
  exact zero_ne_one h1

end Funktor.SB5
