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

public import Mathlib.Topology.Compactification.OnePoint.Basic
public import Mathlib.Topology.ContinuousMap.Compact

/-!
# Cesàro-summable subsequences in `c = C(ℕ ∪ {∞}, ℝ)`

A bounded sequence in `C(OnePoint ℕ, ℝ)` (the space `c` of convergent sequences) that converges
pointwise to `0` has a subsequence whose Cesàro means converge to `0` in norm (gliding hump).
This is the weak Banach–Saks property of `c` (the space `c` does not have the Banach–Saks
property itself).

## Main results

* `Finset.sum_le_add_sum_of_pairwise`: if all terms are `≤ B` and of any two distinct terms one is
  within its tolerance, the sum is at most `B` plus the sum of tolerances.
* `Nat.exists_strictMono_forall_rel_succ`: recursive extraction of a strictly increasing sequence.
* `ContinuousMap.finite_setOf_lt_abs_sub_infty`: a continuous function on `ℕ ∪ {∞}` is `ε`-close to
  its value at `∞` outside a finite set.
* `tendsto_natCast_inv_smul_zero_of_norm_le`: a bounded sequence divided by `k` tends to `0`, and
  `StrictMono.sum_range_one_half_pow_le_two`: geometric sums along a subsequence are at most `2`.
* `ContinuousMap.exists_lt_abs_le_of_tendsto`: choice of the next index of a pointwise null
  sequence, and `ContinuousMap.exists_lt_abs_le_of_far_from_infty`: one step of the gliding hump
  (the next index is small where the earlier functions are far from their values at `∞`).
* `ContinuousMap.abs_le_two_mul_or_of_gliding_hump`,
  `ContinuousMap.norm_sum_le_of_gliding_hump`: the gliding hump estimate for finite sums.
* `ContinuousMap.exists_strictMono_cesaro_tendsto_zero`: the weak Banach–Saks property of `c`.

Used in the proof of Scottish Book Problem 48 (`Funktor/ScottishBook48.lean`).
-/

@[expose] public section

open Filter Topology OnePoint


/- ### A summation lemma -/

/-- If every term is at most `B ≥ 0` and of any two distinct terms one is within its tolerance
`b i ≥ 0`, then the sum is at most `B` plus the sum of the tolerances. -/
theorem Finset.sum_le_add_sum_of_pairwise {κ : Type*} (s : Finset κ) (a b : κ → ℝ) {B : ℝ}
    (hB : 0 ≤ B) (ha : ∀ i ∈ s, a i ≤ B) (hb : ∀ i ∈ s, 0 ≤ b i)
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → a i ≤ b i ∨ a j ≤ b j) :
    ∑ i ∈ s, a i ≤ B + ∑ i ∈ s, b i := by
  classical
  have ht : (s.filter fun i ↦ b i < a i).card ≤ 1 := by
    rw [Finset.card_le_one]
    intro i hi j hj
    simp only [Finset.mem_filter] at hi hj
    by_contra hij
    rcases hp i hi.1 j hj.1 hij with h | h <;> linarith [hi.2, hj.2]
  rw [← Finset.sum_filter_add_sum_filter_not s (fun i ↦ b i < a i)]
  have h1 : ∑ i ∈ s.filter (fun i ↦ b i < a i), a i ≤ B := by
    refine (Finset.sum_le_card_nsmul _ _ B fun i hi ↦ ha i (Finset.mem_filter.mp hi).1).trans ?_
    calc (s.filter fun i ↦ b i < a i).card • B ≤ 1 • B := nsmul_le_nsmul_left hB ht
      _ = B := one_smul _ _
  have h2 : ∑ i ∈ s.filter (fun i ↦ ¬ b i < a i), a i ≤ ∑ i ∈ s, b i := by
    calc ∑ i ∈ s.filter (fun i ↦ ¬ b i < a i), a i
        ≤ ∑ i ∈ s.filter (fun i ↦ ¬ b i < a i), b i :=
          Finset.sum_le_sum fun i hi ↦ not_lt.mp (Finset.mem_filter.mp hi).2
      _ ≤ ∑ i ∈ s, b i :=
          Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
            fun i hi _ ↦ hb i hi
  linarith

/- ### Recursive extraction -/

/-- If every `a` has some `n > a` with `Q a n`, then there is a strictly increasing sequence `ψ`
with `Q (ψ j) (ψ (j + 1))` for every `j`. -/
theorem Nat.exists_strictMono_forall_rel_succ {Q : ℕ → ℕ → Prop} (h : ∀ a, ∃ n, a < n ∧ Q a n) :
    ∃ ψ : ℕ → ℕ, StrictMono ψ ∧ ∀ j, Q (ψ j) (ψ (j + 1)) := by
  choose next hnext using h
  refine ⟨fun j ↦ next^[j] 0, strictMono_nat_of_lt_succ fun j ↦ ?_, fun j ↦ ?_⟩
  · simp only [Function.iterate_succ_apply']; exact (hnext _).1
  · simp only [Function.iterate_succ_apply']; exact (hnext _).2

/- ### Bounded sequences divided by `k` and geometric sums along subsequences -/

/-- A bounded sequence in a real normed space, with its `k`-th term divided by `k`, tends to `0`. -/
theorem tendsto_natCast_inv_smul_zero_of_norm_le {E : Type*} [SeminormedAddCommGroup E]
    [NormedSpace ℝ E] {u : ℕ → E} {C : ℝ} (h : ∀ k, ‖u k‖ ≤ C) :
    Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • u k) atTop (𝓝 0) :=
  (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop).zero_smul_isBoundedUnder_le
    ⟨C, eventually_map.mpr (Eventually.of_forall h)⟩

/-- Along a strictly increasing sequence of exponents `ψ`, the partial sums of `(1 / 2) ^ ψ i` are
at most `2`. -/
theorem StrictMono.sum_range_one_half_pow_le_two {ψ : ℕ → ℕ} (hψ : StrictMono ψ) (k : ℕ) :
    ∑ i ∈ Finset.range k, (1 / 2 : ℝ) ^ ψ i ≤ 2 :=
  (Finset.sum_le_sum fun i _ ↦ pow_le_pow_of_le_one (by norm_num) (by norm_num)
    (hψ.id_le i)).trans (sum_geometric_two_le k)

/- ### The space `c`: weakly null sequences have Cesàro-summable subsequences -/

/-- A continuous function on `ℕ ∪ {∞}` is within `ε` of its value at `∞` outside a finite set. -/
theorem ContinuousMap.finite_setOf_lt_abs_sub_infty (g : C(OnePoint ℕ, ℝ)) {ε : ℝ} (hε : 0 < ε) :
    {p : ℕ | ε < |g p - g ∞|}.Finite := by
  have ht : Tendsto (fun p : ℕ ↦ g p) cofinite (𝓝 (g ∞)) := by
    have := (g.continuous.tendsto ∞).comp OnePoint.tendsto_coe_infty
    rwa [Filter.coclosedCompact_eq_cocompact, Filter.cocompact_eq_cofinite] at this
  have := Filter.eventually_cofinite.mp (Metric.tendsto_nhds.mp ht ε hε)
  refine this.subset fun p hp ↦ ?_
  simp only [Set.mem_ofPred_eq, Real.dist_eq, not_lt] at hp ⊢
  linarith

/-- **Choice of the next index.** If a sequence in `C(ℕ ∪ {∞}, ℝ)` converges pointwise to `0`,
then for every finite set `s ⊆ ℕ`, every `ε > 0` and every `a` there is an index `n > a` at which
the function is `ε`-small at `∞` and on `s`. -/
theorem ContinuousMap.exists_lt_abs_le_of_tendsto (g : ℕ → C(OnePoint ℕ, ℝ))
    (hg : ∀ p, Tendsto (fun n ↦ g n p) atTop (𝓝 0)) {s : Set ℕ} (hs : s.Finite) {ε : ℝ}
    (hε : 0 < ε) (a : ℕ) : ∃ n, a < n ∧ |g n ∞| ≤ ε ∧ ∀ p ∈ s, |g n p| ≤ ε := by
  have hsmall : ∀ y, ∀ᶠ n in atTop, |g n y| ≤ ε := fun y ↦ by
    filter_upwards [Metric.tendsto_nhds.mp (hg y) _ hε] with n hn
    rw [Real.dist_0_eq_abs] at hn; exact hn.le
  have h2 : ∀ᶠ n in atTop, ∀ p ∈ s, |g n p| ≤ ε :=
    hs.eventually_all.mpr fun p _ ↦ hsmall p
  obtain ⟨n, ⟨hn1, hn2⟩, hn3⟩ := (((hsmall ∞).and h2).and (eventually_gt_atTop a)).exists
  exact ⟨n, hn3, hn1, hn2⟩

/-- **One step of the gliding hump.** If a sequence in `C(ℕ ∪ {∞}, ℝ)` converges pointwise to
`0` and all tolerances `ε m` are positive, then for every `a` there is an index `n > a` such that
`g n` is `ε a`-small at `∞` and at every point where some `g m`, `m ≤ a`, is more than `ε m` away
from its value at `∞`. -/
theorem ContinuousMap.exists_lt_abs_le_of_far_from_infty (g : ℕ → C(OnePoint ℕ, ℝ))
    (hg : ∀ p, Tendsto (fun n ↦ g n p) atTop (𝓝 0)) {ε : ℕ → ℝ} (hε : ∀ m, 0 < ε m) (a : ℕ) :
    ∃ n, a < n ∧ |g n ∞| ≤ ε a ∧
      ∀ m ≤ a, ∀ p : ℕ, ε m < |g m p - g m ∞| → |g n p| ≤ ε a := by
  have hfin : (⋃ m ∈ Set.Iic a, {p : ℕ | ε m < |g m p - g m ∞|}).Finite :=
    (Set.finite_Iic a).biUnion fun m _ ↦ (g m).finite_setOf_lt_abs_sub_infty (hε m)
  obtain ⟨n, hn, h1, h2⟩ := ContinuousMap.exists_lt_abs_le_of_tendsto g hg hfin (hε a) a
  exact ⟨n, hn, h1, fun m hm p hp ↦ h2 p (Set.mem_biUnion (Set.mem_Iic.mpr hm) hp)⟩

/-- **The earlier index decides.** Let `f i` be functions on `ℕ ∪ {∞}` with `|f i ∞| ≤ δ i`, such
that every later `f j` is `δ j`-small wherever `f i` is more than `δ i` away from its value at
`∞`. Then at every point `p`, of two distinct functions one is within twice its tolerance. -/
theorem ContinuousMap.abs_le_two_mul_or_of_gliding_hump {ι : Type*} [LinearOrder ι]
    (f : ι → C(OnePoint ℕ, ℝ)) (δ : ι → ℝ) (hinf : ∀ i, |f i ∞| ≤ δ i)
    (hosc : ∀ i j, i < j → ∀ p : ℕ, δ i < |f i p - f i ∞| → |f j p| ≤ δ j) (p : ℕ) {i j : ι}
    (hij : i ≠ j) : |f i p| ≤ 2 * δ i ∨ |f j p| ≤ 2 * δ j := by
  have key : ∀ i j, i < j → |f i p| ≤ 2 * δ i ∨ |f j p| ≤ 2 * δ j := by
    intro i j hij
    by_cases hp : δ i < |f i p - f i ∞|
    · right
      have := hosc i j hij p hp
      linarith [(abs_nonneg _).trans (hinf j)]
    · left
      have := abs_add_le (f i p - f i ∞) (f i ∞)
      rw [sub_add_cancel] at this
      linarith [hinf i, not_lt.mp hp]
  rcases lt_or_gt_of_ne hij with h | h
  · exact key i j h
  · exact (key j i h).symm

/-- **Gliding hump bound.** Under the hypotheses of `abs_le_two_mul_or_of_gliding_hump`, if all
`f i` have norm at most `M`, then any finite sum of the `f i` has norm at most `M` plus twice the
sum of the tolerances. -/
theorem ContinuousMap.norm_sum_le_of_gliding_hump {ι : Type*} [LinearOrder ι]
    (f : ι → C(OnePoint ℕ, ℝ)) (δ : ι → ℝ) {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ i, ‖f i‖ ≤ M)
    (hinf : ∀ i, |f i ∞| ≤ δ i)
    (hosc : ∀ i j, i < j → ∀ p : ℕ, δ i < |f i p - f i ∞| → |f j p| ≤ δ j) (s : Finset ι) :
    ‖∑ i ∈ s, f i‖ ≤ M + 2 * ∑ i ∈ s, δ i := by
  have hδ : ∀ i, 0 ≤ δ i := fun i ↦ (abs_nonneg _).trans (hinf i)
  have hsδ : 0 ≤ ∑ i ∈ s, δ i := Finset.sum_nonneg fun i _ ↦ hδ i
  rw [ContinuousMap.norm_le _ (by linarith)]
  intro y
  rw [ContinuousMap.coe_sum, Finset.sum_apply, Real.norm_eq_abs]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  induction y using OnePoint.rec with
  | infty => linarith [Finset.sum_le_sum fun i (_ : i ∈ s) ↦ hinf i]
  | coe p =>
    have habs : ∀ i, |f i p| ≤ M := fun i ↦
      (Real.norm_eq_abs (f i p) ▸ (f i).norm_coe_le_norm p).trans (hM i)
    have := Finset.sum_le_add_sum_of_pairwise s (fun i ↦ |f i p|) (fun i ↦ 2 * δ i) hM0
      (fun i _ ↦ habs i) (fun i _ ↦ by linarith [hδ i])
      fun i _ j _ hij ↦ abs_le_two_mul_or_of_gliding_hump f δ hinf hosc p hij
    rwa [← Finset.mul_sum] at this

/-- **Weak Banach–Saks property of `c`**: a bounded sequence in `C(ℕ ∪ {∞}, ℝ)` converging
pointwise to `0` has a subsequence whose Cesàro means converge to `0` in norm. -/
theorem ContinuousMap.exists_strictMono_cesaro_tendsto_zero (g : ℕ → C(OnePoint ℕ, ℝ)) {M : ℝ}
    (hM : ∀ n, ‖g n‖ ≤ M) (hg : ∀ p, Tendsto (fun n ↦ g n p) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      Tendsto (fun k : ℕ ↦ (k : ℝ)⁻¹ • ∑ i ∈ Finset.range k, g (φ i)) atTop (𝓝 0) := by
  have hpow {m n : ℕ} (h : m ≤ n) : (1 / 2 : ℝ) ^ n ≤ (1 / 2) ^ m :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) h
  obtain ⟨ψ, hψ, hψQ⟩ := Nat.exists_strictMono_forall_rel_succ
    (ContinuousMap.exists_lt_abs_le_of_far_from_infty g hg (ε := fun m ↦ (1 / 2 : ℝ) ^ m)
      fun m ↦ by positivity)
  refine ⟨fun j ↦ ψ (j + 1), hψ.comp (strictMono_nat_of_lt_succ fun j ↦ Nat.lt_succ_self _), ?_⟩
  refine tendsto_natCast_inv_smul_zero_of_norm_le (C := M + 4) fun k ↦ ?_
  refine (ContinuousMap.norm_sum_le_of_gliding_hump (fun j ↦ g (ψ (j + 1)))
    (fun j ↦ (1 / 2 : ℝ) ^ ψ j) ((norm_nonneg _).trans (hM 0)) (fun j ↦ hM _)
    (fun j ↦ (hψQ j).1) (fun i j hij p hp ↦ (hψQ j).2 _ (hψ.monotone (by omega)) p
      ((hpow (hψ.monotone (Nat.le_succ i))).trans_lt hp)) _).trans ?_
  linarith [hψ.sum_range_one_half_pow_le_two k]
