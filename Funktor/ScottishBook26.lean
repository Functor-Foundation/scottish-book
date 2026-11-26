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
import FormalConjectures.ScottishBook.«26»
import FormalConjecturesForMathlib.Topology.ContinuousMap.Bounded.TotallyBounded

/-!
# Scottish Book Problem 26: proof (negative answer, already for Fréchet–Montel spaces)

A Fréchet–Montel space `E` (hence of type `(F₀)`) and continuous linear functionals `Fₙ` on `E`
that converge to zero uniformly on every bounded set, but not uniformly on any neighbourhood of
zero.

The commentary of S. Rolewicz to Problem 26 in R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed.,
Birkhäuser (2015), pp. 96–97, answers the question by Słowikowski's example of a Montel space
that is not a Schwartz space (we have not read Słowikowski's note). We use a weighted sequence
space of the same type as the example in the commentary (isomorphic, via `y ↦ y 0`, to a Köthe
echelon space `λ^∞(A)` on `ℕ × ℕ`) with weights of our own choice,
`a K (i, j) = (i + 1) ^ K * (j + 1) ^ (K - i)` (truncated subtraction) on `ℕ × ℕ`; the details below
are ours, and we do not claim novelty. In row `i` the weights `a K` with `K ≤ i` differ only by the
constant factors `(i + 1) ^ K`, which is why no neighbourhood of zero works, while every infinite
set of indices meets a row infinitely often (then `(j + 1) ^ (K - i)` grows) or meets infinitely
many rows (then `(i + 1) ^ K` grows), which gives the Montel property. As in the commentary, the
space is not a Schwartz space (in row `m` the ratio `a K / a m` does not depend on `j`); we do not
formalize this, but it is necessary: in a Fréchet–Schwartz space the answer is positive.

* `E` consists of the families `(y K)_K` of bounded functions on `ℕ × ℕ` with
  `y K n = a K n * y 0 n`; it is a closed submodule of the countable product `∏_K ℓ^∞(ℕ × ℕ)`,
  hence complete and metrizable, and it is of type `(F₀)` (`isTypeF0`).
* `E` is a Montel space (`instMontelSpace`): on a bounded set `‖y K‖ ≤ M K`, and
  `|y K (i, j)| ≤ min (M (K + 1) / (i + 1)) (M (i + K + 1) / (j + 1))`, so every component of a
  bounded set is uniformly small outside a finite set, hence totally bounded
  (`BoundedContinuousFunction.totallyBounded_of_isBounded_of_forall_finset`); a closed bounded
  set is then a closed subset of a product of compact sets.
* `F (i, j) y = 2⁻ⁱ y 0 (i, j)` (the factor `2⁻ⁱ` is a convenience, kept from an earlier version
  of the example). On a bounded set
  `|F (i, j) y| ≤ 2⁻ⁱ min (M 0) (M (i + 1) / (j + 1))`, which tends to `0` as `(i, j) → ∞`
  (`tendstoUniformlyOn_of_isVonNBounded`).
* A neighbourhood of `0` controls only finitely many components `K ≤ N`; the vectors
  `v N j` with `v N j K = a K (N, j) • e_(N, j)` have norm `(N + 1) ^ K ≤ (N + 1) ^ N` in all of
  them, so a small multiple of every `v N j` lies in the neighbourhood, while
  `F (N, j) (v N j) = 2⁻ᴺ` for all `j` (`not_tendstoUniformlyOn_of_mem_nhds`). Formally the
  argument goes through sequences: otherwise the vectors `v N j_N / (N + 1) ^ (N + 1) ∉ U` would
  tend to `0`.

The functionals are indexed by `ℕ` through `Nat.unpair`.
-/

namespace Funktor.ScottishBook26

noncomputable section

open Filter Topology BoundedContinuousFunction

/-- Bounded real functions on `ℕ × ℕ`, i.e. `ℓ^∞(ℕ × ℕ)`. -/
abbrev B := ℕ × ℕ →ᵇ ℝ

/-- The weights `a K (i, j) = (i + 1) ^ K * (j + 1) ^ (K - i)` (truncated subtraction). -/
def a (K : ℕ) (n : ℕ × ℕ) : ℝ := ((n.1 : ℝ) + 1) ^ K * ((n.2 : ℝ) + 1) ^ (K - n.1)

lemma a_pos (K : ℕ) (n : ℕ × ℕ) : 0 < a K n := by unfold a; positivity

lemma a_zero (n : ℕ × ℕ) : a 0 n = 1 := by simp [a]

lemma a_of_le {K N : ℕ} (h : K ≤ N) (j : ℕ) : a K (N, j) = ((N : ℝ) + 1) ^ K := by
  simp [a, Nat.sub_eq_zero_of_le h]

lemma le_a_succ (i j : ℕ) : (j : ℝ) + 1 ≤ a (i + 1) (i, j) := by
  simp only [a, Nat.add_sub_cancel_left, pow_one]
  exact le_mul_of_one_le_left (by positivity) (one_le_pow₀ (by simp))

/-- One more component gains the factor `i + 1` in row `i`. -/
lemma a_mul_le_a_succ (K i j : ℕ) : a K (i, j) * ((i : ℝ) + 1) ≤ a (K + 1) (i, j) := by
  simp only [a]
  rw [pow_succ, mul_right_comm]
  gcongr
  · simp
  · omega

/-- The component `i + K + 1` gains the factor `j + 1` at `(i, j)`. -/
lemma a_mul_le_a_add (K i j : ℕ) : a K (i, j) * ((j : ℝ) + 1) ≤ a (i + K + 1) (i, j) := by
  simp only [a]
  rw [mul_assoc, ← pow_succ]
  gcongr
  · simp
  · omega
  · simp
  · omega

/-- The space of the example: families `(y K)_K` in `ℓ^∞(ℕ × ℕ)` with `y K n = a K n * y 0 n`. -/
def S : Submodule ℝ (ℕ → B) where
  carrier := {y | ∀ K n, y K n = a K n * y 0 n}
  add_mem' := by
    intro y z hy hz K n
    simp only [Pi.add_apply, BoundedContinuousFunction.coe_add, hy K n, hz K n]
    ring
  zero_mem' := by intro K n; simp
  smul_mem' := by
    intro c y hy K n
    simp only [Pi.smul_apply, BoundedContinuousFunction.coe_smul, smul_eq_mul, hy K n]
    ring

lemma mem_S {y : ℕ → B} : y ∈ S ↔ ∀ K n, y K n = a K n * y 0 n := Iff.rfl

lemma isClosed_S : IsClosed (S : Set (ℕ → B)) := by
  simp only [show (S : Set (ℕ → B)) = {y | ∀ K n, y K n = a K n * y 0 n} from rfl,
    Set.ofPred_forall]
  exact isClosed_iInter fun K ↦ isClosed_iInter fun n ↦ isClosed_eq (by fun_prop) (by fun_prop)

instance : IsUniformAddGroup S := S.toAddSubgroup.isUniformAddGroup

instance : CompleteSpace S := completeSpace_coe_iff_isComplete.2 isClosed_S.isComplete

instance : TopologicalSpace.PseudoMetrizableSpace S :=
  TopologicalSpace.PseudoMetrizableSpace.subtype (S : Set (ℕ → B))

/-- The `K`-th component as a continuous linear map. -/
def comp (K : ℕ) : S →L[ℝ] B := (ContinuousLinearMap.proj K).comp S.subtypeL

@[simp] lemma comp_apply (K : ℕ) (y : S) : comp K y = (y : ℕ → B) K := rfl

/-- The functionals of the example: `F m y = 2⁻ⁱ y 0 (i, j)` for `(i, j) = Nat.unpair m`. -/
def F (m : ℕ) : S →L[ℝ] ℝ :=
  ((1 / 2 : ℝ) ^ (Nat.unpair m).1) • (evalCLM ℝ (Nat.unpair m)).comp (comp 0)

lemma F_apply (m : ℕ) (y : S) :
    F m y = (1 / 2 : ℝ) ^ (Nat.unpair m).1 * (y : ℕ → B) 0 (Nat.unpair m) := rfl

-- Type `(F₀)`

/-- The space is of type `(F₀)`: a series `∑ tₙ xₙ` with `xₙ → 0` and `∑ |tₙ| < ∞` converges,
since it converges absolutely in every component. -/
lemma isTypeF0 : _root_.ScottishBook26.IsTypeF0 S := by
  intro x hx t ht
  have hbdd : ∀ K, ∃ C, ∀ n, ‖(x n : ℕ → B) K‖ ≤ C := by
    intro K
    have h : Tendsto (comp K ∘ x) atTop (𝓝 0) :=
      ((comp K).continuous.tendsto' 0 0 (map_zero _)).comp hx
    obtain ⟨C, hC⟩ := isBounded_iff_forall_norm_le.1 (Metric.isBounded_range_of_tendsto _ h)
    exact ⟨C, fun n ↦ hC _ ⟨n, rfl⟩⟩
  have hsum : Summable (fun n ↦ ((t n • x n : S) : ℕ → B)) := by
    refine Pi.summable.2 fun K ↦ ?_
    obtain ⟨C, hC⟩ := hbdd K
    refine Summable.of_norm_bounded (ht.mul_right C) fun n ↦ ?_
    change ‖t n • (x n : ℕ → B) K‖ ≤ |t n| * C
    rw [norm_smul, Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_left (hC n) (abs_nonneg _)
  obtain ⟨s, hs⟩ := hsum
  have hsS : s ∈ S := isClosed_S.mem_of_tendsto hs
    (Eventually.of_forall fun F ↦ S.sum_mem fun n _ ↦ (t n • x n).2)
  refine ⟨⟨s, hsS⟩, ?_⟩
  exact (Topology.IsInducing.subtypeVal.hasSum_iff (g := S.subtype) _ _).1 hs

-- Uniform convergence on bounded sets

/-- A bounded set is bounded in every component. -/
lemma exists_norm_le_of_isVonNBounded {R : Set S} (hR : Bornology.IsVonNBounded ℝ R) (K : ℕ) :
    ∃ M, 0 ≤ M ∧ ∀ y ∈ R, ‖(y : ℕ → B) K‖ ≤ M := by
  obtain ⟨r, hr⟩ := (NormedSpace.isVonNBounded_iff' ℝ).1
    (Bornology.IsVonNBounded.image (E := S) (F := B) (σ := RingHom.id ℝ) hR (comp K))
  exact ⟨max r 0, le_max_right _ _, fun y hy ↦ (hr _ ⟨y, hy, rfl⟩).trans (le_max_left _ _)⟩

lemma tendstoUniformlyOn_of_isVonNBounded {R : Set S} (hR : Bornology.IsVonNBounded ℝ R) :
    TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop R := by
  choose M hM0 hM using exists_norm_le_of_isVonNBounded hR
  have h0 : ∀ y ∈ R, ∀ n, |(y : ℕ → B) 0 n| ≤ M 0 := fun y hy n ↦
    (norm_coe_le_norm _ n).trans (hM 0 y hy)
  have h1 : ∀ y ∈ R, ∀ i j : ℕ, |(y : ℕ → B) 0 (i, j)| * ((j : ℝ) + 1) ≤ M (i + 1) := by
    intro y hy i j
    have hy' := y.2 (i + 1) (i, j)
    have h := (norm_coe_le_norm ((y : ℕ → B) (i + 1)) (i, j)).trans (hM (i + 1) y hy)
    rw [Real.norm_eq_abs, hy', abs_mul, abs_of_pos (a_pos _ _)] at h
    nlinarith [le_a_succ i j, abs_nonneg ((y : ℕ → B) 0 (i, j))]
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨I, hI⟩ : ∃ I : ℕ, (1 / 2 : ℝ) ^ I * M 0 < ε := by
    obtain ⟨I, hI⟩ := exists_pow_lt_of_lt_one
      (div_pos hε (show (0 : ℝ) < M 0 + 1 by linarith [hM0 0]))
      (show (1 / 2 : ℝ) < 1 by norm_num)
    refine ⟨I, ?_⟩
    have h2 : (0 : ℝ) ≤ (1 / 2) ^ I := by positivity
    rw [lt_div_iff₀ (show (0 : ℝ) < M 0 + 1 by linarith [hM0 0])] at hI
    nlinarith [hM0 0]
  set M' := ∑ i ∈ Finset.range I, M (i + 1) with hM'
  obtain ⟨J, hJ⟩ := exists_nat_gt (M' / ε)
  rw [eventually_atTop]
  refine ⟨(max I J + 1) ^ 2, fun m hm y hy ↦ ?_⟩
  rw [dist_zero_left, F_apply, Real.norm_eq_abs, abs_mul, abs_of_pos (by positivity)]
  set i := (Nat.unpair m).1 with hi
  set j := (Nat.unpair m).2 with hj
  have hpair : Nat.unpair m = (i, j) := rfl
  rw [hpair]
  have hhalf : (1 / 2 : ℝ) ^ i ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  rcases le_or_gt I i with hIi | hIi
  · calc (1 / 2 : ℝ) ^ i * |(y : ℕ → B) 0 (i, j)| ≤ (1 / 2) ^ I * M 0 :=
          mul_le_mul (pow_le_pow_of_le_one (by norm_num) (by norm_num) hIi) (h0 y hy _)
            (abs_nonneg _) (by positivity)
      _ < ε := hI
  · have hJj : J ≤ j := by
      by_contra hjJ
      push Not at hjJ
      have h1 : m = Nat.pair i j := by rw [hi, hj, Nat.pair_unpair]
      have h2 := Nat.pair_lt_max_add_one_sq i j
      have h3 : (max i j + 1) ^ 2 ≤ (max I J + 1) ^ 2 := by
        have : max i j ≤ max I J := max_le_max hIi.le hjJ.le
        gcongr
      omega
    have hMi : M (i + 1) ≤ M' :=
      Finset.single_le_sum (f := fun i ↦ M (i + 1)) (fun k _ ↦ hM0 (k + 1))
        (Finset.mem_range.2 hIi)
    have hj1 : M' < ε * ((j : ℝ) + 1) := by
      have : (J : ℝ) ≤ j := by exact_mod_cast hJj
      rw [div_lt_iff₀ hε] at hJ
      nlinarith
    have hle : |(y : ℕ → B) 0 (i, j)| * ((j : ℝ) + 1) < ε * ((j : ℝ) + 1) :=
      ((h1 y hy i j).trans hMi).trans_lt hj1
    have hlt : |(y : ℕ → B) 0 (i, j)| < ε := lt_of_mul_lt_mul_right hle (by positivity)
    calc (1 / 2 : ℝ) ^ i * |(y : ℕ → B) 0 (i, j)| ≤ 1 * |(y : ℕ → B) 0 (i, j)| := by
          gcongr
      _ < ε := by rwa [one_mul]

-- The Montel property

/-- On `S`, a bound for the component `m` bounds the component `K` divided by `c` whenever the
weights satisfy `a K n * c ≤ a m n`. -/
lemma abs_apply_mul_le_of_a_mul_le (y : S) {K m : ℕ} {n : ℕ × ℕ} {c : ℝ}
    (h : a K n * c ≤ a m n) : |(y : ℕ → B) K n| * c ≤ |(y : ℕ → B) m n| := by
  rw [y.2 K n, y.2 m n, abs_mul, abs_mul, abs_of_pos (a_pos _ _), abs_of_pos (a_pos _ _)]
  calc a K n * |(y : ℕ → B) 0 n| * c = a K n * c * |(y : ℕ → B) 0 n| := by ring
    _ ≤ a m n * |(y : ℕ → B) 0 n| := mul_le_mul_of_nonneg_right h (abs_nonneg _)

/-- Every component of a bounded set is uniformly small outside a finite set of indices. -/
lemma exists_finset_abs_le_of_isVonNBounded {R : Set S} (hR : Bornology.IsVonNBounded ℝ R)
    (K : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ T : Finset (ℕ × ℕ), ∀ y ∈ R, ∀ n ∉ T, |(y : ℕ → B) K n| ≤ ε := by
  choose M hM0 hM using exists_norm_le_of_isVonNBounded hR
  obtain ⟨I, hI⟩ := exists_nat_gt (M (K + 1) / ε)
  obtain ⟨J, hJ⟩ := exists_nat_gt ((∑ k ∈ Finset.range I, M (k + K + 1)) / ε)
  rw [div_lt_iff₀ hε] at hI hJ
  refine ⟨Finset.range I ×ˢ Finset.range J, fun y hy ⟨i, j⟩ hn ↦ ?_⟩
  simp only [Finset.mem_product, Finset.mem_range, not_and, not_lt] at hn
  have key : ∀ (m : ℕ) (c : ℝ), 0 < c → a K (i, j) * c ≤ a m (i, j) → M m ≤ ε * c →
      |(y : ℕ → B) K (i, j)| ≤ ε := by
    intro m c hc h hMc
    have h1 := abs_apply_mul_le_of_a_mul_le y h
    have h2 : |(y : ℕ → B) m (i, j)| ≤ M m :=
      (norm_coe_le_norm ((y : ℕ → B) m) (i, j)).trans (hM m y hy)
    exact le_of_mul_le_mul_right (by linarith) hc
  by_cases hIi : I ≤ i
  · refine key (K + 1) ((i : ℝ) + 1) (by positivity) (a_mul_le_a_succ K i j) ?_
    have : (I : ℝ) ≤ i := by exact_mod_cast hIi
    nlinarith
  · push Not at hIi
    refine key (i + K + 1) ((j : ℝ) + 1) (by positivity) (a_mul_le_a_add K i j) ?_
    have hMi : M (i + K + 1) ≤ ∑ k ∈ Finset.range I, M (k + K + 1) :=
      Finset.single_le_sum (f := fun k ↦ M (k + K + 1)) (fun k _ ↦ hM0 _)
        (Finset.mem_range.2 hIi)
    have : (J : ℝ) ≤ j := by exact_mod_cast hn hIi
    nlinarith

/-- The space of the example is a Montel space: a closed bounded set is compact. -/
instance instMontelSpace : MontelSpace ℝ S where
  heine_borel R hRc hRb := by
    choose M _ hM using exists_norm_le_of_isVonNBounded hRb
    have hT : ∀ K, IsCompact (closure (comp K '' R)) := fun K ↦
      (totallyBounded_of_isBounded_of_forall_finset
        (isBounded_iff_forall_norm_le.2 ⟨M K, Set.forall_mem_image.2 fun y hy ↦ hM K y hy⟩)
        fun _ hε ↦ (exists_finset_abs_le_of_isVonNBounded hRb K hε).imp fun _ hT ↦
          Set.forall_mem_image.2 fun y hy ↦ hT y hy).closure.isCompact_of_isClosed isClosed_closure
    rw [Subtype.isCompact_iff]
    refine (isCompact_univ_pi hT).of_isClosed_subset
      (isClosed_S.isClosedEmbedding_subtypeVal.isClosedMap _ hRc) ?_
    rintro _ ⟨y, hy, rfl⟩
    exact Set.mem_univ_pi.2 fun K ↦ subset_closure ⟨y, hy, rfl⟩

-- No uniform convergence on a neighbourhood of zero

/-- The function equal to `c` at `n` and to `0` elsewhere. -/
def single (n : ℕ × ℕ) (c : ℝ) : B :=
  ofNormedAddCommGroupDiscrete (fun x ↦ if x = n then c else 0) |c| fun x ↦ by
    split_ifs <;> simp

lemma single_apply (n : ℕ × ℕ) (c : ℝ) (x : ℕ × ℕ) :
    single n c x = if x = n then c else 0 := rfl

lemma norm_single_le (n : ℕ × ℕ) (c : ℝ) : ‖single n c‖ ≤ |c| :=
  (norm_le (abs_nonneg c)).2 fun x ↦ by
    rw [single_apply]
    split_ifs <;> simp

/-- The vector `v N j` with components `a K (N, j) • e_(N, j)`. -/
def v (N j : ℕ) : S :=
  ⟨fun K ↦ single (N, j) (a K (N, j)), fun K n ↦ by
    simp only [single_apply]
    split_ifs with h
    · subst h; rw [a_zero, mul_one]
    · rw [mul_zero]⟩

lemma F_v (N j : ℕ) (c : ℝ) : F (Nat.pair N j) (c • v N j) = (1 / 2 : ℝ) ^ N * c := by
  rw [F_apply, Nat.unpair_pair]
  change (1 / 2 : ℝ) ^ N * (c • single (N, j) (a 0 (N, j))) (N, j) = _
  simp [single_apply, a_zero]

lemma not_tendstoUniformlyOn_of_mem_nhds {U : Set S} (hU : U ∈ 𝓝 (0 : S)) :
    ¬ TendstoUniformlyOn (fun n x ↦ F n x) (fun _ ↦ 0) atTop U := by
  obtain ⟨N, hN⟩ : ∃ N : ℕ, ∀ j, (1 / ((N : ℝ) + 1) ^ (N + 1)) • v N j ∈ U := by
    by_contra hcon
    push Not at hcon
    choose j hj using hcon
    have ht : Tendsto (fun N : ℕ ↦ (1 / ((N : ℝ) + 1) ^ (N + 1)) • v N (j N)) atTop (𝓝 0) := by
      rw [tendsto_subtype_rng, tendsto_pi_nhds]
      intro K
      refine squeeze_zero_norm' ?_ tendsto_one_div_add_atTop_nhds_zero_nat
      rw [eventually_atTop]
      refine ⟨K, fun N hN ↦ ?_⟩
      change ‖(1 / ((N : ℝ) + 1) ^ (N + 1)) • single (N, j N) (a K (N, j N))‖ ≤ 1 / ((N : ℝ) + 1)
      rw [norm_smul, a_of_le hN, Real.norm_eq_abs, abs_of_pos (by positivity)]
      calc 1 / ((N : ℝ) + 1) ^ (N + 1) * ‖single (N, j N) (((N : ℝ) + 1) ^ K)‖
          ≤ 1 / ((N : ℝ) + 1) ^ (N + 1) * ((N : ℝ) + 1) ^ N := by
            gcongr
            refine (norm_single_le _ _).trans ?_
            rw [abs_of_pos (by positivity)]
            exact pow_le_pow_right₀ (by simp) hN
        _ = 1 / ((N : ℝ) + 1) := by
            rw [pow_succ]
            field_simp
    obtain ⟨N, hN⟩ := (ht.eventually hU).exists
    exact hj N hN
  intro hunif
  rw [Metric.tendstoUniformlyOn_iff] at hunif
  obtain ⟨m₀, hm₀⟩ := eventually_atTop.1
    (hunif ((1 / 2 : ℝ) ^ N * (1 / ((N : ℝ) + 1) ^ (N + 1))) (by positivity))
  have h := hm₀ (Nat.pair N m₀) (Nat.right_le_pair _ _) _ (hN m₀)
  rw [dist_zero_left, F_v, Real.norm_eq_abs, abs_of_pos (by positivity)] at h
  exact lt_irrefl _ h

-- The answer

/-- The space of the example (a closed submodule of a countable product of normed spaces, hence a
locally convex Fréchet space) is a Montel space, so the answer is negative already for
Fréchet–Montel spaces. -/
theorem scottish_book_26.variants.montel :
    type_of% _root_.ScottishBook26.scottish_book_26.variants.montel := fun h ↦
  have ⟨_, hU, hunif⟩ := h S isTypeF0 F fun _ hR ↦ tendstoUniformlyOn_of_isVonNBounded hR
  not_tendstoUniformlyOn_of_mem_nhds hU hunif

example : type_of% scottish_book_26.variants.montel =
    type_of% _root_.ScottishBook26.scottish_book_26.variants.montel := rfl

/-- The commentary's claim for locally convex (Fréchet) spaces, a consequence of
`variants.montel`. -/
theorem scottish_book_26.variants.locally_convex :
    type_of% _root_.ScottishBook26.scottish_book_26.variants.locally_convex := fun h ↦
  scottish_book_26.variants.montel fun E _ _ _ _ _ _ _ _ _ ↦ h E

example : type_of% scottish_book_26.variants.locally_convex =
    type_of% _root_.ScottishBook26.scottish_book_26.variants.locally_convex := rfl

theorem scottish_book_26 : type_of% _root_.ScottishBook26.scottish_book_26 := fun h ↦
  scottish_book_26.variants.locally_convex fun E _ _ _ _ _ _ _ _ ↦ h E

example : type_of% scottish_book_26 = type_of% _root_.ScottishBook26.scottish_book_26 := rfl

/-- In a locally bounded space a bounded neighbourhood of zero is one of the sets in the
hypothesis. -/
theorem scottish_book_26.variants.locally_bounded :
    type_of% _root_.ScottishBook26.scottish_book_26.variants.locally_bounded :=
  fun _ _ _ _ ⟨V, hV, hVb⟩ _ h ↦ ⟨V, hV, h V hVb⟩

universe u in
example : type_of% @scottish_book_26.variants.locally_bounded.{u} =
    type_of% @_root_.ScottishBook26.scottish_book_26.variants.locally_bounded.{u} := rfl

/-- In a normed space the unit ball is a bounded neighbourhood of zero. -/
theorem scottish_book_26.variants.normed :
    type_of% _root_.ScottishBook26.scottish_book_26.variants.normed :=
  fun _ _ _ _ h ↦ ⟨Metric.ball 0 1, Metric.ball_mem_nhds 0 one_pos,
    h _ (NormedSpace.isVonNBounded_ball ℝ _ 1)⟩

universe u in
example : type_of% @scottish_book_26.variants.normed.{u} =
    type_of% @_root_.ScottishBook26.scottish_book_26.variants.normed.{u} := rfl

end

end Funktor.ScottishBook26
