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
import FormalConjectures.ScottishBook.«71»

/-!
# Scottish Book Problem 71: Coquet's condition is necessary

Let `f` be a permutation of `ℕ` and `E_N = {n | f n < N}`, so that `#(f '' A ∩ [0, N)) = #(A ∩ E_N)`.
Coquet's condition (`ScottishBook71.CoquetCondition`) asks for `β > 0` such that for every `α > 0`
and infinitely many `N` there are at least `β N` disjoint pairs `(p, q)` with `q ∈ E_N`, `p ∉ E_N`,
`p` between two elements of `E_N` and `|p - q| ≤ α p`. Coquet proved that the condition implies
that `f` does not preserve densities and remarked that it is "peut-être" also necessary.

This file proves the necessity, in a slightly stronger form:

* `coquet_of_not_hasDensity`: if some set `A` of density `d` has an image `f '' A` that does not
  have density `d`, then `f` satisfies Coquet's condition.
* `coquet_converse`: the statement `scottish_book_71.variants.coquet_converse`.
* `not_coquetCondition_one`: the identity does not satisfy the condition (sanity check).

The proof. Fix `α ≥ 1 / k` and a "bad" `N` with `|#(A ∩ E_N) - d N| ≥ ε N`. Cut `[0, x)`,
`x = max E_N + 1`, from the top into windows `[x', x)` with `x' = x - ⌊x / (k + 1)⌋` (so any two
points of a window differ by at most `x' / k`), down to a fixed threshold `2 n₀`. In a window `W`
the set `A` has `d #W + o(#W)` elements, hence the error `#(A ∩ E ∩ W) - d #(E ∩ W)` is at most
`min (#(E ∩ W), #(W \ E))` plus a small multiple of `#(E ∩ W)` (`window`). Pairing
`min (#(E ∩ W), #(W \ E))` points of `W \ E` with points of `E ∩ W` in every window gives
a matching `P` with `|#(A ∩ E) - d #E| ≤ 2 n₀ + #P + 2 γ #E` (`matching`), so `#P ≥ (ε / 4) N`
for large bad `N`.
-/

open Filter Topology Finset

namespace Funktor.Open.P71

open ScottishBook71

open Classical in
/-- The number of elements of `A` below `n`. -/
noncomputable def cnt (A : Set ℕ) (n : ℕ) : ℕ := #{i ∈ range n | i ∈ A}

open Classical in
theorem partialDensity_eq (A : Set ℕ) (n : ℕ) :
    A.partialDensity Set.univ n = (cnt A n : ℝ) / n := by
  have h1 : (A ∩ Set.univ ∩ Set.Iio n) = ↑({i ∈ range n | i ∈ A} : Finset ℕ) := by
    ext i; simp [and_comm]
  have h2 : (Set.univ ∩ Set.Iio n : Set ℕ) = ↑(range n) := by ext i; simp
  rw [Set.partialDensity, h1, h2, Set.ncard_coe_finset, Set.ncard_coe_finset, card_range, cnt]

open Classical in
theorem card_filter_union {S T : Finset ℕ} (h : Disjoint S T) (A : Set ℕ) :
    #{i ∈ S ∪ T | i ∈ A} = #{i ∈ S | i ∈ A} + #{i ∈ T | i ∈ A} := by
  rw [filter_union, card_union_of_disjoint (disjoint_filter_filter h)]

theorem range_eq_union {x' x : ℕ} (h : x' ≤ x) : range x = range x' ∪ Ico x' x := by
  ext i
  simp only [mem_range, mem_union, mem_Ico]
  omega

theorem disjoint_range_Ico (x' x : ℕ) : Disjoint (range x') (Ico x' x) := by
  rw [disjoint_left]
  intro i h1 h2
  simp only [mem_range, mem_Ico] at h1 h2
  omega

open Classical in
theorem cnt_add (A : Set ℕ) {x' x : ℕ} (h : x' ≤ x) :
    cnt A x = cnt A x' + #{i ∈ Ico x' x | i ∈ A} := by
  rw [cnt, cnt, range_eq_union h, card_filter_union (disjoint_range_Ico x' x)]

open Classical in
/-- The error in one window: if the counting function of `A` is `d n` up to `γ n / (4 (k + 1))`
from `n₀` on, and the window `[x', x)` with `n₀ ≤ x'` has length at least `x / (2 (k + 1))`, then
`#(A ∩ E ∩ W) - d #(E ∩ W)` is at most `min (#(E ∩ W), #(W \ E)) + 2 γ #(E ∩ W)`. -/
theorem window (A : Set ℕ) {d γ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hγ : 0 ≤ γ) (k n₀ : ℕ)
    (hA : ∀ n, n₀ ≤ n → |(cnt A n : ℝ) - d * n| * (4 * (k + 1)) ≤ γ * n)
    (E : Finset ℕ) {x' x : ℕ} (hx' : n₀ ≤ x') (hxx : x' ≤ x)
    (hL : (x : ℝ) ≤ 2 * (k + 1) * ((x : ℝ) - x')) :
    |(#{i ∈ Ico x' x ∩ E | i ∈ A} : ℝ) - d * #(Ico x' x ∩ E)| ≤
      min (#(Ico x' x ∩ E) : ℝ) #(Ico x' x \ E) + 2 * γ * #(Ico x' x ∩ E) := by
  have hdisj : Disjoint (Ico x' x ∩ E) (Ico x' x \ E) := by
    rw [disjoint_left]
    intro i h1 h2
    exact (Finset.mem_sdiff.1 h2).2 (mem_inter.1 h1).2
  have hunion : Ico x' x ∩ E ∪ Ico x' x \ E = Ico x' x := by
    ext i
    simp only [mem_union, mem_inter, Finset.mem_sdiff]
    tauto
  have hcard : #(Ico x' x ∩ E) + #(Ico x' x \ E) = x - x' := by
    rw [← card_union_of_disjoint hdisj, hunion, Nat.card_Ico]
  have hA3 : #{i ∈ Ico x' x | i ∈ A} =
      #{i ∈ Ico x' x ∩ E | i ∈ A} + #{i ∈ Ico x' x \ E | i ∈ A} := by
    rw [← card_filter_union hdisj, hunion]
  have hcnt := cnt_add A hxx
  have hE : #{i ∈ Ico x' x ∩ E | i ∈ A} ≤ #(Ico x' x ∩ E) := card_filter_le _ _
  have hC : #{i ∈ Ico x' x \ E | i ∈ A} ≤ #(Ico x' x \ E) := card_filter_le _ _
  have h1 := hA x (hx'.trans hxx)
  have h2 := hA x' hx'
  rw [hA3] at hcnt
  generalize #{i ∈ Ico x' x ∩ E | i ∈ A} = aE at *
  generalize #{i ∈ Ico x' x \ E | i ∈ A} = aC at *
  generalize #(Ico x' x ∩ E) = e at *
  generalize #(Ico x' x \ E) = c at *
  have hcard' : (e : ℝ) + c = (x : ℝ) - x' := by
    rw [← Nat.cast_sub hxx, ← hcard]; push_cast; ring
  have hcnt' : (cnt A x : ℝ) = cnt A x' + (aE + aC) := by exact_mod_cast hcnt
  have hE' : (aE : ℝ) ≤ e := by exact_mod_cast hE
  have hC' : (aC : ℝ) ≤ c := by exact_mod_cast hC
  have hx'x : (x' : ℝ) ≤ x := by exact_mod_cast hxx
  have hK : (0 : ℝ) < 4 * (k + 1) := by positivity
  have key : |((aE : ℝ) + aC) - d * (e + c)| ≤ γ * (e + c) := by
    have h3 : ((aE : ℝ) + aC) - d * (e + c) =
        ((cnt A x : ℝ) - d * x) - ((cnt A x' : ℝ) - d * x') := by
      rw [hcard', hcnt']; ring
    have h4 := abs_sub ((cnt A x : ℝ) - d * x) ((cnt A x' : ℝ) - d * x')
    have h5 : γ * x' ≤ γ * x := mul_le_mul_of_nonneg_left hx'x hγ
    have h6 : γ * x ≤ γ * (2 * (k + 1) * ((x : ℝ) - x')) := mul_le_mul_of_nonneg_left hL hγ
    refine le_of_mul_le_mul_right ?_ hK
    rw [h3, hcard']
    have h7 : |((cnt A x : ℝ) - d * x) - ((cnt A x' : ℝ) - d * x')| * (4 * (k + 1)) ≤
        |(cnt A x : ℝ) - d * x| * (4 * (k + 1)) + |(cnt A x' : ℝ) - d * x'| * (4 * (k + 1)) := by
      rw [← add_mul]
      exact mul_le_mul_of_nonneg_right h4 hK.le
    nlinarith
  obtain ⟨k1, k2⟩ := abs_le.1 key
  have e0 : (0 : ℝ) ≤ e := Nat.cast_nonneg e
  have c0 : (0 : ℝ) ≤ c := Nat.cast_nonneg c
  have aE0 : (0 : ℝ) ≤ aE := Nat.cast_nonneg aE
  have aC0 : (0 : ℝ) ≤ aC := Nat.cast_nonneg aC
  have de0 : 0 ≤ d * e := mul_nonneg hd0 e0
  have de1 : d * e ≤ e := mul_le_of_le_one_left e0 hd1
  have dc0 : 0 ≤ d * c := mul_nonneg hd0 c0
  have dc1 : d * c ≤ c := mul_le_of_le_one_left c0 hd1
  have ge0 : 0 ≤ γ * e := mul_nonneg hγ e0
  have gc0 : 0 ≤ γ * c := mul_nonneg hγ c0
  rcases le_total (e : ℝ) c with hec | hce
  · rw [min_eq_left hec, abs_le]
    constructor <;> linarith
  · have gce : γ * c ≤ γ * e := mul_le_mul_of_nonneg_left hce hγ
    rw [min_eq_right hce, abs_le]
    constructor <;> linarith

/-- In finite sets `S`, `T` one can pair `min (#T, #S)` elements of `S` with distinct elements
of `T`. -/
theorem exists_pairs (S T : Finset ℕ) : ∃ (P : Finset ℕ) (g : ℕ → ℕ),
    P ⊆ S ∧ #P = min #T #S ∧ Set.InjOn g P ∧ ∀ p ∈ P, g p ∈ T := by
  obtain ⟨P, hPS, hP⟩ := exists_subset_card_eq (min_le_right #T #S)
  have h : (P : Set ℕ).encard ≤ (T : Set ℕ).encard := by
    rw [Set.encard_coe_eq_coe_finsetCard, Set.encard_coe_eq_coe_finsetCard, hP]
    exact_mod_cast min_le_left _ _
  obtain ⟨g, hg, hinj⟩ := P.finite_toSet.exists_injOn_of_encard_le h
  exact ⟨P, g, hPS, hP, hinj, fun p hp => by simpa using hg hp⟩

open Classical in
/-- The matching: below any `x` there is a family `P` of disjoint pairs `(p, φ p)` with `p ∉ E`,
`φ p ∈ E`, `|p - φ p| ≤ p / k`, such that the number of elements of `A` in `E ∩ [0, x)` differs
from `d #(E ∩ [0, x))` by at most `2 n₀ + #P + 2 γ #(E ∩ [0, x))`. -/
theorem matching (A : Set ℕ) {d γ : ℝ} (hd0 : 0 ≤ d) (hd1 : d ≤ 1) (hγ : 0 ≤ γ) {k n₀ : ℕ}
    (hk : 1 ≤ k) (hn₀ : k + 1 ≤ n₀)
    (hA : ∀ n, n₀ ≤ n → |(cnt A n : ℝ) - d * n| * (4 * (k + 1)) ≤ γ * n)
    (E : Finset ℕ) (x : ℕ) :
    ∃ (P : Finset ℕ) (φ : ℕ → ℕ), Set.InjOn φ P ∧
      (∀ p ∈ P, p ∉ E ∧ p < x ∧ φ p ∈ E ∧ φ p < x ∧ |(p : ℝ) - φ p| * k ≤ p) ∧
      |(#{i ∈ range x ∩ E | i ∈ A} : ℝ) - d * #(range x ∩ E)| ≤
        2 * n₀ + #P + 2 * γ * #(range x ∩ E) := by
  induction x using Nat.strong_induction_on with
  | _ x ih =>
  rcases le_or_gt x (2 * n₀) with hx | hx
  · refine ⟨∅, id, by simp, by simp, ?_⟩
    have h1 : #{i ∈ range x ∩ E | i ∈ A} ≤ #(range x ∩ E) := card_filter_le _ _
    have h2 : #(range x ∩ E) ≤ x := by
      simpa using card_le_card (inter_subset_left (s₁ := range x) (s₂ := E))
    have h1' : (#{i ∈ range x ∩ E | i ∈ A} : ℝ) ≤ #(range x ∩ E) := by exact_mod_cast h1
    have h2' : (#(range x ∩ E) : ℝ) ≤ 2 * n₀ := by exact_mod_cast h2.trans hx
    have h0 : (0 : ℝ) ≤ #(range x ∩ E) := Nat.cast_nonneg _
    have h3 : 0 ≤ d * #(range x ∩ E) := mul_nonneg hd0 h0
    have h4 : d * #(range x ∩ E) ≤ #(range x ∩ E) := mul_le_of_le_one_left h0 hd1
    have h5 : 0 ≤ 2 * γ * #(range x ∩ E) := mul_nonneg (by linarith) h0
    have h6 : (0 : ℝ) ≤ #{i ∈ range x ∩ E | i ∈ A} := Nat.cast_nonneg _
    simp only [card_empty, Nat.cast_zero, add_zero]
    rw [abs_le]
    constructor <;> linarith
  · obtain ⟨L, hLdef⟩ : ∃ L, L = x / (k + 1) := ⟨_, rfl⟩
    have hL1 : 1 ≤ L := by
      rw [hLdef]; exact (Nat.one_le_div_iff (by omega)).2 (by omega)
    have hL2 : L ≤ x / 2 := by
      rw [hLdef]; exact Nat.div_le_div_left (by omega) (by norm_num)
    have hL3 : L * (k + 1) ≤ x := by
      rw [hLdef]; exact Nat.div_mul_le_self x (k + 1)
    have hL4 : x < (k + 1) * (L + 1) := by
      rw [hLdef]; exact Nat.lt_mul_div_succ x (by omega)
    have hL5 : L * k ≤ x - L := by
      rw [mul_add, mul_one] at hL3; omega
    have hL6 : x ≤ 2 * ((k + 1) * L) := by
      rw [mul_add, mul_one] at hL4
      generalize (k + 1) * L = M at hL4 ⊢
      omega
    obtain ⟨x', hx'def⟩ : ∃ x', x' = x - L := ⟨_, rfl⟩
    have hx'x : x' < x := by omega
    have hx'n : n₀ ≤ x' := by omega
    have hxL : (x : ℝ) = x' + L := by
      have : x = x' + L := by omega
      exact_mod_cast this
    obtain ⟨P', φ', hinj', hP', hbd'⟩ := ih x' hx'x
    obtain ⟨Pw, g, hPw, hcardw, hginj, hg⟩ := exists_pairs (Ico x' x \ E) (Ico x' x ∩ E)
    have hwin := window A hd0 hd1 hγ k n₀ hA E hx'n hx'x.le (by
      have h : (x : ℝ) ≤ 2 * ((k + 1) * L) := by exact_mod_cast hL6
      rw [hxL] at h ⊢
      linarith)
    have hP'lt : ∀ p ∈ P', p < x' := fun p hp => (hP' p hp).2.1
    have hPwm : ∀ p ∈ Pw, x' ≤ p ∧ p < x ∧ p ∉ E := by
      intro p hp
      have h := hPw hp
      rw [Finset.mem_sdiff, mem_Ico] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    have hgm : ∀ p ∈ Pw, x' ≤ g p ∧ g p < x ∧ g p ∈ E := by
      intro p hp
      have h := hg p hp
      rw [mem_inter, mem_Ico] at h
      exact ⟨h.1.1, h.1.2, h.2⟩
    obtain ⟨φ, hφ1, hφ2⟩ : ∃ φ : ℕ → ℕ, (∀ p, p < x' → φ p = φ' p) ∧
        (∀ p, x' ≤ p → φ p = g p) :=
      ⟨fun p => if p < x' then φ' p else g p, fun p h => if_pos h,
        fun p h => if_neg (not_lt.2 h)⟩
    have hPdisj : Disjoint P' Pw := by
      rw [disjoint_left]
      intro p h1 h2
      have := hP'lt p h1
      have := (hPwm p h2).1
      omega
    refine ⟨P' ∪ Pw, φ, ?_, ?_, ?_⟩
    · intro a ha b hb hab
      rw [mem_coe, mem_union] at ha hb
      rcases ha with ha | ha <;> rcases hb with hb | hb
      · rw [hφ1 a (hP'lt a ha), hφ1 b (hP'lt b hb)] at hab
        exact hinj' ha hb hab
      · rw [hφ1 a (hP'lt a ha), hφ2 b (hPwm b hb).1] at hab
        have := (hP' a ha).2.2.2.1
        have := (hgm b hb).1
        omega
      · rw [hφ2 a (hPwm a ha).1, hφ1 b (hP'lt b hb)] at hab
        have := (hP' b hb).2.2.2.1
        have := (hgm a ha).1
        omega
      · rw [hφ2 a (hPwm a ha).1, hφ2 b (hPwm b hb).1] at hab
        exact hginj ha hb hab
    · intro p hp
      rw [mem_union] at hp
      rcases hp with hp | hp
      · obtain ⟨h1, h2, h3, h4, h5⟩ := hP' p hp
        rw [hφ1 p h2]
        exact ⟨h1, by omega, h3, by omega, h5⟩
      · obtain ⟨h1, h2, h3⟩ := hPwm p hp
        obtain ⟨h4, h5, h6⟩ := hgm p hp
        rw [hφ2 p h1]
        refine ⟨h3, h2, h6, h5, ?_⟩
        have r1 : (x' : ℝ) ≤ p := by exact_mod_cast h1
        have r2 : (p : ℝ) ≤ x := by exact_mod_cast h2.le
        have r4 : (x' : ℝ) ≤ g p := by exact_mod_cast h4
        have r5 : ((g p : ℕ) : ℝ) ≤ x := by exact_mod_cast h5.le
        have r6 : ((L * k : ℕ) : ℝ) ≤ x' := by
          have : L * k ≤ x' := by omega
          exact_mod_cast this
        have r7 : |(p : ℝ) - g p| ≤ L := by
          rw [abs_le]; constructor <;> linarith
        calc |(p : ℝ) - g p| * k ≤ L * k :=
              mul_le_mul_of_nonneg_right r7 (Nat.cast_nonneg k)
          _ ≤ x' := by exact_mod_cast r6
          _ ≤ p := r1
    · have hdisj : Disjoint (range x' ∩ E) (Ico x' x ∩ E) :=
        (disjoint_range_Ico x' x).mono inter_subset_left inter_subset_left
      have hsplit : range x ∩ E = range x' ∩ E ∪ Ico x' x ∩ E := by
        rw [range_eq_union hx'x.le, union_inter_distrib_right]
      have hE : #(range x ∩ E) = #(range x' ∩ E) + #(Ico x' x ∩ E) := by
        rw [hsplit, card_union_of_disjoint hdisj]
      have hAE : #{i ∈ range x ∩ E | i ∈ A} =
          #{i ∈ range x' ∩ E | i ∈ A} + #{i ∈ Ico x' x ∩ E | i ∈ A} := by
        rw [hsplit, card_filter_union hdisj]
      have hPc : #(P' ∪ Pw) = #P' + min #(Ico x' x ∩ E) #(Ico x' x \ E) := by
        rw [card_union_of_disjoint hPdisj, hcardw]
      rw [hE, hAE, hPc]
      push_cast
      have h7 := abs_add_le
        ((#{i ∈ range x' ∩ E | i ∈ A} : ℝ) - d * #(range x' ∩ E))
        ((#{i ∈ Ico x' x ∩ E | i ∈ A} : ℝ) - d * #(Ico x' x ∩ E))
      have h8 : (#{i ∈ range x' ∩ E | i ∈ A} : ℝ) + #{i ∈ Ico x' x ∩ E | i ∈ A} -
          d * (#(range x' ∩ E) + #(Ico x' x ∩ E)) =
          ((#{i ∈ range x' ∩ E | i ∈ A} : ℝ) - d * #(range x' ∩ E)) +
          ((#{i ∈ Ico x' x ∩ E | i ∈ A} : ℝ) - d * #(Ico x' x ∩ E)) := by ring
      rw [h8]
      linarith

/-- **Necessity of Coquet's condition.** If some set of density `d` is mapped by the permutation
`f` onto a set that does not have density `d`, then `f` satisfies Coquet's condition. -/
theorem coquet_of_not_hasDensity (f : Equiv.Perm ℕ) {A : Set ℕ} {d : ℝ} (hA : A.HasDensity d)
    (hfA : ¬ (f '' A).HasDensity d) : CoquetCondition f := by
  classical
  have hd0 : 0 ≤ d := hA.nonneg
  have hd1 : d ≤ 1 := le_of_tendsto' hA fun b => Set.partialDensity_le_one _ _ b
  rw [Set.HasDensity, Metric.tendsto_nhds] at hfA
  push Not at hfA
  obtain ⟨ε, hε, hfreq⟩ := hfA
  refine ⟨ε / 4, by positivity, fun α hα => ?_⟩
  obtain ⟨k, hk1, hkα⟩ : ∃ k : ℕ, 1 ≤ k ∧ 1 / (k : ℝ) ≤ α := by
    obtain ⟨k, hk⟩ := exists_nat_gt (1 / α)
    have hkpos : (0 : ℝ) < k := lt_trans (by positivity) hk
    refine ⟨k, by exact_mod_cast hkpos, ?_⟩
    rw [div_le_iff₀ hkpos]
    rw [div_lt_iff₀ hα] at hk
    linarith
  rw [Set.HasDensity, Metric.tendsto_atTop] at hA
  obtain ⟨n₁, hn₁⟩ := hA (ε / 4 / (4 * (k + 1))) (by positivity)
  obtain ⟨n₀, hn₀def⟩ : ∃ n₀, n₀ = max n₁ (k + 1) := ⟨_, rfl⟩
  have hn₀1 : n₁ ≤ n₀ := hn₀def ▸ le_max_left _ _
  have hn₀2 : k + 1 ≤ n₀ := hn₀def ▸ le_max_right _ _
  have hcount : ∀ n, n₀ ≤ n → |(cnt A n : ℝ) - d * n| * (4 * (k + 1)) ≤ ε / 4 * n := by
    intro n hn
    have hnpos : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
    have h := (hn₁ n (hn₀1.trans hn)).le
    rw [partialDensity_eq, Real.dist_eq] at h
    have h2 : (cnt A n : ℝ) - d * n = ((cnt A n : ℝ) / n - d) * n := by field_simp
    have hK : (0 : ℝ) < 4 * (k + 1) := by positivity
    rw [le_div_iff₀ hK] at h
    rw [h2, abs_mul, abs_of_pos hnpos]
    calc |(cnt A n : ℝ) / n - d| * n * (4 * (k + 1))
        = |(cnt A n : ℝ) / n - d| * (4 * (k + 1)) * n := by ring
      _ ≤ ε / 4 * n := mul_le_mul_of_nonneg_right h hnpos.le
  have hev : ∀ᶠ N : ℕ in atTop, f 0 < N ∧ 8 * n₀ / ε ≤ N := by
    filter_upwards [eventually_gt_atTop (f 0), eventually_ge_atTop ⌈8 * n₀ / ε⌉₊] with N h1 h2
    exact ⟨h1, (Nat.le_ceil _).trans (by exact_mod_cast h2)⟩
  refine (hfreq.and_eventually hev).mono ?_
  rintro N ⟨hbad, hN0, hNbig⟩
  have hNpos : 0 < N := by omega
  obtain ⟨E, hEdef⟩ : ∃ E : Finset ℕ, E = (range N).image f.symm := ⟨_, rfl⟩
  have hmemE : ∀ i, i ∈ E ↔ f i < N := by
    intro i
    rw [hEdef, mem_image]
    constructor
    · rintro ⟨a, ha, rfl⟩
      simpa using ha
    · intro h
      exact ⟨f i, mem_range.2 h, by simp⟩
  have hEcard : #E = N := by
    rw [hEdef, card_image_of_injective _ f.symm.injective, card_range]
  have hne : E.Nonempty := card_pos.1 (by omega)
  have hEx : range (E.max' hne + 1) ∩ E = E := inter_eq_right.2 fun i hi => by
    rw [mem_range]
    have := le_max' E i hi
    omega
  have hcntE : #{i ∈ E | i ∈ A} = cnt (f '' A) N := by
    unfold cnt
    refine card_bij (fun i _ => f i) ?_ ?_ ?_
    · intro i hi
      rw [mem_filter] at hi ⊢
      exact ⟨mem_range.2 ((hmemE i).1 hi.1), i, hi.2, rfl⟩
    · intro a _ b _ h
      exact f.injective h
    · intro j hj
      rw [mem_filter] at hj
      obtain ⟨hj1, a, ha, rfl⟩ := hj
      exact ⟨a, mem_filter.2 ⟨(hmemE a).2 (mem_range.1 hj1), ha⟩, rfl⟩
  obtain ⟨P, φ, hinj, hP, hbd⟩ := matching A hd0 hd1 (by positivity : (0 : ℝ) ≤ ε / 4) hk1 hn₀2
    hcount E (E.max' hne + 1)
  rw [hEx, hcntE, hEcard] at hbd
  refine ⟨P, φ, ?_, hinj, ?_⟩
  · rw [partialDensity_eq, Real.dist_eq] at hbad
    have hNr : (0 : ℝ) < N := by exact_mod_cast hNpos
    have h2 : (cnt (f '' A) N : ℝ) - d * N = ((cnt (f '' A) N : ℝ) / N - d) * N := by
      field_simp
    rw [h2, abs_mul, abs_of_pos hNr] at hbd
    have h3 : ε * N ≤ |(cnt (f '' A) N : ℝ) / N - d| * N :=
      mul_le_mul_of_nonneg_right hbad hNr.le
    rw [div_le_iff₀ hε] at hNbig
    linarith
  · intro p hp
    obtain ⟨h1, h2, h3, h4, h5⟩ := hP p hp
    refine ⟨?_, ⟨0, Nat.zero_le _, hN0⟩,
      ⟨E.max' hne, by omega, (hmemE _).1 (max'_mem E hne)⟩, (hmemE _).1 h3, ?_⟩
    · by_contra h
      exact h1 ((hmemE p).2 (by omega))
    · have hkpos : (0 : ℝ) < k := by exact_mod_cast hk1
      calc |(p : ℝ) - φ p| = |(p : ℝ) - φ p| * k * (1 / k) := by field_simp
        _ ≤ p * (1 / k) := mul_le_mul_of_nonneg_right h5 (by positivity)
        _ ≤ p * α := mul_le_mul_of_nonneg_left hkα (Nat.cast_nonneg p)
        _ = α * p := mul_comm _ _

/-- Coquet's condition is necessary: a permutation that does not map sets with a density onto
sets with a density satisfies it. This is the statement
`scottish_book_71.variants.coquet_converse`. -/
theorem coquet_converse : type_of% @scottish_book_71.variants.coquet_converse := by
  intro f hf
  unfold PreservesDensity at hf
  push Not at hf
  obtain ⟨A, ⟨d, hd⟩, hno⟩ := hf
  exact coquet_of_not_hasDensity f hd (hno d)

/-- Sanity check: the identity permutation does not satisfy Coquet's condition, so the condition
is not vacuously true. -/
theorem not_coquetCondition_one : ¬ CoquetCondition 1 := by
  rintro ⟨β, hβ, h⟩
  obtain ⟨N, ⟨P, φ, hcard, -, hP⟩, hN⟩ :=
    ((h 1 one_pos).and_eventually (eventually_gt_atTop 0)).exists
  have hPe : P = ∅ := by
    rw [eq_empty_iff_forall_notMem]
    intro p hp
    obtain ⟨h1, -, ⟨b, hb1, hb2⟩, -⟩ := hP p hp
    simp only [Equiv.Perm.coe_one, id_eq] at h1 hb2
    omega
  rw [hPe, card_empty, Nat.cast_zero] at hcard
  have : (0 : ℝ) < β * N := mul_pos hβ (by exact_mod_cast hN)
  linarith

end Funktor.Open.P71
