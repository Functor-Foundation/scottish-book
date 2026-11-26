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
import Funktor.Open.P71.Necessity

/-!
# Scottish Book Problem 71: Coquet's condition is sufficient, and the characterisation

Coquet's Théorème 2 [Co86]: a permutation `f` of `ℕ` that satisfies `CoquetCondition` does not
preserve densities. This file proves it in the form needed for Problem 71 (the image of some set
with a density has no density at all), and combines it with `Necessity.lean`:

* `coquet`: the statement `scottish_book_71.variants.coquet`.
* `preservesDensity_iff`: `PreservesDensity f ↔ ¬ CoquetCondition f`; `answer_eq`: the same as an
  equality of sets, in the shape of `scottish_book_71`.
* `same_density`: the statement `scottish_book_71.variants.same_density` (Nathanson and Parikh),
  obtained here as a corollary of the two directions.

The proof follows Coquet's construction with one change that avoids the theorem of Nathanson and
Parikh. With `E_N = {n | f n < N}` choose stages `k = 0, 1, …`: numbers `N_k`, sets `Q_k` of at
least `(β / 2) N_k` points outside `E_{N_k}` and injections `φ_k : Q_k → E_{N_k}` with
`|p - φ_k p| ≤ p / (k + 2)`, every stage lying above everything that belongs to earlier stages
(above `T_k`, a bound for `E_{N_{k-1}}`) and with `T_k + 1 ≤ (β / 8) N_k` (`exists_stages`). Let
`C` be the union of the `Q_k` over *even* `k` and `S` the union of their images. The counting
functions of `C` and `S` differ by `o(n)` (`balanced`), so `B = C ∪ H` and `A = S ∪ H` both have
density `1 / 2`, where `H` consists of every second point outside `C ∪ S` (`hasDensity_half`).
Now `#(A ∩ E_{N_k}) - #(B ∩ E_{N_k}) = #(S ∩ E_{N_k}) - #(C ∩ E_{N_k})` is at least
`(3 β / 8) N_k` for even `k` and at most `(β / 8) N_k` in absolute value for odd `k`, so the
images of `A` and `B` cannot both have a density.
-/

open Filter Topology Finset

namespace Funktor.Open.P71

open ScottishBook71

/- ### Counting -/

open Classical in
theorem cnt_succ (A : Set ℕ) (n : ℕ) :
    cnt A (n + 1) = cnt A n + if n ∈ A then 1 else 0 := by
  unfold cnt
  rw [range_add_one, filter_insert]
  split_ifs with h
  · rw [card_insert_of_notMem (by simp)]
  · rfl

open Classical in
/-- The number of elements of `X` in the finite set `E`. -/
noncomputable def cntIn (E : Finset ℕ) (X : Set ℕ) : ℕ := #{i ∈ E | i ∈ X}

theorem cnt_eq_cntIn (X : Set ℕ) (n : ℕ) : cnt X n = cntIn (range n) X := rfl

theorem cntIn_union (E : Finset ℕ) {X Y : Set ℕ} (h : Disjoint X Y) :
    cntIn E (X ∪ Y) = cntIn E X + cntIn E Y := by
  classical
  unfold cntIn
  rw [← card_union_of_disjoint]
  · congr 1
    ext i
    simp only [mem_filter, mem_union, Set.mem_union]
    tauto
  · rw [disjoint_left]
    intro i hx hy
    exact Set.disjoint_left.1 h (mem_filter.1 hx).2 (mem_filter.1 hy).2

theorem cnt_union (n : ℕ) {X Y : Set ℕ} (h : Disjoint X Y) :
    cnt (X ∪ Y) n = cnt X n + cnt Y n :=
  cntIn_union (range n) h

theorem cntIn_le {E : Finset ℕ} {X : Set ℕ} {t : ℕ} (h : ∀ i ∈ E, i ∈ X → i < t) :
    cntIn E X ≤ t := by
  classical
  unfold cntIn
  refine (card_le_card (t := range t) ?_).trans (by simp)
  intro i hi
  rw [mem_filter] at hi
  exact mem_range.2 (h i hi.1 hi.2)

theorem le_cntIn {E : Finset ℕ} {X : Set ℕ} (Q : Finset ℕ) (g : ℕ → ℕ) (hg : Set.InjOn g Q)
    (h : ∀ p ∈ Q, g p ∈ E ∧ g p ∈ X) : #Q ≤ cntIn E X := by
  classical
  unfold cntIn
  rw [← card_image_of_injOn hg]
  refine card_le_card ?_
  intro x hx
  rw [mem_image] at hx
  obtain ⟨p, hp, rfl⟩ := hx
  rw [mem_filter]
  exact h p hp

theorem cnt_compl (X : Set ℕ) (n : ℕ) : cnt X n + cnt Xᶜ n = n := by
  rw [← cnt_union n disjoint_compl_right, Set.union_compl_self]
  simp [cnt]

theorem mem_image_symm (f : Equiv.Perm ℕ) (N i : ℕ) :
    i ∈ (range N).image f.symm ↔ f i < N := by
  rw [mem_image]
  constructor
  · rintro ⟨a, ha, rfl⟩
    simpa using ha
  · intro h
    exact ⟨f i, mem_range.2 h, by simp⟩

/-- The number of elements of `f '' X` below `N` is the number of elements of `X` in
`E_N = {i | f i < N}`. -/
theorem cnt_image (f : Equiv.Perm ℕ) (X : Set ℕ) (N : ℕ) :
    cnt (f '' X) N = cntIn ((range N).image f.symm) X := by
  classical
  unfold cnt cntIn
  symm
  refine card_bij (fun i _ => f i) ?_ ?_ ?_
  · intro i hi
    rw [mem_filter] at hi ⊢
    exact ⟨mem_range.2 ((mem_image_symm f N i).1 hi.1), i, hi.2, rfl⟩
  · intro a _ b _ h
    exact f.injective h
  · intro j hj
    rw [mem_filter] at hj
    obtain ⟨hj1, a, ha, rfl⟩ := hj
    exact ⟨a, mem_filter.2 ⟨(mem_image_symm f N a).2 (mem_range.1 hj1), ha⟩, rfl⟩

/- ### Every second point of the complement -/

/-- The points outside `X` that have an even number of points outside `X` below them. -/
def halfSet (X : Set ℕ) : Set ℕ := {m | m ∉ X ∧ Even (cnt Xᶜ m)}

theorem two_mul_cnt_halfSet (X : Set ℕ) (n : ℕ) :
    2 * cnt (halfSet X) n = cnt Xᶜ n + cnt Xᶜ n % 2 := by
  induction n with
  | zero => simp [cnt]
  | succ n ih =>
    rw [cnt_succ, cnt_succ]
    by_cases hx : n ∈ X
    · have h1 : n ∉ halfSet X := fun h => h.1 hx
      have h2 : n ∉ Xᶜ := fun h => h hx
      rw [if_neg h1, if_neg h2]
      simpa using ih
    · have h2 : n ∈ Xᶜ := hx
      rw [if_pos h2]
      by_cases he : Even (cnt Xᶜ n)
      · have h1 : n ∈ halfSet X := ⟨hx, he⟩
        rw [if_pos h1]
        have := Nat.even_iff.1 he
        omega
      · have h1 : n ∉ halfSet X := fun h => he h.2
        rw [if_neg h1]
        have := Nat.odd_iff.1 (Nat.not_even_iff_odd.1 he)
        omega

/-- If the counting functions of two disjoint sets `C`, `S` differ by `o(n)`, then `C` together
with every second point outside `C ∪ S` has density `1 / 2`. -/
theorem hasDensity_half {C S : Set ℕ} (hCS : Disjoint C S)
    (hbal : Tendsto (fun n : ℕ => ((cnt C n : ℝ) - cnt S n) / n) atTop (𝓝 0)) :
    (C ∪ halfSet (C ∪ S)).HasDensity (1 / 2) := by
  have hCH : Disjoint C (halfSet (C ∪ S)) :=
    Set.disjoint_left.2 fun x hx h => h.1 (Or.inl hx)
  have key : ∀ n, 2 * cnt (C ∪ halfSet (C ∪ S)) n + cnt S n =
      n + cnt C n + cnt (C ∪ S)ᶜ n % 2 := by
    intro n
    have h1 := cnt_union n hCH
    have h2 := two_mul_cnt_halfSet (C ∪ S) n
    have h3 := cnt_compl (C ∪ S) n
    have h4 := cnt_union n hCS
    omega
  have hδ : Tendsto (fun n : ℕ => ((cnt (C ∪ S)ᶜ n % 2 : ℕ) : ℝ) / (2 * n)) atTop (𝓝 0) := by
    refine squeeze_zero (fun n => by positivity) (fun n => ?_)
      (tendsto_const_div_atTop_nhds_zero_nat 1)
    rcases Nat.eq_zero_or_pos n with rfl | hn
    · simp
    · have hnr : (0 : ℝ) < n := by exact_mod_cast hn
      have hd : ((cnt (C ∪ S)ᶜ n % 2 : ℕ) : ℝ) ≤ 1 := by
        exact_mod_cast Nat.lt_succ_iff.1 (Nat.mod_lt _ (by norm_num))
      rw [div_le_div_iff₀ (by positivity) hnr]
      nlinarith
  have hlim := ((tendsto_const_nhds (x := (1 / 2 : ℝ))).add (hbal.const_mul (1 / 2))).add hδ
  rw [mul_zero, add_zero, add_zero] at hlim
  rw [Set.HasDensity]
  refine hlim.congr' ?_
  filter_upwards [eventually_ge_atTop 1] with n hn
  rw [partialDensity_eq]
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn
  have hk : (2 * cnt (C ∪ halfSet (C ∪ S)) n : ℝ) + cnt S n =
      n + cnt C n + ((cnt (C ∪ S)ᶜ n % 2 : ℕ) : ℝ) := by exact_mod_cast key n
  field_simp
  linarith

/- ### Matched sets have balanced counting functions -/

theorem close_mono {p q K m : ℕ} (hm : m ≤ K) (h : q * K ≤ p * K + p) :
    q * m ≤ p * m + p := by
  rcases le_total q p with hqp | hpq
  · exact (Nat.mul_le_mul_right m hqp).trans (Nat.le_add_right _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hpq
    have h1 : d * m ≤ d * K := Nat.mul_le_mul_left d hm
    rw [Nat.add_mul] at h ⊢
    omega

theorem close_mono' {p q K m : ℕ} (hm : m ≤ K) (h : p * K ≤ q * K + p) :
    p * m ≤ q * m + p := by
  rcases le_total p q with hpq | hqp
  · exact (Nat.mul_le_mul_right m hpq).trans (Nat.le_add_right _ _)
  · obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hqp
    have h1 : d * m ≤ d * K := Nat.mul_le_mul_left d hm
    rw [Nat.add_mul] at h ⊢
    omega

/-- If `Φ` is injective on `C` and moves every `p ≥ p₀` of `C` by at most `p / m`, then the
counting functions of `C` and `Φ '' C` differ by at most `p₀ + n / m`. -/
theorem balanced_nat {C : Set ℕ} {Φ : ℕ → ℕ} (hinj : Set.InjOn Φ C) {m p₀ : ℕ} (hm : 0 < m)
    (hclose : ∀ p ∈ C, p₀ ≤ p → Φ p * m ≤ p * m + p ∧ p * m ≤ Φ p * m + p) (n : ℕ) :
    cnt C n ≤ cnt (Φ '' C) n + (p₀ + n / m) ∧ cnt (Φ '' C) n ≤ cnt C n + (p₀ + n / m) := by
  classical
  obtain ⟨w, hw⟩ : ∃ w, w = n / m := ⟨_, rfl⟩
  rw [← hw]
  have hdiv : w ≤ n := hw ▸ Nat.div_le_self n m
  have hqm : ∀ t, t * m ≤ n → t ≤ w := fun t ht => hw ▸ (Nat.le_div_iff_mul_le hm).2 ht
  have hwin : #(range p₀ ∪ Ico (n - w) n) ≤ p₀ + w := by
    refine (card_union_le _ _).trans ?_
    rw [card_range, Nat.card_Ico]
    omega
  have himg : #((range p₀).image Φ ∪ Ico (n - w) n) ≤ p₀ + w := by
    refine (card_union_le _ _).trans ?_
    have := card_image_le (s := range p₀) (f := Φ)
    rw [card_range] at this
    rw [Nat.card_Ico]
    omega
  constructor
  · have hsplit := card_filter_add_card_filter_not (s := {p ∈ range n | p ∈ C})
      (fun p => Φ p < n)
    have h1 : #{p ∈ {p ∈ range n | p ∈ C} | Φ p < n} ≤ cnt (Φ '' C) n := by
      unfold cnt
      refine card_le_card_of_injOn Φ ?_ ?_
      · intro p hp
        rw [mem_coe, mem_filter, mem_filter] at hp
        rw [mem_coe, mem_filter, mem_range]
        exact ⟨hp.2, p, hp.1.2, rfl⟩
      · intro a ha b hb hab
        rw [mem_coe, mem_filter, mem_filter] at ha hb
        exact hinj ha.1.2 hb.1.2 hab
    have h2 : #{p ∈ {p ∈ range n | p ∈ C} | ¬ Φ p < n} ≤ p₀ + w := by
      refine (card_le_card ?_).trans hwin
      intro p hp
      simp only [mem_filter, mem_range, not_lt] at hp
      obtain ⟨⟨hpn, hpC⟩, hnΦ⟩ := hp
      rw [mem_union, mem_range, mem_Ico]
      rcases lt_or_ge p p₀ with h | h
      · exact Or.inl h
      · right
        have h3 := (hclose p hpC h).1
        have h4 : n * m ≤ Φ p * m := Nat.mul_le_mul_right m hnΦ
        have h5 : (n - p) * m ≤ n := by
          rw [Nat.sub_mul]
          omega
        have h6 : n - p ≤ w := hqm _ h5
        omega
    unfold cnt at h1 ⊢
    omega
  · have hψ : ∀ q ∈ Φ '' C, Function.invFunOn Φ C q ∈ C ∧ Φ (Function.invFunOn Φ C q) = q :=
      fun q hq => ⟨Function.invFunOn_mem hq, Function.invFunOn_eq hq⟩
    have hsplit := card_filter_add_card_filter_not (s := {q ∈ range n | q ∈ Φ '' C})
      (fun q => Function.invFunOn Φ C q < n)
    have h1 : #{q ∈ {q ∈ range n | q ∈ Φ '' C} | Function.invFunOn Φ C q < n} ≤ cnt C n := by
      unfold cnt
      refine card_le_card_of_injOn (Function.invFunOn Φ C) ?_ ?_
      · intro q hq
        rw [mem_coe, mem_filter, mem_filter] at hq
        rw [mem_coe, mem_filter, mem_range]
        exact ⟨hq.2, (hψ q hq.1.2).1⟩
      · intro a ha b hb hab
        rw [mem_coe, mem_filter, mem_filter] at ha hb
        rw [← (hψ a ha.1.2).2, ← (hψ b hb.1.2).2, hab]
    have h2 : #{q ∈ {q ∈ range n | q ∈ Φ '' C} | ¬ Function.invFunOn Φ C q < n} ≤
        p₀ + w := by
      refine (card_le_card ?_).trans himg
      intro q hq
      simp only [mem_filter, mem_range, not_lt] at hq
      obtain ⟨⟨hqn, hqC⟩, hnψ⟩ := hq
      obtain ⟨hpC, hpq⟩ := hψ q hqC
      generalize Function.invFunOn Φ C q = p at hnψ hpC hpq
      rw [mem_union, mem_image, mem_Ico]
      rcases lt_or_ge p p₀ with h | h
      · exact Or.inl ⟨p, mem_range.2 h, hpq⟩
      · right
        have h3 := (hclose p hpC h).2
        rw [hpq] at h3
        obtain ⟨m', rfl⟩ : ∃ m', m = m' + 1 := ⟨m - 1, by omega⟩
        have h4 : n * m' ≤ p * m' := Nat.mul_le_mul_right m' hnψ
        have h5 : (n - q) * (m' + 1) ≤ n := by
          rw [Nat.sub_mul, Nat.mul_succ, Nat.mul_succ]
          rw [Nat.mul_succ, Nat.mul_succ] at h3
          omega
        have h6 : n - q ≤ w := hqm _ h5
        omega
    unfold cnt at h1 ⊢
    omega

theorem balanced {C : Set ℕ} {Φ : ℕ → ℕ} (hinj : Set.InjOn Φ C)
    (hclose : ∀ m : ℕ, ∃ p₀, ∀ p ∈ C, p₀ ≤ p → Φ p * m ≤ p * m + p ∧ p * m ≤ Φ p * m + p) :
    Tendsto (fun n : ℕ => ((cnt C n : ℝ) - cnt (Φ '' C) n) / n) atTop (𝓝 0) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨m, hm⟩ := exists_nat_gt (2 / ε)
  have hmpos : (0 : ℝ) < m := lt_trans (by positivity) hm
  have hm' : 0 < m := by exact_mod_cast hmpos
  obtain ⟨p₀, hp₀⟩ := hclose m
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (2 * p₀ / ε)
  refine ⟨max n₀ 1, fun n hn => ?_⟩
  have hn1 : 1 ≤ n := (le_max_right _ _).trans hn
  have hn0 : n₀ ≤ n := (le_max_left _ _).trans hn
  obtain ⟨h1, h2⟩ := balanced_nat hinj hm' hp₀ n
  have hnr : (0 : ℝ) < n := by exact_mod_cast hn1
  have hdiv : ((n / m : ℕ) : ℝ) ≤ n / m := Nat.cast_div_le
  have h1' : (cnt C n : ℝ) ≤ cnt (Φ '' C) n + (p₀ + (n / m : ℕ)) := by exact_mod_cast h1
  have h2' : (cnt (Φ '' C) n : ℝ) ≤ cnt C n + (p₀ + (n / m : ℕ)) := by exact_mod_cast h2
  rw [Real.dist_eq, sub_zero, abs_div, abs_of_pos hnr, div_lt_iff₀ hnr, abs_lt]
  have e1 : 2 * (p₀ : ℝ) < ε * n := by
    rw [div_lt_iff₀ hε] at hn₀
    have h3 : (n₀ : ℝ) ≤ n := by exact_mod_cast hn0
    have h4 := mul_le_mul_of_nonneg_right h3 hε.le
    linarith
  have e2 : (n : ℝ) / m < ε * n / 2 := by
    rw [div_lt_iff₀ hε] at hm
    rw [div_lt_div_iff₀ hmpos (by norm_num)]
    have h4 := mul_lt_mul_of_pos_left hm hnr
    linarith
  constructor <;> linarith

/- ### The stages -/

/-- One stage of the construction, extracted from Coquet's condition. -/
theorem stage {f : Equiv.Perm ℕ} {β : ℝ} (hβ : 0 < β)
    (hC : ∀ α : ℝ, 0 < α → ∃ᶠ N : ℕ in atTop, ∃ (P : Finset ℕ) (φ : ℕ → ℕ),
      β * N ≤ P.card ∧ Set.InjOn φ P ∧ ∀ p ∈ P,
        N ≤ f p ∧ (∃ a, a ≤ p ∧ f a < N) ∧ (∃ b, p ≤ b ∧ f b < N) ∧ f (φ p) < N ∧
          |(p : ℝ) - φ p| ≤ α * p)
    (m T M : ℕ) (hm : 2 ≤ m) :
    ∃ s : ℕ × Finset ℕ × (ℕ → ℕ), M < s.1 ∧ (T : ℝ) + 1 ≤ β / 8 * s.1 ∧
      Set.InjOn s.2.2 s.2.1 ∧ β / 2 * s.1 ≤ #s.2.1 ∧
      ∀ p ∈ s.2.1, T < p ∧ T < s.2.2 p ∧ s.1 ≤ f p ∧ (∃ b, p ≤ b ∧ f b < s.1) ∧
        f (s.2.2 p) < s.1 ∧ s.2.2 p * m ≤ p * m + p ∧ p * m ≤ s.2.2 p * m + p := by
  classical
  have hmr : (0 : ℝ) < m := by exact_mod_cast (by omega : 0 < m)
  have hev : ∀ᶠ N : ℕ in atTop, M < N ∧ 8 * ((T : ℝ) + 1) / β ≤ N := by
    filter_upwards [eventually_gt_atTop M, eventually_ge_atTop ⌈8 * ((T : ℝ) + 1) / β⌉₊]
      with N h1 h2
    exact ⟨h1, (Nat.le_ceil _).trans (by exact_mod_cast h2)⟩
  obtain ⟨N, ⟨P, φ, hcard, hinj, hP⟩, hMN, hNbig⟩ :=
    ((hC (1 / m) (by positivity)).and_eventually hev).exists
  rw [div_le_iff₀ hβ] at hNbig
  refine ⟨⟨N, {p ∈ P | 2 * T + 2 ≤ p}, φ⟩, hMN, by linarith,
    hinj.mono (by exact_mod_cast filter_subset _ P), ?_, ?_⟩
  · have hsplit := card_filter_add_card_filter_not (s := P) (fun p => 2 * T + 2 ≤ p)
    have hrest : #{p ∈ P | ¬ 2 * T + 2 ≤ p} ≤ 2 * T + 2 := by
      have : {p ∈ P | ¬ 2 * T + 2 ≤ p} ⊆ range (2 * T + 2) := by
        intro p hp
        rw [mem_filter] at hp
        rw [mem_range]
        omega
      simpa using card_le_card this
    have h1 : (#P : ℝ) ≤ #{p ∈ P | 2 * T + 2 ≤ p} + (2 * T + 2) := by
      have : #P ≤ #{p ∈ P | 2 * T + 2 ≤ p} + (2 * T + 2) := by omega
      exact_mod_cast this
    show β / 2 * (N : ℝ) ≤ (#{p ∈ P | 2 * T + 2 ≤ p} : ℝ)
    linarith
  · intro p hp
    change p ∈ {p ∈ P | 2 * T + 2 ≤ p} at hp
    rw [mem_filter] at hp
    obtain ⟨hpP, hpT⟩ := hp
    obtain ⟨h1, -, h3, h4, h5⟩ := hP p hpP
    show T < p ∧ T < φ p ∧ N ≤ f p ∧ (∃ b, p ≤ b ∧ f b < N) ∧ f (φ p) < N ∧
      φ p * m ≤ p * m + p ∧ p * m ≤ φ p * m + p
    obtain ⟨h6, h7⟩ := abs_le.1 h5
    have hpr : (0 : ℝ) ≤ p := Nat.cast_nonneg p
    have hone : 1 / (m : ℝ) * p * m = p := by field_simp
    have h8 : ((φ p : ℕ) : ℝ) * m ≤ p * m + p := by
      have := mul_le_mul_of_nonneg_right h6 hmr.le
      linarith
    have h9 : (p : ℝ) * m ≤ (φ p : ℕ) * m + p := by
      have := mul_le_mul_of_nonneg_right h7 hmr.le
      linarith
    have h10 : 1 / (m : ℝ) ≤ 1 / 2 :=
      one_div_le_one_div_of_le (by norm_num) (by exact_mod_cast hm)
    have h11 : 1 / (m : ℝ) * p ≤ 1 / 2 * p := mul_le_mul_of_nonneg_right h10 hpr
    have h12 : (2 * (T : ℝ) + 2) ≤ p := by exact_mod_cast hpT
    have h13 : (T : ℝ) < (φ p : ℕ) := by linarith
    exact ⟨by omega, by exact_mod_cast h13, h1, h3, h4, by exact_mod_cast h8,
      by exact_mod_cast h9⟩

/-- The sequence of stages. -/
theorem exists_stages {f : Equiv.Perm ℕ} {β : ℝ} (hβ : 0 < β)
    (hC : ∀ α : ℝ, 0 < α → ∃ᶠ N : ℕ in atTop, ∃ (P : Finset ℕ) (φ : ℕ → ℕ),
      β * N ≤ P.card ∧ Set.InjOn φ P ∧ ∀ p ∈ P,
        N ≤ f p ∧ (∃ a, a ≤ p ∧ f a < N) ∧ (∃ b, p ≤ b ∧ f b < N) ∧ f (φ p) < N ∧
          |(p : ℝ) - φ p| ≤ α * p) :
    ∃ (N T : ℕ → ℕ) (Q : ℕ → Finset ℕ) (φ : ℕ → ℕ → ℕ),
      StrictMono N ∧ Monotone T ∧ (∀ k b, f b < N k → b ≤ T (k + 1)) ∧
      (∀ k, (T k : ℝ) + 1 ≤ β / 8 * N k) ∧ (∀ k, Set.InjOn (φ k) (Q k)) ∧
      (∀ k, β / 2 * N k ≤ #(Q k)) ∧
      ∀ k, ∀ p ∈ Q k, T k < p ∧ T k < φ k p ∧ N k ≤ f p ∧ p ≤ T (k + 1) ∧ φ k p ≤ T (k + 1) ∧
        f (φ k p) < N k ∧ φ k p * (k + 2) ≤ p * (k + 2) + p ∧
        p * (k + 2) ≤ φ k p * (k + 2) + p := by
  choose F hF using fun x : ℕ × ℕ × ℕ => stage hβ hC (x.1 + 2) x.2.1 x.2.2 (by omega)
  obtain ⟨top, htopdef⟩ : ∃ top : ℕ → ℕ, top = fun N => (range N).sup f.symm := ⟨_, rfl⟩
  have htop : ∀ N b, f b < N → b ≤ top N := by
    intro N b h
    have := Finset.le_sup (f := f.symm) (mem_range.2 h)
    rw [htopdef]
    simpa using this
  have htopmono : ∀ N N', N ≤ N' → top N ≤ top N' := by
    intro N N' h
    rw [htopdef]
    exact Finset.sup_mono (range_subset_range.2 h)
  obtain ⟨seq, h0, hs⟩ : ∃ seq : ℕ → ℕ × Finset ℕ × (ℕ → ℕ), seq 0 = F (0, 0, 0) ∧
      ∀ k, seq (k + 1) = F (k + 1, top (seq k).1, (seq k).1) :=
    ⟨fun k => Nat.rec (F (0, 0, 0)) (fun k s => F (k + 1, top s.1, s.1)) k, rfl, fun k => rfl⟩
  obtain ⟨T, hT0, hTs⟩ : ∃ T : ℕ → ℕ, T 0 = 0 ∧ ∀ k, T (k + 1) = top (seq k).1 :=
    ⟨fun k => Nat.casesOn k 0 fun j => top (seq j).1, rfl, fun k => rfl⟩
  have hspec : ∀ k, ∃ M, seq k = F (k, T k, M) := by
    intro k
    cases k with
    | zero => exact ⟨0, by rw [h0, hT0]⟩
    | succ k => exact ⟨(seq k).1, by rw [hs, hTs]⟩
  have hlt : ∀ k, (seq k).1 < (seq (k + 1)).1 := by
    intro k
    have := (hF (k + 1, top (seq k).1, (seq k).1)).1
    rw [← hs k] at this
    exact this
  have hN : StrictMono fun k => (seq k).1 := strictMono_nat_of_lt_succ hlt
  have hT : Monotone T := by
    refine monotone_nat_of_le_succ fun k => ?_
    cases k with
    | zero => rw [hT0]; exact Nat.zero_le _
    | succ k =>
      rw [hTs, hTs]
      exact htopmono _ _ (hlt k).le
  refine ⟨fun k => (seq k).1, T, fun k => (seq k).2.1, fun k => (seq k).2.2, hN, hT, ?_, ?_, ?_,
    ?_, ?_⟩
  · intro k b hb
    rw [hTs]
    exact htop _ b hb
  · intro k
    obtain ⟨M, hM⟩ := hspec k
    have := (hF (k, T k, M)).2.1
    rw [← hM] at this
    exact this
  · intro k
    obtain ⟨M, hM⟩ := hspec k
    have := (hF (k, T k, M)).2.2.1
    rw [← hM] at this
    exact this
  · intro k
    obtain ⟨M, hM⟩ := hspec k
    have := (hF (k, T k, M)).2.2.2.1
    rw [← hM] at this
    exact this
  · intro k p hp
    obtain ⟨M, hM⟩ := hspec k
    have := (hF (k, T k, M)).2.2.2.2
    rw [← hM] at this
    obtain ⟨a1, a2, a3, ⟨b, hb1, hb2⟩, a5, a6, a7⟩ := this p hp
    refine ⟨a1, a2, a3, ?_, ?_, a5, a6, a7⟩
    · rw [hTs]
      exact hb1.trans (htop _ b hb2)
    · rw [hTs]
      exact htop _ _ a5

/- ### Coquet's theorem and the characterisation -/

/-- **Coquet's Théorème 2**, in the form needed for Problem 71: a permutation satisfying Coquet's
condition maps some set of density `1 / 2` onto a set without a density. This is the statement
`scottish_book_71.variants.coquet`. -/
theorem coquet : type_of% @scottish_book_71.variants.coquet := by
  classical
  rintro f ⟨β, hβ, hC⟩
  obtain ⟨N, T, Q, φ, hN, hT, htop, hTN, hinj, hQ, hst⟩ := exists_stages hβ hC
  have huniq : ∀ {j k x : ℕ}, T j < x → x ≤ T (j + 1) → T k < x → x ≤ T (k + 1) → j = k := by
    intro j k x h1 h2 h3 h4
    by_contra hne
    rcases Nat.lt_or_gt_of_ne hne with h | h
    · have := hT (show j + 1 ≤ k by omega)
      omega
    · have := hT (show k + 1 ≤ j by omega)
      omega
  obtain ⟨Φ, hΦ⟩ : ∃ Φ : ℕ → ℕ, ∀ k, ∀ p ∈ Q k, Φ p = φ k p := by
    refine ⟨fun p => if h : ∃ k, p ∈ Q k then φ h.choose p else 0, fun k p hp => ?_⟩
    have h : ∃ k, p ∈ Q k := ⟨k, hp⟩
    have hk : h.choose = k := by
      obtain ⟨a1, -, -, a4, -⟩ := hst _ p h.choose_spec
      obtain ⟨b1, -, -, b4, -⟩ := hst k p hp
      exact huniq a1 a4 b1 b4
    show (if h : ∃ k, p ∈ Q k then φ h.choose p else 0) = φ k p
    rw [dif_pos h, hk]
  obtain ⟨Cs, hCs⟩ : ∃ Cs : Set ℕ, Cs = {p | ∃ k, Even k ∧ p ∈ Q k} := ⟨_, rfl⟩
  have hmemC : ∀ p, p ∈ Cs ↔ ∃ k, Even k ∧ p ∈ Q k := fun p => by rw [hCs]; rfl
  have hΦinj : Set.InjOn Φ Cs := by
    intro p hp p' hp' h
    obtain ⟨k, -, hp⟩ := (hmemC p).1 hp
    obtain ⟨k', -, hp'⟩ := (hmemC p').1 hp'
    rw [hΦ k p hp, hΦ k' p' hp'] at h
    obtain ⟨-, a2, -, -, a5, -⟩ := hst k p hp
    obtain ⟨-, b2, -, -, b5, -⟩ := hst k' p' hp'
    rw [← h] at b2 b5
    have hkk : k = k' := huniq a2 a5 b2 b5
    subst hkk
    exact hinj k hp hp' h
  have hdisj : Disjoint Cs (Φ '' Cs) := by
    rw [Set.disjoint_left]
    rintro x hx ⟨p', hp', rfl⟩
    obtain ⟨k, -, hx⟩ := (hmemC _).1 hx
    obtain ⟨k', -, hp'⟩ := (hmemC p').1 hp'
    rw [hΦ k' p' hp'] at hx
    obtain ⟨a1, -, a3, a4, -⟩ := hst k _ hx
    obtain ⟨-, b2, -, -, b5, b6, -⟩ := hst k' p' hp'
    have hkk : k = k' := huniq a1 a4 b2 b5
    subst hkk
    omega
  have hclose : ∀ m : ℕ, ∃ p₀, ∀ p ∈ Cs, p₀ ≤ p →
      Φ p * m ≤ p * m + p ∧ p * m ≤ Φ p * m + p := by
    intro m
    refine ⟨T m + 1, fun p hp hp0 => ?_⟩
    obtain ⟨k, -, hp⟩ := (hmemC p).1 hp
    obtain ⟨-, -, -, a4, -, -, a7, a8⟩ := hst k p hp
    rw [hΦ k p hp]
    have hkm : m ≤ k + 2 := by
      by_contra hlt
      have := hT (show k + 1 ≤ m by omega)
      omega
    exact ⟨close_mono hkm a7, close_mono' hkm a8⟩
  have hbal := balanced hΦinj hclose
  have hbal' : Tendsto (fun n : ℕ => ((cnt (Φ '' Cs) n : ℝ) - cnt Cs n) / n) atTop (𝓝 0) := by
    have := hbal.neg
    rw [neg_zero] at this
    exact this.congr fun n => by ring
  have hB := hasDensity_half hdisj hbal
  have hA := hasDensity_half hdisj.symm hbal'
  rw [Set.union_comm (Φ '' Cs) Cs] at hA
  obtain ⟨H, hHdef⟩ : ∃ H : Set ℕ, H = halfSet (Cs ∪ Φ '' Cs) := ⟨_, rfl⟩
  rw [← hHdef] at hA hB
  have hCH : Disjoint Cs H := by
    rw [hHdef]
    exact Set.disjoint_left.2 fun x hx h => h.1 (Or.inl hx)
  have hSH : Disjoint (Φ '' Cs) H := by
    rw [hHdef]
    exact Set.disjoint_left.2 fun x hx h => h.1 (Or.inr hx)
  intro hpres
  obtain ⟨d₁, hd₁⟩ := hpres _ ⟨_, hB⟩
  obtain ⟨d₂, hd₂⟩ := hpres _ ⟨_, hA⟩
  -- counts in `E k = {i | f i < N k}`
  have heC : ∀ k, cntIn ((range (N k)).image f.symm) Cs ≤ T k + 1 := by
    intro k
    refine cntIn_le fun i hfi hiC => ?_
    · rw [mem_image_symm] at hfi
      obtain ⟨j, -, hij⟩ := (hmemC i).1 hiC
      obtain ⟨-, -, a3, a4, -⟩ := hst j i hij
      have hjk : j < k := by
        by_contra hjk
        have := hN.monotone (not_lt.1 hjk)
        omega
      have := hT (show j + 1 ≤ k by omega)
      omega
  have heS_odd : ∀ k, ¬ Even k → cntIn ((range (N k)).image f.symm) (Φ '' Cs) ≤ T k + 1 := by
    intro k hk
    refine cntIn_le fun i hfi hiS => ?_
    · rw [mem_image_symm] at hfi
      obtain ⟨p, hpC, rfl⟩ := hiS
      obtain ⟨j, hj, hpj⟩ := (hmemC p).1 hpC
      rw [hΦ j p hpj] at hfi ⊢
      obtain ⟨-, a2, -, -, a5, -⟩ := hst j p hpj
      have h1 := htop k _ hfi
      have hjk : j < k := by
        by_contra hjk
        have hne : j ≠ k := fun h => hk (h ▸ hj)
        have := hT (show k + 1 ≤ j by omega)
        omega
      have := hT (show j + 1 ≤ k by omega)
      omega
  have heS_even : ∀ k, Even k → #(Q k) ≤ cntIn ((range (N k)).image f.symm) (Φ '' Cs) := by
    intro k hk
    refine le_cntIn (Q k) (φ k) (hinj k) fun p hp => ?_
    obtain ⟨-, -, -, -, -, a6, -⟩ := hst k p hp
    exact ⟨(mem_image_symm f (N k) _).2 a6, p, (hmemC p).2 ⟨k, hk, hp⟩, hΦ k p hp⟩
  have hNpos : ∀ k, (0 : ℝ) < N k := by
    intro k
    have h1 := hTN k
    have h2 : (0 : ℝ) ≤ T k := Nat.cast_nonneg _
    by_contra h
    have h3 : (N k : ℝ) ≤ 0 := not_lt.1 h
    have h4 : β / 8 * (N k : ℝ) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (by positivity) h3
    linarith
  -- the difference of the two partial densities along `N k`
  have hdiff : ∀ k, (cnt (f '' (Φ '' Cs ∪ H)) (N k) : ℝ) / N k -
      (cnt (f '' (Cs ∪ H)) (N k) : ℝ) / N k =
      ((cntIn ((range (N k)).image f.symm) (Φ '' Cs) : ℝ) -
        cntIn ((range (N k)).image f.symm) Cs) / N k := by
    intro k
    rw [cnt_image, cnt_image, cntIn_union _ hSH, cntIn_union _ hCH]
    push_cast
    ring
  have hD : Tendsto (fun n : ℕ => (cnt (f '' (Φ '' Cs ∪ H)) n : ℝ) / n -
      (cnt (f '' (Cs ∪ H)) n : ℝ) / n) atTop (𝓝 (d₂ - d₁)) := by
    rw [Set.HasDensity] at hd₁ hd₂
    simp only [partialDensity_eq] at hd₁ hd₂
    exact hd₂.sub hd₁
  have hNt : Tendsto N atTop atTop := hN.tendsto_atTop
  have hodd : Tendsto (fun j : ℕ => N (2 * j + 1)) atTop atTop :=
    hNt.comp (tendsto_atTop_mono (fun j => show j ≤ 2 * j + 1 by omega) tendsto_id)
  have heven : Tendsto (fun j : ℕ => N (2 * j)) atTop atTop :=
    hNt.comp (tendsto_atTop_mono (fun j => show j ≤ 2 * j by omega) tendsto_id)
  have hle : |d₂ - d₁| ≤ β / 8 := by
    refine le_of_tendsto' (hD.comp hodd).abs fun j => ?_
    have hk : ¬ Even (2 * j + 1) := by simp
    have h1 := heC (2 * j + 1)
    have h2 := heS_odd (2 * j + 1) hk
    have h3 := hTN (2 * j + 1)
    have hp := hNpos (2 * j + 1)
    simp only [Function.comp_apply]
    rw [hdiff, abs_div, abs_of_pos hp, div_le_iff₀ hp, abs_le]
    have h1' : (cntIn ((range (N (2 * j + 1))).image f.symm) Cs : ℝ) ≤
        T (2 * j + 1) + 1 := by exact_mod_cast h1
    have h2' : (cntIn ((range (N (2 * j + 1))).image f.symm) (Φ '' Cs) : ℝ) ≤
        T (2 * j + 1) + 1 := by exact_mod_cast h2
    have h4 : (0 : ℝ) ≤ cntIn ((range (N (2 * j + 1))).image f.symm) Cs :=
      Nat.cast_nonneg _
    have h5 : (0 : ℝ) ≤ cntIn ((range (N (2 * j + 1))).image f.symm) (Φ '' Cs) :=
      Nat.cast_nonneg _
    constructor <;> linarith
  have hge : 3 * β / 8 ≤ d₂ - d₁ := by
    refine ge_of_tendsto' (hD.comp heven) fun j => ?_
    have hk : Even (2 * j) := even_two_mul j
    have h1 := heC (2 * j)
    have h2 := heS_even (2 * j) hk
    have h3 := hTN (2 * j)
    have h6 := hQ (2 * j)
    have hp := hNpos (2 * j)
    simp only [Function.comp_apply]
    rw [hdiff, le_div_iff₀ hp]
    have h1' : (cntIn ((range (N (2 * j))).image f.symm) Cs : ℝ) ≤ T (2 * j) + 1 := by
      exact_mod_cast h1
    have h2' : (#(Q (2 * j)) : ℝ) ≤
        cntIn ((range (N (2 * j))).image f.symm) (Φ '' Cs) := by exact_mod_cast h2
    linarith
  have := (abs_le.1 hle).2
  linarith

/-- **The characterisation.** A permutation of `ℕ` maps sets with a density onto sets with a
density if and only if it does not satisfy Coquet's condition. -/
theorem preservesDensity_iff (f : Equiv.Perm ℕ) : PreservesDensity f ↔ ¬ CoquetCondition f :=
  ⟨fun h hc => coquet f hc h, fun h => by
    by_contra hf
    exact h (coquet_converse f hf)⟩

/-- The set asked for in Problem 71 (`scottish_book_71`, with the answer placeholder replaced by
the set of permutations that do not satisfy Coquet's condition). -/
theorem answer_eq :
    {f : Equiv.Perm ℕ | PreservesDensity f} = {f : Equiv.Perm ℕ | ¬ CoquetCondition f} :=
  Set.ext preservesDensity_iff

/-- A permutation that maps sets with a density onto sets with a density preserves the value of
the density (Nathanson and Parikh); here a corollary of the two directions. This is the statement
`scottish_book_71.variants.same_density`. -/
theorem same_density : type_of% @scottish_book_71.variants.same_density := by
  intro f hf A d hA
  by_contra h
  exact (preservesDensity_iff f).1 hf (coquet_of_not_hasDensity f hA h)

end Funktor.Open.P71
