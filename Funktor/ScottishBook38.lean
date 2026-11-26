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
import FormalConjectures.ScottishBook.«38»
import FormalConjecturesForMathlib.Data.Nat.Choose.RatioBound

/-!
# Scottish Book Problem 38: random friendships

Proof of `ScottishBook38.scottish_book_38` (Erdős's answer: the limit is `1` for `k ≥ 2`). The
argument is Erdős's union bound over splits (Mauldin, 2nd ed., pp. 104–105); only the final
summation (`≤ 4 / N`) is ours (blueprint in the Funktor notes, outside this repository). A
disconnected friendship graph has a nonempty closed set `S` (no friendship crosses its boundary)
with `2 |S| ≤ N`. For `|S| = s` the number of assignments closing `S` is `C(s-1, k)^s C(N-s-1,
k)^(N-s)` out of `C(N-1, k)^N`; with `C(a, k) / C(b, k) ≤ (a / b)^k` and one term of the binomial
expansion of `(p + q)^N` this gives `C(N, s)` times that ratio at most `(s / N)^s ≤ (s / N)
2^(1-s)`, so `P(disconnected) ≤ 4 / N`.
-/

open Finset

namespace Funktor.ScottishBook38

open _root_.ScottishBook38

variable {N k : ℕ}

/-- The assignments are the choices of a `k`-subset of the other persons for each person. -/
lemma assignments_eq (N k : ℕ) :
    assignments N k = Fintype.piFinset fun i : Fin N ↦ (univ.erase i).powersetCard k := by
  ext f
  simp only [assignments, mem_filter, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard]
  refine forall_congr' fun i ↦ ?_
  constructor
  · rintro ⟨hc, hi⟩; exact ⟨fun j hj ↦ mem_erase.2 ⟨fun h ↦ hi (h ▸ hj), mem_univ _⟩, hc⟩
  · rintro ⟨hs, hc⟩; exact ⟨hc, fun h ↦ (mem_erase.1 (hs h)).1 rfl⟩

lemma card_assignments (N k : ℕ) : (assignments N k).card = (N - 1).choose k ^ N := by
  rw [assignments_eq, Fintype.card_piFinset]
  simp [card_powersetCard, card_erase_of_mem]

/-- `S` is closed for `f`: friendships never cross the boundary of `S`. -/
def Closed (S : Finset (Fin N)) (f : Fin N → Finset (Fin N)) : Prop :=
  ∀ i, ∀ j ∈ f i, (j ∈ S ↔ i ∈ S)

open Classical in
lemma card_closed (S : Finset (Fin N)) :
    ((assignments N k).filter (Closed S)).card =
      (S.card - 1).choose k ^ S.card * (N - S.card - 1).choose k ^ (N - S.card) := by
  have hset : (assignments N k).filter (Closed S) = Fintype.piFinset fun i : Fin N ↦
      ((if i ∈ S then S else Sᶜ).erase i).powersetCard k := by
    ext f
    simp only [mem_filter, assignments, mem_univ, true_and, Fintype.mem_piFinset, mem_powersetCard,
      Closed]
    constructor
    · rintro ⟨hf, hc⟩ i
      refine ⟨fun j hj ↦ mem_erase.2 ⟨fun h ↦ (hf i).2 (h ▸ hj), ?_⟩, (hf i).1⟩
      split_ifs with hi
      · exact (hc i j hj).2 hi
      · exact mem_compl.2 fun h ↦ hi ((hc i j hj).1 h)
    · intro h
      refine ⟨fun i ↦ ⟨(h i).2, fun hi ↦ (mem_erase.1 ((h i).1 hi)).1 rfl⟩, fun i j hj ↦ ?_⟩
      have := (mem_erase.1 ((h i).1 hj)).2
      split_ifs at this with hi
      · exact ⟨fun _ ↦ hi, fun _ ↦ this⟩
      · exact ⟨fun hjS ↦ absurd hjS (mem_compl.1 this), fun h' ↦ absurd h' hi⟩
  rw [hset, Fintype.card_piFinset]
  have hterm : ∀ i : Fin N, (((if i ∈ S then S else Sᶜ).erase i).powersetCard k).card =
      if i ∈ S then (S.card - 1).choose k else (N - S.card - 1).choose k := by
    intro i
    split_ifs with hi
    · rw [card_powersetCard, card_erase_of_mem hi]
    · rw [card_powersetCard, card_erase_of_mem (mem_compl.2 hi), card_compl, Fintype.card_fin]
  simp_rw [hterm]
  rw [prod_ite, prod_const, prod_const, filter_mem_eq_inter, univ_inter]
  congr 2
  rw [filter_not, filter_mem_eq_inter, univ_inter, card_sdiff_of_subset (subset_univ _),
    card_univ, Fintype.card_fin]

lemma closed_compl {S : Finset (Fin N)} {f : Fin N → Finset (Fin N)} (h : Closed S f) :
    Closed Sᶜ f := fun i j hj ↦ by simp only [mem_compl]; exact not_congr (h i j hj)

/-- A disconnected friendship graph has a nonempty closed set with at most half of the persons. -/
lemma exists_closed_of_not_connected {f : Fin N → Finset (Fin N)} (hf : f ∈ assignments N k)
    (hN : 0 < N) (hnc : ¬ (friendGraph f).Connected) :
    ∃ S : Finset (Fin N), S.Nonempty ∧ 2 * S.card ≤ N ∧ Closed S f := by
  classical
  have : Nonempty (Fin N) := ⟨⟨0, hN⟩⟩
  have hnp : ¬ (friendGraph f).Preconnected := fun h ↦ hnc ⟨h⟩
  simp only [SimpleGraph.Preconnected, not_forall] at hnp
  obtain ⟨v, w, hvw⟩ := hnp
  have hfi : ∀ i, i ∉ f i := fun i ↦ ((mem_filter.1 hf).2 i).2
  set C := univ.filter fun i ↦ (friendGraph f).Reachable v i
  have hC : Closed C f := by
    intro i j hj
    have hadj : (friendGraph f).Adj i j := by
      rw [friendGraph, SimpleGraph.fromRel_adj]
      exact ⟨fun h ↦ hfi i (h ▸ hj), Or.inl hj⟩
    simp only [C, mem_filter, mem_univ, true_and]
    exact ⟨fun h ↦ h.trans hadj.symm.reachable, fun h ↦ h.trans hadj.reachable⟩
  have hvC : v ∈ C := by simp [C]
  have hwC : w ∉ C := by simpa [C] using hvw
  have hle : C.card ≤ N := by simpa using C.card_le_univ
  have hsum : C.card + Cᶜ.card = N := by rw [card_compl, Fintype.card_fin]; omega
  by_cases h2 : 2 * C.card ≤ N
  · exact ⟨C, ⟨v, hvC⟩, h2, hC⟩
  · exact ⟨Cᶜ, ⟨w, mem_compl.2 hwC⟩, by omega, closed_compl hC⟩

open Classical in
/-- The union bound, grouped by the size of the closed set. -/
lemma card_not_connected_le (hN : 0 < N) :
    (((assignments N k).filter fun f ↦ ¬ (friendGraph f).Connected).card : ℝ) ≤
      ∑ s ∈ range (N + 1), if 1 ≤ s ∧ 2 * s ≤ N then
        (N.choose s : ℝ) * ((s - 1).choose k ^ s * (N - s - 1).choose k ^ (N - s) : ℕ) else 0 := by
  set P : Finset (Finset (Fin N)) := univ.filter fun S ↦ 1 ≤ S.card ∧ 2 * S.card ≤ N
  have hsub : (assignments N k).filter (fun f ↦ ¬ (friendGraph f).Connected) ⊆
      P.biUnion fun S ↦ (assignments N k).filter (Closed S) := by
    intro f hf
    obtain ⟨hfA, hnc⟩ := mem_filter.1 hf
    obtain ⟨S, hS, h2, hcl⟩ := exists_closed_of_not_connected hfA hN hnc
    exact mem_biUnion.2 ⟨S, mem_filter.2 ⟨mem_univ _, hS.card_pos, h2⟩, mem_filter.2 ⟨hfA, hcl⟩⟩
  have h1 := (card_le_card hsub).trans card_biUnion_le
  simp_rw [card_closed] at h1
  set F : ℕ → ℕ := fun m ↦ if 1 ≤ m ∧ 2 * m ≤ N then
    (m - 1).choose k ^ m * (N - m - 1).choose k ^ (N - m) else 0 with hFdef
  have h2 : (∑ S ∈ P, (S.card - 1).choose k ^ S.card * (N - S.card - 1).choose k ^ (N - S.card)) =
      ∑ S ∈ (univ : Finset (Fin N)).powerset, F S.card := by
    rw [powerset_univ, hFdef, ← sum_filter]
  have h3 : ∑ S ∈ (univ : Finset (Fin N)).powerset, F S.card =
      ∑ m ∈ range (N + 1), N.choose m • F m := by
    rw [sum_powerset_apply_card, card_univ, Fintype.card_fin]
  rw [h2, h3] at h1
  calc (((assignments N k).filter fun f ↦ ¬ (friendGraph f).Connected).card : ℝ)
      ≤ ((∑ m ∈ range (N + 1), N.choose m • F m : ℕ) : ℝ) := by
        exact_mod_cast h1
    _ = _ := by
        push_cast
        refine sum_congr rfl fun m _ ↦ ?_
        simp only [hFdef]
        split_ifs <;> simp

/-- `C(a, k) / C(b, k) ≤ (a / b)^k` for `a ≤ b`. -/
lemma choose_ratio_le {a b : ℕ} (hab : a ≤ b) (k : ℕ) (hb0 : 0 < b) (hb : 0 < b.choose k) :
    (a.choose k : ℝ) / b.choose k ≤ ((a : ℝ) / b) ^ k := by
  have hb' : (0 : ℝ) < b := by exact_mod_cast hb0
  rw [div_pow, div_le_div_iff₀ (by exact_mod_cast hb) (by positivity)]
  have h' : ((a.choose k * b ^ k : ℕ) : ℝ) ≤ ((b.choose k * a ^ k : ℕ) : ℝ) := by
    exact_mod_cast Nat.choose_mul_pow_le_choose_mul_pow hab k
  push_cast at h'
  linarith

/-- `∑_{s < M} s 2^(-s) ≤ 2`. -/
lemma sum_mul_half_pow_le (M : ℕ) : ∑ s ∈ range M, (s : ℝ) * (1 / 2) ^ s ≤ 2 := by
  have hr : ‖(1 / 2 : ℝ)‖ < 1 := by norm_num
  have hsum := tsum_coe_mul_geometric_of_norm_lt_one hr
  have hs : Summable fun n : ℕ ↦ (n : ℝ) * (1 / 2) ^ n := by
    simpa using summable_pow_mul_geometric_of_norm_lt_one 1 hr
  calc ∑ s ∈ range M, (s : ℝ) * (1 / 2) ^ s
      ≤ ∑' n : ℕ, (n : ℝ) * (1 / 2) ^ n :=
        hs.sum_le_tsum _ fun n _ ↦ by positivity
    _ = 2 := by rw [hsum]; norm_num

/-- The bound for one size `s` of the closed set. -/
lemma term_le {N k s : ℕ} (hk : 2 ≤ k) (hNk : k + 1 ≤ N) (hs1 : 1 ≤ s) (hs2 : 2 * s ≤ N) :
    (N.choose s : ℝ) * ((s - 1).choose k ^ s * (N - s - 1).choose k ^ (N - s) : ℕ) /
        ((N - 1).choose k : ℝ) ^ N ≤ (s / N : ℝ) * (1 / 2) ^ (s - 1) := by
  have hN : (0 : ℝ) < N := by exact_mod_cast (show 0 < N by omega)
  have hc : 0 < (N - 1).choose k := Nat.choose_pos (by omega)
  have hc' : (0 : ℝ) < (N - 1).choose k := by exact_mod_cast hc
  set c : ℝ := ((N - 1).choose k : ℝ) with hcdef
  set p : ℝ := s / N
  set q : ℝ := ((N - s : ℕ) : ℝ) / N
  have hp0 : 0 ≤ p := by positivity
  have hq0 : 0 ≤ q := by positivity
  have hpq : p + q = 1 := by
    simp only [p, q]; rw [Nat.cast_sub (by omega)]; field_simp; ring
  have hp1 : p ≤ 1 / 2 := by
    simp only [p]; rw [div_le_iff₀ hN]; have : (2 * s : ℝ) ≤ N := by exact_mod_cast hs2
    linarith
  have hq1 : q ≤ 1 := by linarith
  -- ratios
  have hx : ((s - 1).choose k : ℝ) / c ≤ p ^ k := by
    refine (choose_ratio_le (by omega) k (by omega) hc).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)
    rw [Nat.cast_sub (by omega), Nat.cast_sub (by omega), Nat.cast_one, div_le_div_iff₀ (by
      have : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
      linarith) hN]
    have : (s : ℝ) ≤ N := by exact_mod_cast (show s ≤ N by omega)
    nlinarith
  have hy : ((N - s - 1).choose k : ℝ) / c ≤ q ^ k := by
    refine (choose_ratio_le (by omega) k (by omega) hc).trans
      (pow_le_pow_left₀ (by positivity) ?_ k)
    have e1 : ((N - s - 1 : ℕ) : ℝ) = N - s - 1 := by
      rw [Nat.cast_sub (show 1 ≤ N - s by omega), Nat.cast_sub (show s ≤ N by omega)]; simp
    have e2 : ((N - 1 : ℕ) : ℝ) = N - 1 := by rw [Nat.cast_sub (show 1 ≤ N by omega)]; simp
    have e3 : ((N - s : ℕ) : ℝ) = N - s := by rw [Nat.cast_sub (show s ≤ N by omega)]
    have h2N : (2 : ℝ) ≤ N := by exact_mod_cast (show 2 ≤ N by omega)
    simp only [q]
    rw [e1, e2, e3, div_le_div_iff₀ (by linarith) hN]
    have : (0 : ℝ) ≤ s := by positivity
    nlinarith
  have hsplit : (N.choose s : ℝ) * ((s - 1).choose k ^ s * (N - s - 1).choose k ^ (N - s) : ℕ) /
      c ^ N = (N.choose s : ℝ) * (((s - 1).choose k : ℝ) / c) ^ s *
        (((N - s - 1).choose k : ℝ) / c) ^ (N - s) := by
    rw [div_pow, div_pow, show c ^ N = c ^ s * c ^ (N - s) by rw [← pow_add]; congr 1; omega]
    push_cast
    field_simp
  rw [hsplit]
  have hbin := choose_mul_pow_mul_pow_le_one hp0 hq0 hpq (show s ≤ N by omega)
  calc (N.choose s : ℝ) * (((s - 1).choose k : ℝ) / c) ^ s *
        (((N - s - 1).choose k : ℝ) / c) ^ (N - s)
      ≤ (N.choose s : ℝ) * (p ^ k) ^ s * (q ^ k) ^ (N - s) := by
        gcongr
    _ = ((N.choose s : ℝ) * p ^ s * q ^ (N - s)) * (p ^ s) ^ (k - 1) * (q ^ (N - s)) ^ (k - 1) := by
        rw [← pow_mul, ← pow_mul, ← pow_mul, ← pow_mul]
        have hk' : k = (k - 1) + 1 := by omega
        conv_lhs => rw [hk']
        ring
    _ ≤ 1 * (p ^ s) ^ (k - 1) * 1 := by
        gcongr
        exact pow_le_one₀ (by positivity) (pow_le_one₀ hq0 hq1)
    _ ≤ p ^ s := by
        rw [mul_one, one_mul]
        calc (p ^ s) ^ (k - 1) ≤ (p ^ s) ^ 1 :=
              pow_le_pow_of_le_one (by positivity) (pow_le_one₀ hp0 (by linarith)) (by omega)
          _ = p ^ s := pow_one _
    _ = p * p ^ (s - 1) := by rw [← pow_succ']; congr 1; omega
    _ ≤ p * (1 / 2) ^ (s - 1) := by gcongr

open Filter Topology Classical in
/-- **Problem 38** (Erdős's answer): for `k ≥ 2` the friendship graph is connected with probability
tending to `1`; indeed `P(disconnected) ≤ 4 / N` once `N > k`. -/
theorem scottish_book_38 (k : ℕ) (hk : 2 ≤ k) :
    Tendsto (fun N ↦ connProb N k) atTop (𝓝 1) := by
  have hbound : ∀ N, k + 1 ≤ N → 1 - 4 / (N : ℝ) ≤ connProb N k ∧ connProb N k ≤ 1 := by
    intro N hN
    have hN0 : 0 < N := by omega
    have hNr : (0 : ℝ) < N := by exact_mod_cast hN0
    have hc : (0 : ℝ) < (N - 1).choose k := by exact_mod_cast Nat.choose_pos (by omega)
    have hAeq : ((assignments N k).card : ℝ) = ((N - 1).choose k : ℝ) ^ N := by
      rw [card_assignments]; push_cast; rfl
    have hA : (0 : ℝ) < (assignments N k).card := by rw [hAeq]; positivity
    have hsplit := card_filter_add_card_filter_not (s := assignments N k)
      (fun f ↦ (friendGraph f).Connected)
    have hD := card_not_connected_le (k := k) hN0
    have hsum : (∑ s ∈ range (N + 1), if 1 ≤ s ∧ 2 * s ≤ N then
        (N.choose s : ℝ) * ((s - 1).choose k ^ s * (N - s - 1).choose k ^ (N - s) : ℕ) else 0) /
          ((assignments N k).card : ℝ) ≤ 4 / N := by
      rw [hAeq, sum_div]
      calc ∑ s ∈ range (N + 1), (if 1 ≤ s ∧ 2 * s ≤ N then
              (N.choose s : ℝ) * ((s - 1).choose k ^ s * (N - s - 1).choose k ^ (N - s) : ℕ)
                else 0) / ((N - 1).choose k : ℝ) ^ N
          ≤ ∑ s ∈ range (N + 1), (2 / N) * ((s : ℝ) * (1 / 2) ^ s) := by
            refine sum_le_sum fun s _ ↦ ?_
            split_ifs with hs
            · refine (term_le hk hN hs.1 hs.2).trans (le_of_eq ?_)
              obtain ⟨t, rfl⟩ : ∃ t, s = t + 1 := ⟨s - 1, by omega⟩
              simp only [Nat.add_sub_cancel, pow_succ]
              push_cast
              field_simp
            · rw [zero_div]; positivity
        _ = (2 / N) * ∑ s ∈ range (N + 1), (s : ℝ) * (1 / 2) ^ s := by rw [mul_sum]
        _ ≤ (2 / N) * 2 := by gcongr; exact sum_mul_half_pow_le _
        _ = 4 / N := by ring
    have hDle : (((assignments N k).filter fun f ↦ ¬ (friendGraph f).Connected).card : ℝ) /
        (assignments N k).card ≤ 4 / N := (div_le_div_of_nonneg_right hD hA.le).trans hsum
    have hCeq : (((assignments N k).filter fun f ↦ (friendGraph f).Connected).card : ℝ) =
        (assignments N k).card -
          (((assignments N k).filter fun f ↦ ¬ (friendGraph f).Connected).card : ℝ) := by
      rw [← hsplit]; push_cast; ring
    have hconn : connProb N k = (((assignments N k).filter fun f ↦
        (friendGraph f).Connected).card : ℝ) / (assignments N k).card := rfl
    constructor
    · rw [hconn, hCeq, sub_div, div_self hA.ne']
      linarith
    · rw [hconn, div_le_one hA]
      exact_mod_cast card_filter_le _ _
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' (g := fun N : ℕ ↦ 1 - 4 / (N : ℝ))
    (h := fun _ ↦ 1) ?_ tendsto_const_nhds ?_ ?_
  · simpa using tendsto_const_nhds.sub (tendsto_const_div_atTop_nhds_zero_nat (4 : ℝ))
  · filter_upwards [eventually_ge_atTop (k + 1)] with N hN using (hbound N hN).1
  · filter_upwards [eventually_ge_atTop (k + 1)] with N hN using (hbound N hN).2

end Funktor.ScottishBook38
