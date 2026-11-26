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
import Funktor.P157.Step

/-!
# Scottish Book Problem 157: O'Malley's lemma

Node B6 of the blueprint for `ScottishBook157.scottish_book_157`. Iterating the step
`ScottishBook157.exists_step` at a fixed `ε` gives nested intervals `(c_k, d_k)` and increasing
levels `r_k`. Their common point `x` sees every `{f > r_k}` with relative measure `≥ ε/4` in
arbitrarily short intervals, so `f x ≥ r_k` for all `k`, and `f x ≥ r_1 > y`; hence `{f > y}`
has density one at `x`, and some `(c_n, d_n)` with `n ≥ 1` contains `{f > y}` with relative
measure `> 1/2`. This interval, with the level `r_n`, is the output
(`ScottishBook157.OMalleyOut`): every interval of `[a, b]` through one of its endpoints leaves the
last `(c_m, d_m)` containing it through `c_{m+1}` or `d_{m+1}`, so it has relative measure
`≤ ε` of `{f > r_{m+1}} ⊇ {f > r_n}`. This is the argument of [BHR16, Section 3].

## References

* [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692.
* R. J. O'Malley, *Approximate maxima*, Fund. Math. 94 (1977), 75–81.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScottishBook157

/-- `f` exceeds `max (f c) (f d) y` somewhere in `(c, d)`: the hypothesis of the step. -/
def Adm (f : ℝ → ℝ) (y c d : ℝ) : Prop := ∃ t ∈ Ioo c d, max (max (f c) (f d)) y < f t

lemma Adm.lt {f : ℝ → ℝ} {y c d : ℝ} (h : Adm f y c d) : c < d := by
  obtain ⟨t, ht, -⟩ := h
  exact ht.1.trans ht.2

lemma StepOut.adm {f : ℝ → ℝ} {ε c d y r c' d' : ℝ} (h : StepOut f ε c d y r c' d') :
    Adm f r c' d' := by
  obtain ⟨t, ht, hrt⟩ := h.exceeds
  exact ⟨t, ht, max_lt (max_lt (h.left_le.trans_lt hrt) (h.right_le.trans_lt hrt)) hrt⟩

/-- Recursive choice along a step relation that may depend on the index. -/
lemma exists_seq_of_step {α : Type*} {P : α → Prop} {R : ℕ → α → α → Prop}
    (h : ∀ n a, P a → ∃ b, P b ∧ R n a b) {a₀ : α} (h₀ : P a₀) :
    ∃ s : ℕ → α, s 0 = a₀ ∧ ∀ n, P (s n) ∧ R n (s n) (s (n + 1)) := by
  choose! g hgP hgR using h
  let s : ℕ → α := fun n ↦ Nat.rec (motive := fun _ ↦ α) a₀ (fun k x ↦ g k x) n
  have hP : ∀ n, P (s n) := fun n ↦ by
    induction n with
    | zero => exact h₀
    | succ n ih => exact hgP n _ ih
  exact ⟨s, rfl, fun n ↦ ⟨hP n, hgR n _ (hP n)⟩⟩

/-- Nested intervals whose lengths at least halve at each step: the common point and the lengths
going to zero. -/
lemma nested_facts {c d : ℕ → ℝ} (hcd : ∀ k, c k < d k) (hc : ∀ k, c k < c (k + 1))
    (hd : ∀ k, d (k + 1) < d k) (hhalf : ∀ k, d (k + 1) - c (k + 1) < (d k - c k) / 2) :
    StrictMono c ∧ StrictAnti d ∧ (∀ j k, j ≤ k → d k - c k ≤ d j - c j) ∧
      (∀ δ > 0, ∃ K, ∀ k ≥ K, d k - c k < δ) ∧ ∃ x, ∀ k, x ∈ Ioo (c k) (d k) := by
  have hcm : StrictMono c := strictMono_nat_of_lt_succ hc
  have hdm : StrictAnti d := strictAnti_nat_of_succ_lt hd
  have hlen : ∀ j k, j ≤ k → d k - c k ≤ d j - c j := fun j k hjk ↦ by
    linarith [hcm.monotone hjk, hdm.antitone hjk]
  have hpow : ∀ k, d k - c k ≤ (d 0 - c 0) / 2 ^ k := fun k ↦ by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, ← div_div]
      linarith [hhalf k]
  have hcd' : ∀ j k, c j < d k := fun j k ↦
    (hcm.monotone (le_max_left j k)).trans_lt ((hcd _).trans_le (hdm.antitone (le_max_right j k)))
  refine ⟨hcm, hdm, hlen, fun δ hδ ↦ ?_, ?_⟩
  · obtain ⟨K, hK⟩ := pow_unbounded_of_one_lt ((d 0 - c 0) / δ) (by norm_num : (1 : ℝ) < 2)
    refine ⟨K, fun k hk ↦ (hlen K k hk).trans_lt ((hpow K).trans_lt ?_)⟩
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hδ] at hK
    linarith
  · have hbdd : BddAbove (range c) := ⟨d 0, by rintro _ ⟨j, rfl⟩; exact (hcd' j 0).le⟩
    refine ⟨⨆ j, c j, fun k ↦ ⟨(hc k).trans_le (le_ciSup hbdd (k + 1)), ?_⟩⟩
    exact (ciSup_le fun j ↦ (hcd' j (k + 1)).le).trans_lt (hd k)

/-- The output of O'Malley's lemma. -/
structure OMalleyOut (f : ℝ → ℝ) (ε a b y y' a' b' : ℝ) : Prop where
  a_lt : a < a'
  lt_b : b' < b
  half : b' - a' < (b - a) / 2
  level : y < y'
  adm : Adm f y' a' b'
  dens_gt : 1 / 2 < dens {t | y < f t} a' b'
  dens_le : ∀ u v, a ≤ u → u < v → v ≤ b → (a' ∈ Ioo u v ∨ b' ∈ Ioo u v) →
    dens {t | y' < f t} u v ≤ ε

/-- O'Malley's lemma (node B6), under the hypotheses of the statement (`hd` is used through
`ScottishBook157.not_maximum`). Compared with [BHR16], the output `OMalleyOut` omits `f ≤ y'` at
`a'` and `b'` and replaces it by `y < y'` and `Adm f y' a' b'`, which is what the iteration uses. -/
theorem exists_omalley {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hd : ∀ x, UpperRightApproxDerivPos f x) {ε : ℝ} (hε : 0 < ε) (hε1 : ε < 1) {y a b : ℝ}
    (h : Adm f y a b) : ∃ y' a' b', OMalleyOut f ε a b y y' a' b' := by
  obtain ⟨s, hs0, hs⟩ := exists_seq_of_step (P := fun p : ℝ × ℝ × ℝ ↦ Adm f p.1 p.2.1 p.2.2)
    (R := fun _ p q ↦ StepOut f ε p.2.1 p.2.2 p.1 q.1 q.2.1 q.2.2)
    (fun _ p hp ↦ by
      obtain ⟨r, c', d', hst⟩ := exists_step hc hd hε hε1 hp
      exact ⟨(r, c', d'), hst.adm, hst⟩) (a₀ := (y, a, b)) h
  set r : ℕ → ℝ := fun k ↦ (s k).1
  set c : ℕ → ℝ := fun k ↦ (s k).2.1
  set d : ℕ → ℝ := fun k ↦ (s k).2.2
  have hst : ∀ k, StepOut f ε (c k) (d k) (r k) (r (k + 1)) (c (k + 1)) (d (k + 1)) :=
    fun k ↦ (hs k).2
  have hr0 : r 0 = y := by simp [r, hs0]
  have hc0 : c 0 = a := by simp [c, hs0]
  have hd0 : d 0 = b := by simp [d, hs0]
  obtain ⟨hcm, hdm, hlen, hsmall, x, hx⟩ := nested_facts (fun k ↦ (hs k).1.lt)
    (fun k ↦ (hst k).c_lt) (fun k ↦ (hst k).lt_d) (fun k ↦ (hst k).half)
  have hrm : StrictMono r := strictMono_nat_of_lt_succ fun k ↦
    (le_max_right _ _).trans_lt (hst k).level
  -- every level is at most `f x`
  have hrx : ∀ k, r k ≤ f x := fun k ↦ by
    refine le_of_forall_dens_ge (hc x) (show 0 < ε / 4 by positivity) fun δ hδ ↦ ?_
    obtain ⟨K, hK⟩ := hsmall δ hδ
    set i := max k K
    refine ⟨c (i + 1), d (i + 1), (hx _).1.le, (hx _).2.le, (hs _).1.lt,
      hK _ (by omega), (hst i).dens_ge.trans (dens_mono ?_ _ (hs _).1.lt)⟩
    exact fun t (ht : r (i + 1) < f t) ↦ (hrm.monotone (by omega : k ≤ i + 1)).trans_lt ht
  have hyx : y < f x := hr0 ▸ (hrm (Nat.zero_lt_one)).trans_le (hrx 1)
  obtain ⟨δ, hδ, hdens⟩ := exists_dens_gt (hc x) hyx (show (1 : ℝ) / 2 < 1 by norm_num)
  obtain ⟨K, hK⟩ := hsmall δ hδ
  refine ⟨r (K + 1), c (K + 1), d (K + 1), ⟨hc0 ▸ hcm (Nat.succ_pos K),
    hd0 ▸ hdm (Nat.succ_pos K), ?_, hr0 ▸ hrm (Nat.succ_pos K), (hs _).1,
    hdens _ _ (hx _).1.le (hx _).2.le (hs _).1.lt (hK _ (by omega)), ?_⟩⟩
  · rw [← hc0, ← hd0]
    exact (hlen 1 (K + 1) (by omega)).trans_lt (hst 0).half
  · intro u v hau huv hvb hend
    have hex : ∃ k, ¬ (c k ≤ u ∧ v ≤ d k) := ⟨K + 1, fun ⟨h1, h2⟩ ↦ by
      rcases hend with h | h
      · exact absurd h.1 (not_lt.2 h1)
      · exact absurd h.2 (not_lt.2 h2)⟩
    classical
    set m := Nat.find hex
    have hm : ¬ (c m ≤ u ∧ v ≤ d m) := Nat.find_spec hex
    have hmK : m ≤ K + 1 := Nat.find_min' hex (fun ⟨h1, h2⟩ ↦ by
      rcases hend with h | h
      · exact absurd h.1 (not_lt.2 h1)
      · exact absurd h.2 (not_lt.2 h2))
    obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := by
      refine Nat.exists_eq_succ_of_ne_zero fun h0 ↦ hm ?_
      rw [h0, hc0, hd0]
      exact ⟨hau, hvb⟩
    have hprev : c i ≤ u ∧ v ≤ d i := not_not.1 (Nat.find_min hex (by omega))
    rw [hi] at hm hmK
    have hcK := hcm.monotone hmK
    have hdK := hdm.antitone hmK
    have hendm : c (i + 1) ∈ Ioo u v ∨ d (i + 1) ∈ Ioo u v := by
      by_cases hcu : c (i + 1) ≤ u
      · have hvd : d (i + 1) < v := not_le.1 fun h' ↦ hm ⟨hcu, h'⟩
        refine Or.inr ⟨?_, hvd⟩
        rcases hend with h | h
        · linarith [h.1, (hs (K + 1)).1.lt]
        · linarith [h.1]
      · refine Or.inl ⟨not_le.1 hcu, ?_⟩
        rcases hend with h | h
        · linarith [h.2]
        · linarith [h.2, (hs (K + 1)).1.lt]
    refine (dens_mono (fun t (ht : r (K + 1) < f t) ↦ ?_) u huv).trans
      ((hst i).dens_le u v hprev.1 huv hprev.2 hendm)
    exact (hrm.monotone hmK).trans_lt ht

end ScottishBook157
