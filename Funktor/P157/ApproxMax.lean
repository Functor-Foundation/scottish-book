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
import Funktor.P157.OMalley

/-!
# Scottish Book Problem 157: an approximate maximum

Node B7 of the blueprint for `ScottishBook157.scottish_book_157`: O'Malley's theorem on
approximate maxima in the form needed here. Iterating O'Malley's lemma
`ScottishBook157.exists_omalley` with `ε_k = 1/(k+2)` gives nested intervals `(a_k, b_k)` and
increasing levels `y_k`; their common point `x` has `f x ≥ y_k` for all `k` (each `{f > y_k}`
fills more than half of all later intervals), and every short symmetric interval around `x` leaves
the last `(a_m, b_m)` containing it through `a_{m+1}` or `b_{m+1}`, so `{f > f x}` has relative
measure at most `ε_m` in it, with `m → ∞` as the interval shrinks
(`ScottishBook157.exists_approxMax`). This is [BHR16, Theorem 1*, proof in Section 2], with
`ε_k = 1/(k+2)` instead of `1/k` because the step needs `ε < 1`.

Like the step and O'Malley's lemma, this theorem assumes the derivative hypothesis `hd` of the
statement (used only through `ScottishBook157.not_maximum`). Since the statement shows that `hc`
and `hd` make `f` monotone, no function satisfies all hypotheses here: these are the steps of a
proof by contradiction, not O'Malley's theorem in its general form.

## References

* [BHR16] K. Beanland, P. Humke, T. Richards, *On Scottish Book Problem 157*, Real Anal. Exchange
  41 (2016), 331–346, arXiv:1510.06692.
* R. J. O'Malley, *Approximate maxima*, Fund. Math. 94 (1977), 75–81.
-/

open MeasureTheory Filter Topology Set
open scoped ENNReal

namespace ScottishBook157

/-- O'Malley's theorem on approximate maxima, under the hypotheses of the statement (node B7):
if `f` exceeds `max (f a) (f b) y`
somewhere in `(a, b)`, there is `x ∈ (a, b)` with `y < f x` at which `{f > f x}` has density zero
along symmetric intervals. -/
theorem exists_approxMax {f : ℝ → ℝ} (hc : ∀ x, ApproxContinuousAt f x)
    (hd : ∀ x, UpperRightApproxDerivPos f x) {y a b : ℝ} (h : Adm f y a b) :
    ∃ x ∈ Ioo a b, y < f x ∧ ∀ η > 0, ∃ δ > 0, ∀ ρ, 0 < ρ → ρ < δ →
      dens {t | f x < f t} (x - ρ) (x + ρ) ≤ η := by
  set ε : ℕ → ℝ := fun k ↦ 1 / ((k : ℝ) + 2)
  have hε : ∀ k, 0 < ε k := fun k ↦ by positivity
  have hε1 : ∀ k, ε k < 1 := fun k ↦ by
    have : (0 : ℝ) ≤ k := k.cast_nonneg
    rw [div_lt_one (by positivity)]
    linarith
  have hεanti : ∀ j k, j ≤ k → ε k ≤ ε j := fun j k hjk ↦ by
    have : (j : ℝ) ≤ k := by exact_mod_cast hjk
    exact one_div_le_one_div_of_le (by positivity) (by linarith)
  obtain ⟨s, hs0, hs⟩ := exists_seq_of_step (P := fun p : ℝ × ℝ × ℝ ↦ Adm f p.1 p.2.1 p.2.2)
    (R := fun k p q ↦ OMalleyOut f (ε k) p.2.1 p.2.2 p.1 q.1 q.2.1 q.2.2)
    (fun k p hp ↦ by
      obtain ⟨y', a', b', hst⟩ := exists_omalley hc hd (hε k) (hε1 k) hp
      exact ⟨(y', a', b'), hst.adm, hst⟩) (a₀ := (y, a, b)) h
  set yy : ℕ → ℝ := fun k ↦ (s k).1
  set aa : ℕ → ℝ := fun k ↦ (s k).2.1
  set bb : ℕ → ℝ := fun k ↦ (s k).2.2
  have hst : ∀ k, OMalleyOut f (ε k) (aa k) (bb k) (yy k) (yy (k + 1)) (aa (k + 1))
      (bb (k + 1)) := fun k ↦ (hs k).2
  have hy0 : yy 0 = y := by simp [yy, hs0]
  have ha0 : aa 0 = a := by simp [aa, hs0]
  have hb0 : bb 0 = b := by simp [bb, hs0]
  obtain ⟨ham, hbm, -, hsmall, x, hx⟩ := nested_facts (fun k ↦ (hs k).1.lt)
    (fun k ↦ (hst k).a_lt) (fun k ↦ (hst k).lt_b) (fun k ↦ (hst k).half)
  have hym : StrictMono yy := strictMono_nat_of_lt_succ fun k ↦ (hst k).level
  -- every level is at most `f x`
  have hyx : ∀ k, yy k ≤ f x := fun k ↦ by
    refine le_of_forall_dens_ge (hc x) (show (0 : ℝ) < 1 / 2 by norm_num) fun δ hδ ↦ ?_
    obtain ⟨K, hK⟩ := hsmall δ hδ
    set i := max k K
    refine ⟨aa (i + 1), bb (i + 1), (hx _).1.le, (hx _).2.le, (hs _).1.lt,
      hK _ (by omega), (hst i).dens_gt.le.trans (dens_mono ?_ _ (hs _).1.lt)⟩
    exact fun t (ht : yy i < f t) ↦ (hym.monotone (by omega : k ≤ i)).trans_lt ht
  refine ⟨x, ha0 ▸ hb0 ▸ hx 0, hy0 ▸ (hym Nat.zero_lt_one).trans_le (hyx 1),
    fun η hη ↦ ?_⟩
  obtain ⟨K, hK⟩ := exists_nat_one_div_lt hη
  have hεK : ε K ≤ η := by
    have : (1 : ℝ) / ((K : ℝ) + 2) ≤ 1 / ((K : ℝ) + 1) :=
      one_div_le_one_div_of_le (by positivity) (by linarith)
    exact this.trans hK.le
  refine ⟨min (x - aa K) (bb K - x), lt_min (sub_pos.2 (hx K).1) (sub_pos.2 (hx K).2),
    fun ρ hρ hρδ ↦ ?_⟩
  have hρ1 : ρ < x - aa K := hρδ.trans_le (min_le_left _ _)
  have hρ2 : ρ < bb K - x := hρδ.trans_le (min_le_right _ _)
  set u := x - ρ
  set v := x + ρ
  have huv : u < v := by simp only [u, v]; linarith
  obtain ⟨J, hJ⟩ := hsmall ρ hρ
  have hex : ∃ k, ¬ (aa k ≤ u ∧ v ≤ bb k) := ⟨J, fun ⟨h1, h2⟩ ↦ by
    have := hJ J le_rfl
    simp only [u, v] at h1 h2
    linarith⟩
  classical
  set m := Nat.find hex
  have hm : ¬ (aa m ≤ u ∧ v ≤ bb m) := Nat.find_spec hex
  have hKm : K < m := by
    by_contra hle
    push Not at hle
    refine hm ⟨?_, ?_⟩
    · have := ham.monotone hle
      simp only [u]
      linarith
    · have := hbm.antitone hle
      simp only [v]
      linarith
  obtain ⟨i, hi⟩ : ∃ i, m = i + 1 := Nat.exists_eq_succ_of_ne_zero (by omega)
  have hprev : aa i ≤ u ∧ v ≤ bb i := not_not.1 (Nat.find_min hex (by omega))
  rw [hi] at hm
  have hend : aa (i + 1) ∈ Ioo u v ∨ bb (i + 1) ∈ Ioo u v := by
    by_cases hau : aa (i + 1) ≤ u
    · have hvb : bb (i + 1) < v := not_le.1 fun h' ↦ hm ⟨hau, h'⟩
      exact Or.inr ⟨by simp only [u]; linarith [(hx (i + 1)).2], hvb⟩
    · exact Or.inl ⟨not_le.1 hau, by simp only [v]; linarith [(hx (i + 1)).1]⟩
  refine (dens_mono (fun t (ht : f x < f t) ↦ (hyx (i + 1)).trans_lt ht) u huv).trans
    (((hst i).dens_le u v hprev.1 huv hprev.2 hend).trans ((hεanti K i (by omega)).trans hεK))

end ScottishBook157
