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
import Funktor.P28.Gaps
import FormalConjecturesForMathlib.Data.Nat.StepUnbounded

/-!
# A dense `C₁`-convergent arrangement of bounded terms (fact (2) of Scottish Book Problem 28)

Let the positive terms `a (fp j)` lie in `[δ, C]`, the negative terms `a (fn j)` in `[-C, -δ]`,
and let `a (fz j) = 0`. We arrange all of them by a state machine:
* the nonzero terms are taken greedily (the next positive term if the partial sum `s` is `≤ 0`,
  the next negative term otherwise), so `|s| ≤ C`;
* after a nonzero term, if `s` has the sign opposite to the sum `D` of the partial sums so far
  (`Helpful D s`: dwelling at `s` moves `D` in the direction of `0`, possibly past it), or if
  `|D| ≤ C`, we insert a run of `h` zero terms, where `h` counts these events.

Then `|D| ≤ C (N + 2 h + 1)` with `N` the number of nonzero terms used, between two events there
are at most `C / δ + 1` nonzero terms, and the zero terms used number `h (h + 1) / 2` minus the
rest of the current run. Hence `D = O(√k)` after `k` terms, so the arrangement is `C₁`-summable
to `0`, and runs of zeros have length `O(√k)`, so there are no long gaps (`Funktor.P28.HasGaps`).
This construction was made for this formalization (not compared with Mazur's 1929 note, which we
have not seen); it serves fact (2) of the problem, stated there as known.
-/

open Finset Filter Topology

namespace Funktor.P28.Dwell

/-- The state: counters of used positive, negative and zero terms, the number `h` of events, the
remaining length of the current run of zeros, the number `u` of nonzero terms since the last
event, the partial sum `s` and the sum `D` of the partial sums. -/
structure St where
  ip : ℕ
  ineg : ℕ
  iz : ℕ
  h : ℕ
  run : ℕ
  u : ℕ
  s : ℝ
  D : ℝ

/-- `s` has the sign opposite to `D`: dwelling at `s` moves `D` in the direction of `0`, possibly
past it (at `D = 0` any `s ≥ 0` counts). -/
def Helpful (D s : ℝ) : Prop := (0 < D ∧ s ≤ 0) ∨ (D ≤ 0 ∧ 0 ≤ s)

/-- An event: dwelling helps or `D` is small. -/
def Elig (C D s : ℝ) : Prop := Helpful D s ∨ |D| ≤ C

/-- The value of the next nonzero term. -/
noncomputable def val (a : ℕ → ℝ) (fp fn : ℕ → ℕ) (t : St) : ℝ :=
  open Classical in if t.s ≤ 0 then a (fp t.ip) else a (fn t.ineg)

/-- One step of the state machine. -/
noncomputable def nxt (a : ℕ → ℝ) (fp fn : ℕ → ℕ) (C : ℝ) (t : St) : St :=
  open Classical in
  if 0 < t.run then
    ⟨t.ip, t.ineg, t.iz + 1, t.h, t.run - 1, t.u, t.s, t.D + t.s⟩
  else if Elig C (t.D + (t.s + val a fp fn t)) (t.s + val a fp fn t) then
    ⟨if t.s ≤ 0 then t.ip + 1 else t.ip, if t.s ≤ 0 then t.ineg else t.ineg + 1, t.iz,
      t.h + 1, t.h + 1, 0, t.s + val a fp fn t, t.D + (t.s + val a fp fn t)⟩
  else
    ⟨if t.s ≤ 0 then t.ip + 1 else t.ip, if t.s ≤ 0 then t.ineg else t.ineg + 1, t.iz,
      t.h, 0, t.u + 1, t.s + val a fp fn t, t.D + (t.s + val a fp fn t)⟩

/-- The index emitted at a step. -/
noncomputable def emit (fp fn fz : ℕ → ℕ) (t : St) : ℕ :=
  open Classical in if 0 < t.run then fz t.iz else if t.s ≤ 0 then fp t.ip else fn t.ineg

/-- The initial state. -/
def init : St := ⟨0, 0, 0, 0, 0, 0, 0, 0⟩

/-- The invariant of the state machine. -/
def Inv (C δ : ℝ) (t : St) : Prop :=
  2 * (t.iz + t.run) = t.h * (t.h + 1) ∧ t.run ≤ t.h ∧ t.h ≤ t.ip + t.ineg ∧ |t.s| ≤ C ∧
  δ * t.ip - C * t.ineg ≤ t.s ∧ t.s ≤ C * t.ip - δ * t.ineg ∧
  |t.D| ≤ C * (t.ip + t.ineg + 2 * t.h + 1) ∧
  (0 < t.run → Helpful t.D t.s ∨ |t.D| + t.run * C ≤ (t.h + 1) * C) ∧
  (0 < t.run → t.u = 0) ∧
  (t.run = 0 → t.u = 0 ∨ (C < t.D ∧ 0 < t.s ∧ t.s ≤ C - ((t.u : ℝ) - 1) * δ) ∨
    (t.D < -C ∧ t.s < 0 ∧ -C + ((t.u : ℝ) - 1) * δ ≤ t.s)) ∧
  ((t.ip + t.ineg : ℕ) : ℝ) ≤ t.h + t.u + t.h * (C / δ + 1)

section

variable {a : ℕ → ℝ} {fp fn : ℕ → ℕ} {C δ : ℝ}

lemma inv_init (hC : 0 ≤ C) : Inv C δ init := by
  simp [Inv, init, hC]

/-- In the invariant, `u δ ≤ C + δ`. -/
lemma Inv.u_le (hδ : 0 < δ) {t : St} (ht : Inv C δ t) : (t.u : ℝ) * δ ≤ C + δ := by
  obtain ⟨-, -, -, hs, -, -, -, -, hu, hmode, -⟩ := ht
  rcases Nat.eq_zero_or_pos t.run with h0 | h0
  · rcases hmode h0 with h | ⟨-, h1, h2⟩ | ⟨-, h1, h2⟩
    · rw [h]; simp; linarith [abs_nonneg t.s]
    · nlinarith
    · nlinarith
  · rw [hu h0]; simp; linarith [abs_nonneg t.s, hs]

theorem inv_nxt (hδ : 0 < δ) (hp : ∀ j, δ ≤ a (fp j) ∧ a (fp j) ≤ C)
    (hn : ∀ j, -C ≤ a (fn j) ∧ a (fn j) ≤ -δ) {t : St} (ht : Inv C δ t) :
    Inv C δ (nxt a fp fn C t) := by
  have hC : δ ≤ C := (hp 0).1.trans (hp 0).2
  have hC0 : 0 ≤ C := hδ.le.trans hC
  have huδ := ht.u_le hδ
  obtain ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11⟩ := ht
  have hsC := abs_le.1 h4
  unfold nxt
  by_cases hr : 0 < t.run
  · rw [if_pos hr]
    have hu := h9 hr
    refine ⟨by simp only; omega, by simp only; omega, h3, h4, h5, h6, ?_, ?_, fun _ ↦ hu,
      fun _ ↦ Or.inl hu, by simpa only [hu] using h11⟩
    · simp only
      rcases h8 hr with (⟨hD, hs⟩ | ⟨hD, hs⟩) | hb
      · rcases le_or_gt (t.D + t.s) 0 with h | h
        · rw [abs_le]; constructor <;> nlinarith [abs_nonneg t.D]
        · rw [abs_of_pos h]; rw [abs_of_pos hD] at h7; linarith
      · rcases le_or_gt (t.D + t.s) 0 with h | h
        · rw [abs_of_nonpos h]; rw [abs_of_nonpos hD] at h7; linarith
        · rw [abs_le]; constructor <;> nlinarith [abs_nonneg t.D]
      · have : |t.D + t.s| ≤ |t.D| + C := (abs_add_le _ _).trans (by linarith)
        have hr1 : (1 : ℝ) ≤ t.run := by exact_mod_cast hr
        nlinarith
    · intro hr'
      simp only at hr' ⊢
      have hcast : ((t.run - 1 : ℕ) : ℝ) = t.run - 1 := by
        rw [Nat.cast_sub (by omega)]; simp
      rw [hcast]
      have hrh : (t.run : ℝ) ≤ t.h := by exact_mod_cast h2
      rcases h8 hr with (⟨hD, hs⟩ | ⟨hD, hs⟩) | hb
      · rcases le_or_gt (t.D + t.s) 0 with h | h
        · right
          have : |t.D + t.s| ≤ C := by rw [abs_le]; constructor <;> linarith
          nlinarith
        · exact Or.inl (Or.inl ⟨h, hs⟩)
      · rcases le_or_gt (t.D + t.s) 0 with h | h
        · exact Or.inl (Or.inr ⟨h, hs⟩)
        · right
          have : |t.D + t.s| ≤ C := by rw [abs_le]; constructor <;> linarith
          nlinarith
      · right
        have : |t.D + t.s| ≤ |t.D| + C := (abs_add_le _ _).trans (by linarith)
        linarith
  · rw [if_neg hr]
    have hr0 : t.run = 0 := by omega
    -- the value of the nonzero term
    set v := val a fp fn t with hv
    have hvb : (t.s ≤ 0 → δ ≤ v ∧ v ≤ C) ∧ (0 < t.s → -C ≤ v ∧ v ≤ -δ) := by
      constructor
      · intro hs; rw [hv, val, if_pos hs]; exact hp _
      · intro hs; rw [hv, val, if_neg (not_le.2 hs)]; exact hn _
    have hs' : |t.s + v| ≤ C := by
      rw [abs_le]
      rcases le_or_gt t.s 0 with hs | hs
      · obtain ⟨a1, a2⟩ := hvb.1 hs; constructor <;> linarith
      · obtain ⟨a1, a2⟩ := hvb.2 hs; constructor <;> linarith
    have hD' : |t.D + (t.s + v)| ≤ |t.D| + C := (abs_add_le _ _).trans (by linarith)
    set A : ℕ := if t.s ≤ 0 then t.ip + 1 else t.ip with hA
    set B : ℕ := if t.s ≤ 0 then t.ineg else t.ineg + 1 with hB
    have hAB : A + B = t.ip + t.ineg + 1 := by simp only [hA, hB]; split_ifs <;> omega
    have hABR : (A : ℝ) + B = t.ip + t.ineg + 1 := by exact_mod_cast hAB
    have hlin : δ * (A : ℝ) - C * B ≤ t.s + v ∧ t.s + v ≤ C * A - δ * B := by
      rcases le_or_gt t.s 0 with hs | hs
      · obtain ⟨a1, a2⟩ := hvb.1 hs
        simp only [hA, hB, if_pos hs]; push_cast; constructor <;> linarith
      · obtain ⟨a1, a2⟩ := hvb.2 hs
        simp only [hA, hB, if_neg (not_le.2 hs)]; push_cast; constructor <;> linarith
    have hDb : |t.D + (t.s + v)| ≤ C * (t.ip + t.ineg + 2 * t.h + 1) + C := by linarith
    have hN : ((t.ip + t.ineg : ℕ) : ℝ) = t.ip + t.ineg := by push_cast; ring
    by_cases he : Elig C (t.D + (t.s + v)) (t.s + v)
    · rw [if_pos he]
      refine ⟨by simp only; rw [hr0] at h1; rw [add_zero] at h1; ring_nf; ring_nf at h1; omega,
        le_refl _, by simp only; omega, hs', hlin.1, hlin.2, ?_, fun _ ↦ ?_, fun _ ↦ rfl,
        fun h ↦ absurd h (by simp only; omega), ?_⟩
      · simp only
        rw [hABR]; push_cast
        have : C * (↑t.ip + ↑t.ineg + 1 + 2 * (↑t.h + 1) + 1) =
            C * (↑t.ip + ↑t.ineg + 2 * ↑t.h + 1) + 3 * C := by ring
        linarith
      · rcases he with he | he
        · exact Or.inl he
        · right; simp only; push_cast; linarith
      · simp only
        rw [hAB]
        have hu' : (t.u : ℝ) ≤ C / δ + 1 := by
          rw [div_add_one hδ.ne', le_div_iff₀ hδ]; linarith
        push_cast at h11 ⊢
        have : (↑t.h + 1) * (C / δ + 1) = ↑t.h * (C / δ + 1) + (C / δ + 1) := by ring
        linarith
    · rw [if_neg he]
      simp only [Elig, Helpful, not_or, not_and, not_le] at he
      obtain ⟨⟨he1, he2⟩, he3⟩ := he
      refine ⟨by simpa [hr0] using h1, Nat.zero_le _, by simp only; omega, hs', hlin.1, hlin.2,
        ?_, fun h ↦ absurd h (lt_irrefl 0), fun h ↦ absurd h (lt_irrefl 0), fun _ ↦ ?_, ?_⟩
      · simp only
        rw [hABR]
        have : C * (↑t.ip + ↑t.ineg + 1 + 2 * ↑t.h + 1) =
            C * (↑t.ip + ↑t.ineg + 2 * ↑t.h + 1) + C := by ring
        linarith
      · right
        simp only
        push_cast
        rcases lt_abs.1 he3 with hD | hD
        · -- `D' > C`, so `s' > 0`
          left
          have hsp : 0 < t.s + v := he1 (by linarith)
          refine ⟨hD, hsp, ?_⟩
          rcases h10 hr0 with hu0 | ⟨hD0, hs0, hsu⟩ | ⟨hD0, hs0, hsu⟩
          · rw [hu0]; simp; linarith [hs'.trans' (le_abs_self _)]
          · obtain ⟨a1, a2⟩ := hvb.2 hs0; linarith
          · obtain ⟨a1, a2⟩ := hvb.1 hs0.le; linarith
        · right
          have hsn : t.s + v < 0 := he2 (by linarith)
          refine ⟨by linarith, hsn, ?_⟩
          rcases h10 hr0 with hu0 | ⟨hD0, hs0, hsu⟩ | ⟨hD0, hs0, hsu⟩
          · rw [hu0]; simp; linarith [neg_abs_le (t.s + v), hs']
          · obtain ⟨a1, a2⟩ := hvb.2 hs0; linarith
          · obtain ⟨a1, a2⟩ := hvb.1 hs0.le; linarith
      · simp only
        rw [hAB]
        push_cast at h11 ⊢
        linarith

end

section Seq

variable (a : ℕ → ℝ) (fp fn fz : ℕ → ℕ) (C : ℝ)

/-- The states of the machine. -/
noncomputable def st : ℕ → St
  | 0 => init
  | k + 1 => nxt a fp fn C (st k)

/-- The arrangement: the index emitted at step `k`. -/
noncomputable def arr (k : ℕ) : ℕ := emit fp fn fz (st a fp fn C k)

end Seq

variable {a : ℕ → ℝ} {fp fn fz : ℕ → ℕ} {C δ : ℝ}

lemma st_succ (k : ℕ) : st a fp fn C (k + 1) = nxt a fp fn C (st a fp fn C k) := rfl

/-- The three kinds of steps. -/
lemma step_cases (k : ℕ) :
    (0 < (st a fp fn C k).run ∧ arr a fp fn fz C k = fz (st a fp fn C k).iz ∧
      (st a fp fn C (k + 1)).iz = (st a fp fn C k).iz + 1 ∧
      (st a fp fn C (k + 1)).ip = (st a fp fn C k).ip ∧
      (st a fp fn C (k + 1)).ineg = (st a fp fn C k).ineg ∧
      (st a fp fn C (k + 1)).s = (st a fp fn C k).s) ∨
    ((st a fp fn C k).run = 0 ∧ (st a fp fn C k).s ≤ 0 ∧
      arr a fp fn fz C k = fp (st a fp fn C k).ip ∧
      (st a fp fn C (k + 1)).iz = (st a fp fn C k).iz ∧
      (st a fp fn C (k + 1)).ip = (st a fp fn C k).ip + 1 ∧
      (st a fp fn C (k + 1)).ineg = (st a fp fn C k).ineg ∧
      (st a fp fn C (k + 1)).s = (st a fp fn C k).s + a (fp (st a fp fn C k).ip)) ∨
    ((st a fp fn C k).run = 0 ∧ 0 < (st a fp fn C k).s ∧
      arr a fp fn fz C k = fn (st a fp fn C k).ineg ∧
      (st a fp fn C (k + 1)).iz = (st a fp fn C k).iz ∧
      (st a fp fn C (k + 1)).ip = (st a fp fn C k).ip ∧
      (st a fp fn C (k + 1)).ineg = (st a fp fn C k).ineg + 1 ∧
      (st a fp fn C (k + 1)).s = (st a fp fn C k).s + a (fn (st a fp fn C k).ineg)) := by
  rw [st_succ, arr, emit, nxt]
  set t := st a fp fn C k
  by_cases hr : 0 < t.run
  · left
    simp only [if_pos hr]
    simp [hr]
  · right
    have hr0 : t.run = 0 := by omega
    simp only [if_neg hr]
    by_cases hs : t.s ≤ 0
    · left
      have hv : val a fp fn t = a (fp t.ip) := by rw [val, if_pos hs]
      split_ifs <;> simp_all
    · right
      have hv : val a fp fn t = a (fn t.ineg) := by rw [val, if_neg hs]
      split_ifs <;> simp_all

lemma D_succ (k : ℕ) :
    (st a fp fn C (k + 1)).D = (st a fp fn C k).D + (st a fp fn C (k + 1)).s := by
  rw [st_succ, nxt]
  split_ifs <;> rfl

lemma s_succ (hz : ∀ j, a (fz j) = 0) (k : ℕ) :
    (st a fp fn C (k + 1)).s = (st a fp fn C k).s + a (arr a fp fn fz C k) := by
  rcases step_cases (C := C) (fz := fz) k with ⟨-, h1, -, -, -, h2⟩ | ⟨-, -, h1, -, -, -, h2⟩ |
    ⟨-, -, h1, -, -, -, h2⟩
  · rw [h2, h1, hz, add_zero]
  · rw [h2, h1]
  · rw [h2, h1]

lemma s_eq (hz : ∀ j, a (fz j) = 0) (k : ℕ) :
    (st a fp fn C k).s = ∑ n ∈ range k, a (arr a fp fn fz C n) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [s_succ hz, ih, sum_range_succ]

lemma D_eq (hz : ∀ j, a (fz j) = 0) (k : ℕ) :
    (st a fp fn C k).D = ∑ M ∈ range k, ∑ n ∈ range (M + 1), a (arr a fp fn fz C n) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [D_succ, ih, s_eq hz (k + 1)]
    conv_rhs => rw [sum_range_succ]

lemma cesaroMean_arr (hz : ∀ j, a (fz j) = 0) (k : ℕ) :
    cesaroMean (fun n ↦ a (arr a fp fn fz C n)) k = (st a fp fn C k).D / k := by
  rw [cesaroMean, D_eq hz]

lemma inv_st (hδ : 0 < δ) (hp : ∀ j, δ ≤ a (fp j) ∧ a (fp j) ≤ C)
    (hn : ∀ j, -C ≤ a (fn j) ∧ a (fn j) ≤ -δ) (k : ℕ) : Inv C δ (st a fp fn C k) := by
  have hC : 0 ≤ C := hδ.le.trans ((hp 0).1.trans (hp 0).2)
  induction k with
  | zero => exact inv_init hC
  | succ k ih => exact inv_nxt hδ hp hn ih

/-- The position is the number of terms used. -/
lemma pos_eq (k : ℕ) :
    k = (st a fp fn C k).ip + (st a fp fn C k).ineg + (st a fp fn C k).iz := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := id) k with
      ⟨-, -, h1, h2, h3, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩ <;> omega

lemma mono_counters (k : ℕ) :
    (st a fp fn C k).ip ≤ (st a fp fn C (k + 1)).ip ∧
    (st a fp fn C k).ineg ≤ (st a fp fn C (k + 1)).ineg ∧
    (st a fp fn C k).iz ≤ (st a fp fn C (k + 1)).iz := by
  rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := id) k with
    ⟨-, -, h1, h2, h3, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩ <;> omega

lemma ip_mono : Monotone fun k ↦ (st a fp fn C k).ip :=
  monotone_nat_of_le_succ fun k ↦ (mono_counters k).1

lemma ineg_mono : Monotone fun k ↦ (st a fp fn C k).ineg :=
  monotone_nat_of_le_succ fun k ↦ (mono_counters k).2.1

lemma iz_mono : Monotone fun k ↦ (st a fp fn C k).iz :=
  monotone_nat_of_le_succ fun k ↦ (mono_counters k).2.2

section Main

variable (hδ : 0 < δ) (hp : ∀ j, δ ≤ a (fp j) ∧ a (fp j) ≤ C)
  (hn : ∀ j, -C ≤ a (fn j) ∧ a (fn j) ≤ -δ)
include hδ hp hn

/-- The number of nonzero terms used is unbounded. -/
lemma N_unbounded (B : ℕ) : ∃ k, B < (st a fp fn C k).ip + (st a fp fn C k).ineg := by
  by_contra hcon
  push Not at hcon
  set k := B + B * (B + 1) + 1
  have hI := inv_st hδ hp hn k
  obtain ⟨h1, -, h3, -⟩ := hI
  have hk := pos_eq (a := a) (fp := fp) (fn := fn) (C := C) k
  have hB := hcon k
  have : (st a fp fn C k).h * ((st a fp fn C k).h + 1) ≤ B * (B + 1) :=
    Nat.mul_le_mul (h3.trans hB) (Nat.succ_le_succ (h3.trans hB))
  omega

lemma ip_unbounded (B : ℕ) : ∃ k, B < (st a fp fn C k).ip := by
  by_contra hcon
  push Not at hcon
  have hC : δ ≤ C := (hp 0).1.trans (hp 0).2
  obtain ⟨k, hk⟩ := N_unbounded hδ hp hn (B + ⌈(C * B + C) / δ⌉₊)
  obtain ⟨-, -, -, hs, -, h6, -⟩ := inv_st hδ hp hn k
  have hb := hcon k
  have hs' := (abs_le.1 hs).1
  have h1 : δ * ((st a fp fn C k).ineg : ℝ) ≤ C * B + C := by
    have : (C : ℝ) * (st a fp fn C k).ip ≤ C * B :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (hδ.le.trans hC)
    linarith
  have h2 : ((st a fp fn C k).ineg : ℝ) ≤ ⌈(C * B + C) / δ⌉₊ :=
    ((le_div_iff₀ hδ).2 (by linarith)).trans (Nat.le_ceil _)
  have h3 : (st a fp fn C k).ineg ≤ ⌈(C * B + C) / δ⌉₊ := by exact_mod_cast h2
  omega

lemma ineg_unbounded (B : ℕ) : ∃ k, B < (st a fp fn C k).ineg := by
  by_contra hcon
  push Not at hcon
  have hC : δ ≤ C := (hp 0).1.trans (hp 0).2
  obtain ⟨k, hk⟩ := N_unbounded hδ hp hn (B + ⌈(C * B + C) / δ⌉₊)
  obtain ⟨-, -, -, hs, h5, -⟩ := inv_st hδ hp hn k
  have hb := hcon k
  have hs' := (abs_le.1 hs).2
  have h1 : δ * ((st a fp fn C k).ip : ℝ) ≤ C * B + C := by
    have : (C : ℝ) * (st a fp fn C k).ineg ≤ C * B :=
      mul_le_mul_of_nonneg_left (by exact_mod_cast hb) (hδ.le.trans hC)
    linarith
  have h2 : ((st a fp fn C k).ip : ℝ) ≤ ⌈(C * B + C) / δ⌉₊ :=
    ((le_div_iff₀ hδ).2 (by linarith)).trans (Nat.le_ceil _)
  have h3 : (st a fp fn C k).ip ≤ ⌈(C * B + C) / δ⌉₊ := by exact_mod_cast h2
  omega

/-- The number of nonzero terms is at most `(h + 1) (C / δ + 2)`. -/
lemma N_le (k : ℕ) :
    (((st a fp fn C k).ip + (st a fp fn C k).ineg : ℕ) : ℝ) ≤
      ((st a fp fn C k).h + 1) * (C / δ + 2) := by
  have hI := inv_st hδ hp hn k
  have hu := hI.u_le hδ
  obtain ⟨-, -, -, -, -, -, -, -, -, -, h11⟩ := hI
  have hu' : ((st a fp fn C k).u : ℝ) ≤ C / δ + 1 := by
    rw [div_add_one hδ.ne', le_div_iff₀ hδ]; linarith
  have hC : 0 ≤ C / δ := div_nonneg (hδ.le.trans ((hp 0).1.trans (hp 0).2)) hδ.le
  nlinarith

lemma h_unbounded (B : ℕ) : ∃ k, B < (st a fp fn C k).h := by
  by_contra hcon
  push Not at hcon
  obtain ⟨k, hk⟩ := N_unbounded hδ hp hn ⌈((B : ℝ) + 1) * (C / δ + 2)⌉₊
  have h1 := N_le hδ hp hn k
  have hb : ((st a fp fn C k).h : ℝ) ≤ B := by exact_mod_cast hcon k
  have hC : 0 ≤ C / δ := div_nonneg (hδ.le.trans ((hp 0).1.trans (hp 0).2)) hδ.le
  have h2 : (((st a fp fn C k).ip + (st a fp fn C k).ineg : ℕ) : ℝ) ≤ (B + 1) * (C / δ + 2) :=
    h1.trans (by nlinarith)
  have h3 : ((st a fp fn C k).ip + (st a fp fn C k).ineg : ℕ) ≤ ⌈((B : ℝ) + 1) * (C / δ + 2)⌉₊ :=
    Nat.cast_le.1 (h2.trans (Nat.le_ceil _))
  omega

lemma iz_unbounded (B : ℕ) : ∃ k, B < (st a fp fn C k).iz := by
  obtain ⟨k, hk⟩ := h_unbounded hδ hp hn (2 * B + 1)
  obtain ⟨h1, h2, -⟩ := inv_st hδ hp hn k
  refine ⟨k, ?_⟩
  have : (2 * B + 2) * (2 * B + 2) ≤ (st a fp fn C k).h * ((st a fp fn C k).h + 1) :=
    Nat.mul_le_mul (by omega) (by omega)
  nlinarith

/-- `h² ≤ 2 k + h` after `k` steps. -/
lemma h_sq_le (k : ℕ) :
    ((st a fp fn C k).h : ℝ) * (st a fp fn C k).h ≤ 2 * k + (st a fp fn C k).h := by
  obtain ⟨h1, h2, -⟩ := inv_st hδ hp hn k
  have hk := pos_eq (a := a) (fp := fp) (fn := fn) (C := C) k
  have : (st a fp fn C k).h * (st a fp fn C k).h ≤ 2 * k + (st a fp fn C k).h := by nlinarith
  exact_mod_cast this

end Main

lemma counters_succ_le (k : ℕ) :
    (st a fp fn C (k + 1)).ip ≤ (st a fp fn C k).ip + 1 ∧
    (st a fp fn C (k + 1)).ineg ≤ (st a fp fn C k).ineg + 1 ∧
    (st a fp fn C (k + 1)).iz ≤ (st a fp fn C k).iz + 1 := by
  rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := id) k with
    ⟨-, -, h1, h2, h3, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩ | ⟨-, -, -, h1, h2, h3, -⟩ <;> omega

lemma run_succ_of_pos {k : ℕ} (h : 0 < (st a fp fn C k).run) :
    (st a fp fn C (k + 1)).run = (st a fp fn C k).run - 1 := by
  rw [st_succ, nxt, if_pos h]

lemma run_block (n : ℕ) : ∀ L, (∀ j < L, 0 < (st a fp fn C (n + j)).run) →
    (st a fp fn C (n + L)).run + L = (st a fp fn C n).run := by
  intro L
  induction L with
  | zero => intro _; rfl
  | succ L ih =>
    intro h
    have h1 := ih fun j hj ↦ h j (by omega)
    have h2 := h L (by omega)
    rw [show n + (L + 1) = (n + L) + 1 from rfl, run_succ_of_pos h2]
    omega

section Final

variable (hδ : 0 < δ) (hp : ∀ j, δ ≤ a (fp j) ∧ a (fp j) ≤ C)
  (hn : ∀ j, -C ≤ a (fn j) ∧ a (fn j) ≤ -δ) (hz : ∀ j, a (fz j) = 0)
include hδ hp hn hz

omit hz in
lemma pos_run_of_eq_zero {k : ℕ} (h : a (arr a fp fn fz C k) = 0) : 0 < (st a fp fn C k).run := by
  rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := fz) k with
    ⟨hr, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, h1, -⟩
  · exact hr
  · rw [h1] at h; linarith [(hp ((st a fp fn C k).ip)).1]
  · rw [h1] at h; linarith [(hn ((st a fp fn C k).ineg)).2]

theorem arr_injective (hfp : Function.Injective fp) (hfn : Function.Injective fn)
    (hfz : Function.Injective fz) : Function.Injective (arr a fp fn fz C) := by
  have key : ∀ k k', k < k' → arr a fp fn fz C k ≠ arr a fp fn fz C k' := by
    intro k k' hlt heq
    have hmz : (st a fp fn C (k + 1)).iz ≤ (st a fp fn C k').iz :=
      iz_mono (a := a) (fp := fp) (fn := fn) (C := C) (show k + 1 ≤ k' by omega)
    have hmp : (st a fp fn C (k + 1)).ip ≤ (st a fp fn C k').ip :=
      ip_mono (a := a) (fp := fp) (fn := fn) (C := C) (show k + 1 ≤ k' by omega)
    have hmn : (st a fp fn C (k + 1)).ineg ≤ (st a fp fn C k').ineg :=
      ineg_mono (a := a) (fp := fp) (fn := fn) (C := C) (show k + 1 ≤ k' by omega)
    have hva := congrArg a heq
    rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := fz) k with
      ⟨-, h1, h2, -⟩ | ⟨-, -, h1, -, h2, -⟩ | ⟨-, -, h1, -, -, h2, -⟩ <;>
    rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := fz) k' with
      ⟨-, h1', -⟩ | ⟨-, -, h1', -⟩ | ⟨-, -, h1', -⟩ <;>
    rw [h1, h1'] at heq hva
    · have := hfz heq; omega
    · linarith [hz ((st a fp fn C k).iz), (hp ((st a fp fn C k').ip)).1]
    · linarith [hz ((st a fp fn C k).iz), (hn ((st a fp fn C k').ineg)).2]
    · linarith [hz ((st a fp fn C k').iz), (hp ((st a fp fn C k).ip)).1]
    · have := hfp heq; omega
    · linarith [(hn ((st a fp fn C k').ineg)).2, (hp ((st a fp fn C k).ip)).1]
    · linarith [hz ((st a fp fn C k').iz), (hn ((st a fp fn C k).ineg)).2]
    · linarith [(hn ((st a fp fn C k).ineg)).2, (hp ((st a fp fn C k').ip)).1]
    · have := hfn heq; omega
  intro k k' heq
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact key k k' h heq
  · exact key k' k h heq.symm

omit hz in
theorem arr_surjective
    (hcov : ∀ i, (0 < a i → ∃ j, fp j = i) ∧ (a i < 0 → ∃ j, fn j = i) ∧
      (a i = 0 → ∃ j, fz j = i)) : Function.Surjective (arr a fp fn fz C) := by
  intro i
  rcases lt_trichotomy (a i) 0 with hi | hi | hi
  · obtain ⟨j, rfl⟩ := (hcov i).2.1 hi
    obtain ⟨k, hk1, hk2⟩ := Nat.exists_eq_and_succ_eq_of_unbounded (f := fun k ↦ (st a fp fn C k).ineg) rfl
      (fun k ↦ (counters_succ_le (a := a) (fp := fp) (fn := fn) (C := C) k).2.1)
      (ineg_unbounded hδ hp hn) j
    refine ⟨k, ?_⟩
    rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := fz) k with
      ⟨-, -, -, -, h3, -⟩ | ⟨-, -, -, -, -, h3, -⟩ | ⟨-, -, h1, -⟩
    · omega
    · omega
    · rw [h1, hk1]
  · obtain ⟨j, rfl⟩ := (hcov i).2.2 hi
    obtain ⟨k, hk1, hk2⟩ := Nat.exists_eq_and_succ_eq_of_unbounded (f := fun k ↦ (st a fp fn C k).iz) rfl
      (fun k ↦ (counters_succ_le (a := a) (fp := fp) (fn := fn) (C := C) k).2.2)
      (iz_unbounded hδ hp hn) j
    refine ⟨k, ?_⟩
    rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := fz) k with
      ⟨-, h1, -⟩ | ⟨-, -, -, h3, -⟩ | ⟨-, -, -, h3, -⟩
    · rw [h1, hk1]
    · omega
    · omega
  · obtain ⟨j, rfl⟩ := (hcov i).1 hi
    obtain ⟨k, hk1, hk2⟩ := Nat.exists_eq_and_succ_eq_of_unbounded (f := fun k ↦ (st a fp fn C k).ip) rfl
      (fun k ↦ (counters_succ_le (a := a) (fp := fp) (fn := fn) (C := C) k).1)
      (ip_unbounded hδ hp hn) j
    refine ⟨k, ?_⟩
    rcases step_cases (a := a) (fp := fp) (fn := fn) (C := C) (fz := fz) k with
      ⟨-, -, -, h3, -⟩ | ⟨-, -, h1, -⟩ | ⟨-, -, -, -, h3, -⟩
    · omega
    · rw [h1, hk1]
    · omega

omit hz in
/-- `h ≤ 1 + √(2 k)`. -/
lemma h_le_sqrt (k : ℕ) : ((st a fp fn C k).h : ℝ) ≤ 1 + √(2 * k) := by
  have h1 := h_sq_le hδ hp hn k
  set H : ℝ := ((st a fp fn C k).h : ℝ)
  by_contra hcon
  push Not at hcon
  have hs0 := Real.sqrt_nonneg (2 * (k : ℝ))
  have hs := Real.sq_sqrt (show (0 : ℝ) ≤ 2 * k by positivity)
  nlinarith

omit hz in
/-- `|D| ≤ A (h + 1)` with `A = C (C / δ + 4)`. -/
lemma abs_D_le (k : ℕ) :
    |(st a fp fn C k).D| ≤ C * (C / δ + 4) * ((st a fp fn C k).h + 1) := by
  have hI := inv_st hδ hp hn k
  have hN := N_le hδ hp hn k
  obtain ⟨-, -, -, -, -, -, h7, -⟩ := hI
  have hC : 0 ≤ C := hδ.le.trans ((hp 0).1.trans (hp 0).2)
  have hCδ : 0 ≤ C / δ := div_nonneg hC hδ.le
  push_cast at hN
  have : (st a fp fn C k).ip + ((st a fp fn C k).ineg : ℝ) + 2 * (st a fp fn C k).h + 1 ≤
      (C / δ + 4) * ((st a fp fn C k).h + 1) := by nlinarith
  calc _ ≤ C * ((st a fp fn C k).ip + ((st a fp fn C k).ineg : ℝ) + 2 * (st a fp fn C k).h + 1) :=
        h7
    _ ≤ C * ((C / δ + 4) * ((st a fp fn C k).h + 1)) := mul_le_mul_of_nonneg_left this hC
    _ = _ := by ring

omit hz in
theorem tendsto_D_div : Tendsto (fun k : ℕ ↦ (st a fp fn C k).D / k) atTop (𝓝 0) := by
  have hC : 0 ≤ C := hδ.le.trans ((hp 0).1.trans (hp 0).2)
  set A : ℝ := C * (C / δ + 4) with hA
  have hA0 : 0 ≤ A := mul_nonneg hC (by positivity)
  have hlim : Tendsto (fun k : ℕ ↦ 4 * A * (√(k : ℝ))⁻¹) atTop (𝓝 0) := by
    have := (tendsto_inv_atTop_zero.comp (Real.tendsto_sqrt_atTop.comp
      tendsto_natCast_atTop_atTop)).const_mul (4 * A)
    simpa using this
  refine squeeze_zero_norm' ?_ hlim
  filter_upwards [eventually_ge_atTop 1] with k hk
  have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hsk : 1 ≤ √(k : ℝ) := Real.one_le_sqrt.2 hk1
  have hsq : √(k : ℝ) * √(k : ℝ) = k := Real.mul_self_sqrt (by positivity)
  have h2 : √(2 * (k : ℝ)) ≤ 2 * √(k : ℝ) := by
    rw [Real.sqrt_mul (by norm_num)]
    have : √(2 : ℝ) ≤ 2 := by
      rw [Real.sqrt_le_left (by norm_num)]; norm_num
    nlinarith [Real.sqrt_nonneg (k : ℝ)]
  have hD := abs_D_le hδ hp hn k
  have hh := h_le_sqrt hδ hp hn k
  have hD' : |(st a fp fn C k).D| ≤ 4 * A * √(k : ℝ) := by
    calc _ ≤ A * ((st a fp fn C k).h + 1) := hD
      _ ≤ A * (4 * √(k : ℝ)) := mul_le_mul_of_nonneg_left (by linarith) hA0
      _ = _ := by ring
  rw [Real.norm_eq_abs, abs_div, Nat.abs_cast, div_le_iff₀ (by linarith)]
  calc _ ≤ 4 * A * √(k : ℝ) := hD'
    _ = 4 * A * (√(k : ℝ))⁻¹ * (√(k : ℝ) * √(k : ℝ)) := by field_simp
    _ = _ := by rw [hsq]

omit hz in
theorem not_hasGaps_arr : ¬ HasGaps fun n ↦ a (arr a fp fn fz C n) := by
  rintro ⟨η, hη, hgap⟩
  obtain ⟨N, hN, M, hM, hzero⟩ := hgap (⌈(3 * η + 2) / η ^ 2 + 2 / η⌉₊ + 1)
  have hN1 : (3 * η + 2) / η ^ 2 + 2 / η < N := by
    have := Nat.le_ceil ((3 * η + 2) / η ^ 2 + 2 / η)
    have h2 : ((⌈(3 * η + 2) / η ^ 2 + 2 / η⌉₊ + 1 : ℕ) : ℝ) ≤ N := by exact_mod_cast hN
    push_cast at h2
    linarith
  have hpos1 : 0 ≤ (3 * η + 2) / η ^ 2 := by positivity
  have hηN : 2 < η * N := by
    have : 2 / η < N := by linarith
    rwa [div_lt_iff₀ hη, mul_comm] at this
  have hMN : N + 2 ≤ M := by
    have : (N : ℝ) + 2 < M := by nlinarith
    exact_mod_cast this.le
  -- the run of zeros `N + 1, …, M - 1`
  set L := M - N - 1 with hL
  have hrun : ∀ j < L, 0 < (st a fp fn C (N + 1 + j)).run := fun j hj ↦
    pos_run_of_eq_zero hδ hp hn (hzero _ (by omega) (by omega))
  have hb := run_block (a := a) (fp := fp) (fn := fn) (C := C) (N + 1) L hrun
  obtain ⟨-, hrh, -⟩ := inv_st hδ hp hn (N + 1)
  have hLH : L ≤ (st a fp fn C (N + 1)).h := by omega
  have hsq := h_sq_le hδ hp hn (N + 1)
  set H : ℝ := ((st a fp fn C (N + 1)).h : ℝ)
  have hLR : (L : ℝ) = M - N - 1 := by
    rw [hL, Nat.cast_sub (by omega), Nat.cast_sub (by omega)]; push_cast; ring
  have hy : η * N - 1 ≤ H := by
    have : (L : ℝ) ≤ H := Nat.cast_le.2 hLH
    nlinarith
  set y := η * N - 1
  have hy1 : 1 ≤ y := by linarith
  have hmono : y * y - y ≤ H * H - H := by nlinarith
  push_cast at hsq
  have h1 : η ^ 2 * N ^ 2 ≤ (3 * η + 2) * N := by nlinarith
  have hN0 : (0 : ℝ) < N := by
    have : (0 : ℝ) < η * N := by linarith
    exact pos_of_mul_pos_right this hη.le
  have h2 : η ^ 2 * N ≤ 3 * η + 2 := by nlinarith
  have h3 : (3 * η + 2) / η ^ 2 < N := by
    have : 0 ≤ 2 / η := by positivity
    linarith
  rw [div_lt_iff₀ (by positivity)] at h3
  linarith

/-- **The dense arrangement.** All terms arranged so that the series is `C₁`-summable to `0`
without long gaps of zeros. -/
theorem exists_perm (hfp : Function.Injective fp) (hfn : Function.Injective fn)
    (hfz : Function.Injective fz)
    (hcov : ∀ i, (0 < a i → ∃ j, fp j = i) ∧ (a i < 0 → ∃ j, fn j = i) ∧
      (a i = 0 → ∃ j, fz j = i)) :
    ∃ π : Equiv.Perm ℕ, Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 0) ∧ ¬ HasGaps (a ∘ π) := by
  refine ⟨Equiv.ofBijective _ ⟨arr_injective hδ hp hn hz hfp hfn hfz,
    arr_surjective hδ hp hn hcov⟩, ?_, not_hasGaps_arr hδ hp hn⟩
  have : cesaroMean (a ∘ (Equiv.ofBijective _ ⟨arr_injective hδ hp hn hz hfp hfn hfz,
      arr_surjective hδ hp hn hcov⟩)) = fun k : ℕ ↦ (st a fp fn C k).D / k :=
    funext fun k ↦ cesaroMean_arr hz k
  rw [this]
  exact tendsto_D_div hδ hp hn

end Final

end Funktor.P28.Dwell

namespace Funktor.P28

/-- **Bounded terms.** If the terms satisfy `δ ≤ |a n| ≤ C` when nonzero and there are infinitely
many positive, negative and zero terms, some rearrangement is `C₁`-summable to `0` and has no long
gaps of zeros. -/
theorem exists_perm_not_hasGaps_of_bounded {a : ℕ → ℝ} {C δ : ℝ} (hδ : 0 < δ)
    (hb : ∀ n, |a n| ≤ C) (hlow : ∀ n, a n ≠ 0 → δ ≤ |a n|) (hP : {i | 0 < a i}.Infinite)
    (hN : {i | a i < 0}.Infinite) (hZ : {i | a i = 0}.Infinite) :
    ∃ π : Equiv.Perm ℕ, Tendsto (cesaroMean (a ∘ π)) atTop (𝓝 0) ∧ ¬ HasGaps (a ∘ π) := by
  classical
  have mp : ∀ j, 0 < a (Nat.nth (fun i ↦ 0 < a i) j) := Nat.nth_mem_of_infinite hP
  have mn : ∀ j, a (Nat.nth (fun i ↦ a i < 0) j) < 0 := Nat.nth_mem_of_infinite hN
  have mz : ∀ j, a (Nat.nth (fun i ↦ a i = 0) j) = 0 := Nat.nth_mem_of_infinite hZ
  refine Dwell.exists_perm (C := C) hδ (fun j ↦ ?_) (fun j ↦ ?_) mz (Nat.nth_injective hP)
    (Nat.nth_injective hN) (Nat.nth_injective hZ) fun i ↦
      ⟨fun h ↦ ⟨_, Nat.nth_count (p := fun i ↦ 0 < a i) h⟩,
        fun h ↦ ⟨_, Nat.nth_count (p := fun i ↦ a i < 0) h⟩,
        fun h ↦ ⟨_, Nat.nth_count (p := fun i ↦ a i = 0) h⟩⟩
  · have h1 := hlow _ (mp j).ne'
    have h2 := hb (Nat.nth (fun i ↦ 0 < a i) j)
    rw [abs_of_pos (mp j)] at h1 h2
    exact ⟨h1, h2⟩
  · have h1 := hlow _ (mn j).ne
    have h2 := hb (Nat.nth (fun i ↦ a i < 0) j)
    rw [abs_of_neg (mn j)] at h1 h2
    constructor <;> linarith

end Funktor.P28
