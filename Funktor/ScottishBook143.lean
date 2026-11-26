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
import FormalConjectures.ScottishBook.«143»
import Mathlib.Computability.Ackermann

/-!
# Scottish Book Problem 143: Mazur's class `K` contains `sgn |x - y|`

Proof of `ScottishBook143.scottish_book_143`, formalizing R. M. Robinson's construction from his
commentary (Mauldin, 2nd ed. 2015, pp. 242–243) step by step; the proofs of the invariant of `R` and
of the power-of-`6` criterion, which he does not spell out, are ours. Inside `K` we get powers
`c ^ x`, the test `[x = 0]`, the predecessor, and a restricted addition: when `G * H = 0`, `G + H`
is the predecessor of `(G + 1) * (H + 1)`. With it, functions can be glued along a test `[C = 0]`.
This allows a recursion for the distance `R m` from `m` to the least power of `6` that is `≥ m`;
then `x = y` exactly when `2 ^ x * 3 ^ y` is a power of `6`, that is when `R (2 ^ x * 3 ^ y) = 0`.

Non-vacuity check (added after an independent review): every member of `K` is primitive
recursive (`inK_primrec`), so the class is a proper one; for instance the Ackermann function is
not in `K` (`not_inK_ack`).
-/

open ScottishBook143

namespace Funktor.ScottishBook143

lemma inK_of_eq {f g : ℕ → ℕ → ℕ} (hf : InK f) (h : f = g) : InK g := h ▸ hf

lemma InK.mul' {a b : ℕ → ℕ → ℕ} (ha : InK a) (hb : InK b) : InK fun x y ↦ a x y * b x y :=
  @InK.comp a b (fun x y ↦ x * y) ha hb InK.mul

lemma InK.succ' {a : ℕ → ℕ → ℕ} (ha : InK a) : InK fun x y ↦ a x y + 1 :=
  @InK.comp a a (fun x _ ↦ x + 1) ha ha InK.succ

/-- Applying a function of one variable (in `K`) to a function of two variables. -/
lemma InK.app {u : ℕ → ℕ} (hu : InK fun x _ ↦ u x) {t : ℕ → ℕ → ℕ} (ht : InK t) :
    InK fun x y ↦ u (t x y) :=
  @InK.comp t t (fun x _ ↦ u x) ht ht hu

lemma InK.const (k : ℕ) : InK fun _ _ ↦ k := by
  induction k with
  | zero => exact InK.zero
  | succ k ih => exact InK.succ' ih

/-- A function of one variable defined by Mazur's recursion. -/
lemma InK.rec1 {a : ℕ → ℕ → ℕ} (ha : InK a) {u : ℕ → ℕ} (h0 : u 0 = 1)
    (hs : ∀ n, u (n + 1) = a n (u n)) : InK fun x _ ↦ u x := by
  refine inK_of_eq (InK.recur ha) ?_
  funext x _
  induction x with
  | zero => exact h0.symm
  | succ n ih => simp only at ih ⊢; rw [hs n, ← ih]

lemma pow_mem (c : ℕ) : InK fun x _ ↦ c ^ x :=
  InK.rec1 (InK.mul' InK.snd (InK.const c)) (pow_zero c) fun n ↦ pow_succ c n

/-- The test `[x = 0]`. -/
def z (x : ℕ) : ℕ := if x = 0 then 1 else 0

/-- The sign `[x > 0]`. -/
def sg (x : ℕ) : ℕ := if x = 0 then 0 else 1

lemma z_mem : InK fun x _ ↦ z x :=
  InK.rec1 InK.zero (by simp [z]) fun n ↦ by simp [z]

lemma sg_mem : InK fun x _ ↦ sg x :=
  inK_of_eq (InK.app z_mem (InK.app z_mem InK.fst)) (by funext x _; simp [z, sg])

lemma pred_mem : InK fun x _ ↦ x - 1 := by
  have hF : InK fun x _ ↦ Nat.rec (motive := fun _ ↦ ℕ) 1 (fun n _ ↦ n) x :=
    InK.recur InK.fst
  refine inK_of_eq (InK.mul' hF (InK.app sg_mem InK.fst)) ?_
  funext x _
  rcases x with _ | n
  · rfl
  · show n * sg (n + 1) = n + 1 - 1
    simp [sg]

/-- Restricted addition: if one summand vanishes, the sum is the predecessor of the product of the
successors, `G + H = P((G + 1)(H + 1))`. -/
lemma add_mem {G H : ℕ → ℕ → ℕ} (hG : InK G) (hH : InK H) (h : ∀ x y, G x y * H x y = 0) :
    InK fun x y ↦ G x y + H x y := by
  refine inK_of_eq (InK.app pred_mem (InK.mul' (InK.succ' hG) (InK.succ' hH))) ?_
  funext x y
  have := h x y
  show (G x y + 1) * (H x y + 1) - 1 = G x y + H x y
  rw [Nat.mul_eq_zero] at this
  rcases this with h0 | h0 <;> rw [h0] <;> simp

/-- Gluing: `A` where `C = 0`, `B` where `C > 0`. -/
lemma glue_mem {A B C : ℕ → ℕ → ℕ} (hA : InK A) (hB : InK B) (hC : InK C) :
    InK fun x y ↦ if C x y = 0 then A x y else B x y := by
  refine inK_of_eq (add_mem (InK.mul' hA (InK.app z_mem hC)) (InK.mul' hB (InK.app sg_mem hC))
    fun x y ↦ ?_) ?_
  · by_cases h : C x y = 0 <;> simp [z, sg, h]
  · funext x y
    by_cases h : C x y = 0 <;> simp [z, sg, h]

/-- Distance to the least power of `6` that is at least the argument (Robinson's `R`; `R 0 = 1`
since `6 ^ 0 = 1`). -/
def R : ℕ → ℕ
  | 0 => 1
  | n + 1 => if R n = 0 then 5 * n - 1 else R n - 1

lemma R_mem : InK fun x _ ↦ R x := by
  have hstep : InK fun n acc ↦ if acc = 0 then 5 * n - 1 else acc - 1 :=
    glue_mem (InK.app pred_mem (InK.mul' (InK.const 5) InK.fst)) (InK.app pred_mem InK.snd)
      InK.snd
  exact InK.rec1 hstep rfl fun n ↦ rfl

/-- The invariant of `R`: `R m = 6 ^ k - m` for the least power `6 ^ k ≥ m`. -/
lemma R_spec (m : ℕ) : ∃ k, m ≤ 6 ^ k ∧ (k = 0 ∨ 6 ^ (k - 1) < m) ∧ R m = 6 ^ k - m := by
  induction m with
  | zero => exact ⟨0, by simp, Or.inl rfl, rfl⟩
  | succ m ih =>
    obtain ⟨k, hk1, hk2, hk3⟩ := ih
    by_cases h : R m = 0
    · have hm : m = 6 ^ k := by omega
      have hpos : 1 ≤ m := hm ▸ Nat.one_le_pow _ _ (by norm_num)
      refine ⟨k + 1, ?_, Or.inr ?_, ?_⟩
      · rw [pow_succ, ← hm]
        omega
      · rw [Nat.add_sub_cancel, ← hm]
        omega
      · simp only [R, h, if_true]
        rw [pow_succ, ← hm]
        omega
    · refine ⟨k, by omega, hk2.imp_right fun h' ↦ by omega, ?_⟩
      simp only [R, h, if_false]
      omega

lemma R_eq_zero_iff {m : ℕ} (hm : 1 ≤ m) : R m = 0 ↔ ∃ j, m = 6 ^ j := by
  obtain ⟨k, hk1, hk2, hk3⟩ := R_spec m
  constructor
  · intro h
    exact ⟨k, by omega⟩
  · rintro ⟨j, rfl⟩
    rcases hk2 with rfl | hk2
    · have : 6 ^ j ≤ 1 := by simpa using hk1
      rw [hk3, pow_zero]
      omega
    · have h1 : j ≤ k := (Nat.pow_le_pow_iff_right (by norm_num)).1 hk1
      have h2 : k - 1 < j := (Nat.pow_lt_pow_iff_right (by norm_num)).1 hk2
      have hjk : j = k := by omega
      rw [hk3, hjk, Nat.sub_self]

lemma val_two (a b : ℕ) : padicValNat 2 (2 ^ a * 3 ^ b) = a := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.pow (p := 2) 3 b,
    padicValNat_primes (by norm_num : (2 : ℕ) ≠ 3), mul_zero, add_zero]

lemma val_three (a b : ℕ) : padicValNat 3 (2 ^ a * 3 ^ b) = b := by
  have : Fact (Nat.Prime 3) := ⟨Nat.prime_three⟩
  rw [padicValNat.mul (by positivity) (by positivity), padicValNat.prime_pow,
    padicValNat.pow (p := 3) 2 a,
    padicValNat_primes (by norm_num : (3 : ℕ) ≠ 2), mul_zero, zero_add]

lemma two_pow_mul_three_pow_eq_six_pow {x y : ℕ} :
    (∃ j, 2 ^ x * 3 ^ y = 6 ^ j) ↔ x = y := by
  constructor
  · rintro ⟨j, hj⟩
    have h6 : (6 : ℕ) ^ j = 2 ^ j * 3 ^ j := by rw [show (6 : ℕ) = 2 * 3 by norm_num, mul_pow]
    rw [h6] at hj
    have h2 := congrArg (padicValNat 2) hj
    have h3 := congrArg (padicValNat 3) hj
    rw [val_two, val_two] at h2
    rw [val_three, val_three] at h3
    omega
  · rintro rfl
    exact ⟨x, by rw [← mul_pow]; norm_num⟩

theorem scottish_book_143 : type_of% ScottishBook143.scottish_book_143 := by
  have h : InK fun x y ↦ sg (R (2 ^ x * 3 ^ y)) :=
    InK.app sg_mem (InK.app R_mem (InK.mul' (pow_mem 2) (InK.app (pow_mem 3) InK.snd)))
  refine inK_of_eq h ?_
  funext x y
  have hm : 1 ≤ 2 ^ x * 3 ^ y := Nat.one_le_iff_ne_zero.2 (by positivity)
  have key : R (2 ^ x * 3 ^ y) = 0 ↔ x = y :=
    (R_eq_zero_iff hm).trans two_pow_mul_three_pow_eq_six_pow
  by_cases hxy : x = y
  · rw [if_pos hxy]
    simp [sg, key.2 hxy]
  · rw [if_neg hxy]
    simp [sg, (not_congr key).2 hxy]

/- ### Non-vacuity: `K` consists of primitive recursive functions -/

/-- Every function in Mazur's class `K` is primitive recursive. -/
theorem inK_primrec {f : ℕ → ℕ → ℕ} (h : InK f) : Primrec₂ f := by
  induction h with
  | fst => exact Primrec.fst
  | snd => exact Primrec.snd
  | zero => exact Primrec.const 0
  | succ => exact Primrec.succ.comp Primrec.fst
  | mul => exact Primrec.nat_mul
  | comp _ _ _ ha hb hc => exact hc.comp ha hb
  | recur _ ha => exact (Primrec.nat_rec₁ 1 ha).comp Primrec.fst

/-- The Ackermann function is not in Mazur's class `K`, so `K` is not the class of all functions. -/
theorem not_inK_ack : ¬ InK ack := fun h ↦ not_primrec₂_ack (inK_primrec h)

end Funktor.ScottishBook143
