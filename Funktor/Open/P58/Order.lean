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
import Funktor.Open.P58.Terms

/-!
# Rules for the decision procedure and the height of a term

The equations of `Tm.fe` and `Tm.fo` on cones, countable sums and sums (they hold by definition),
transitivity, and the height `Tm.ht`: the nesting depth of cones over nonempty terms. The main
result is `Tm.ht_le_of_fe`: if the space of `t` embeds in finitely many copies of the space of
`s`, then `ht t ≤ ht s`. Consequently the cone over a nonempty term does not embed in finitely
many copies of that term (`Tm.fe_cone_self`).
-/

namespace Funktor.Open.P58

namespace Tm

theorem fe_zero (s : Tm) : fe zero s = true := rfl

theorem fo_zero (s : Tm) : fo zero s = true := rfl

theorem fe_pt (s : Tm) : fe pt s = s.nonempty := rfl

theorem fo_pt (s : Tm) : fo pt s = s.infinite := rfl

theorem fe_om (a s : Tm) : fe (om a) s = fo a s := rfl

theorem fo_om (a s : Tm) : fo (om a) s = fo a s := rfl

theorem fe_sum (a b s : Tm) : fe (sum a b) s = (fe a s && fe b s) := rfl

theorem fo_sum (a b s : Tm) : fo (sum a b) s = (fo a s && fo b s) := rfl

theorem fe_cone_zero (a : Tm) : fe (cone a) zero = false := rfl

theorem fe_cone_pt (a : Tm) : fe (cone a) pt = !a.nonempty := rfl

theorem fe_cone_cone (a b : Tm) : fe (cone a) (cone b) = (fe (cone a) b || fe a b) := rfl

theorem fe_cone_om (a b : Tm) : fe (cone a) (om b) = fe (cone a) b := rfl

theorem fe_cone_sum (a b c : Tm) :
    fe (cone a) (sum b c) = (fe (cone a) b || fe (cone a) c) := rfl

theorem fo_cone_zero (a : Tm) : fo (cone a) zero = false := rfl

theorem fo_cone_pt (a : Tm) : fo (cone a) pt = false := rfl

theorem fo_cone_cone (a b : Tm) : fo (cone a) (cone b) = fe (cone a) b := rfl

theorem fo_cone_om (a b : Tm) : fo (cone a) (om b) = fe (cone a) b := rfl

theorem fo_cone_sum (a b c : Tm) :
    fo (cone a) (sum b c) = (fo (cone a) b || fo (cone a) c) := rfl

theorem fe_refl (t : Tm) : fe t t = true := (fe_iff t t).mpr (FinEmb.of_emb (Emb.refl _))

theorem fe_trans {a b c : Tm} (h : fe a b = true) (h' : fe b c = true) : fe a c = true :=
  (fe_iff a c).mpr (((fe_iff a b).mp h).trans ((fe_iff b c).mp h'))

theorem fo_trans {a b c : Tm} (h : fo a b = true) (h' : fe b c = true) : fo a c = true :=
  (fo_iff a c).mpr (((fo_iff a b).mp h).trans ((fe_iff b c).mp h'))

/-- A nonempty space embeds only in nonempty spaces. -/
theorem nonempty_of_fe {a b : Tm} (h : fe a b = true) (ha : a.nonempty = true) :
    b.nonempty = true := by
  obtain ⟨x⟩ := (nonempty_iff a).mp ha
  obtain ⟨k, f, -⟩ := (fe_iff a b).mp h
  exact (nonempty_iff b).mpr ⟨(f x).2⟩

/-- The height of a term: the nesting depth of cones over nonempty terms. -/
def ht : Tm → ℕ
  | zero => 0
  | pt => 0
  | cone a => if a.nonempty then ht a + 1 else 0
  | om a => ht a
  | sum a b => max (ht a) (ht b)

theorem ht_cone_of_nonempty {a : Tm} (ha : a.nonempty = true) : ht (cone a) = ht a + 1 := by
  simp [ht, ha]

theorem ht_le_cone (a : Tm) : ht a ≤ ht (cone a) := by
  by_cases ha : a.nonempty = true
  · rw [ht_cone_of_nonempty ha]
    exact Nat.le_succ _
  · have h0 : ∀ t : Tm, t.nonempty = false → ht t = 0 := by
      intro t
      induction t with
      | zero => intro _; rfl
      | pt => intro h; simp [nonempty] at h
      | cone a _ => intro h; simp [nonempty] at h
      | om a ih => intro h; exact ih h
      | sum a b iha ihb =>
        intro h
        simp only [nonempty, Bool.or_eq_false_iff] at h
        simp [ht, iha h.1, ihb h.2]
    rw [h0 a (by simpa using ha)]
    exact Nat.zero_le _

/-- The cone over `a` embeds in `s` only if `s` is at least as high as the cone. -/
theorem ht_le_of_coneIn {a : Tm} (iha : ∀ s : Tm, fe a s = true → ht a ≤ ht s) :
    ∀ s : Tm, fe (cone a) s = true → ht (cone a) ≤ ht s
  | zero, h => by simp [fe_cone_zero] at h
  | pt, h => by
    rw [fe_cone_pt] at h
    have ha : a.nonempty = false := by simpa using h
    simp [ht, ha]
  | cone b, h => by
    rw [fe_cone_cone, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (ht_le_of_coneIn iha b h).trans (ht_le_cone b)
    · by_cases ha : a.nonempty = true
      · rw [ht_cone_of_nonempty ha, ht_cone_of_nonempty (nonempty_of_fe h ha)]
        exact Nat.succ_le_succ (iha b h)
      · have ha' : a.nonempty = false := by simpa using ha
        simp [ht, ha']
  | om b, h => by
    rw [fe_cone_om] at h
    exact ht_le_of_coneIn iha b h
  | sum b c, h => by
    rw [fe_cone_sum, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (ht_le_of_coneIn iha b h).trans (le_max_left _ _)
    · exact (ht_le_of_coneIn iha c h).trans (le_max_right _ _)

/-- Countably many copies of the cone over `a` embed in `s` only if `s` is at least as high. -/
theorem ht_le_of_omConeIn {a : Tm} (ihc : ∀ s : Tm, fe (cone a) s = true → ht (cone a) ≤ ht s) :
    ∀ s : Tm, fo (cone a) s = true → ht (cone a) ≤ ht s
  | zero, h => by simp [fo_cone_zero] at h
  | pt, h => by simp [fo_cone_pt] at h
  | cone b, h => by
    rw [fo_cone_cone] at h
    exact (ihc b h).trans (ht_le_cone b)
  | om b, h => by
    rw [fo_cone_om] at h
    exact ihc b h
  | sum b c, h => by
    rw [fo_cone_sum, Bool.or_eq_true] at h
    rcases h with h | h
    · exact (ht_le_of_omConeIn ihc b h).trans (le_max_left _ _)
    · exact (ht_le_of_omConeIn ihc c h).trans (le_max_right _ _)

theorem ht_le_aux : ∀ t : Tm, (∀ s : Tm, fe t s = true → ht t ≤ ht s) ∧
    (∀ s : Tm, fo t s = true → ht t ≤ ht s)
  | zero => ⟨fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
  | pt => ⟨fun _ _ ↦ Nat.zero_le _, fun _ _ ↦ Nat.zero_le _⟩
  | cone a =>
    have h1 := ht_le_of_coneIn (ht_le_aux a).1
    ⟨h1, ht_le_of_omConeIn h1⟩
  | om a => ⟨fun s h ↦ (ht_le_aux a).2 s h, fun s h ↦ (ht_le_aux a).2 s h⟩
  | sum a b =>
    ⟨fun s h ↦ by
      rw [fe_sum, Bool.and_eq_true] at h
      exact max_le ((ht_le_aux a).1 s h.1) ((ht_le_aux b).1 s h.2),
    fun s h ↦ by
      rw [fo_sum, Bool.and_eq_true] at h
      exact max_le ((ht_le_aux a).2 s h.1) ((ht_le_aux b).2 s h.2)⟩

/-- Embeddability in finitely many copies does not decrease the height. -/
theorem ht_le_of_fe {t s : Tm} (h : fe t s = true) : ht t ≤ ht s := (ht_le_aux t).1 s h

/-- Embeddability of countably many copies does not decrease the height. -/
theorem ht_le_of_fo {t s : Tm} (h : fo t s = true) : ht t ≤ ht s := (ht_le_aux t).2 s h

/-- The cone over a nonempty term does not embed in finitely many copies of that term. -/
theorem fe_cone_self {a : Tm} (ha : a.nonempty = true) : fe (cone a) a = false := by
  by_contra h
  have h' := ht_le_of_fe (by simpa using h : fe (cone a) a = true)
  rw [ht_cone_of_nonempty ha] at h'
  exact Nat.not_succ_le_self _ h'

/-- If countably many copies of the cone over `a` embed in the cone over `b`, then the cone over
`a` is strictly lower than the cone over `b` (for nonempty `b`). -/
theorem ht_lt_of_fo_cone_cone {a b : Tm} (h : fo (cone a) (cone b) = true) :
    ht (cone a) < ht (cone b) := by
  rw [fo_cone_cone] at h
  have hb : b.nonempty = true := nonempty_of_fe h rfl
  rw [ht_cone_of_nonempty hb]
  exact Nat.lt_succ_of_le (ht_le_of_fe h)

end Tm

end Funktor.Open.P58
