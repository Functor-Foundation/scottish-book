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
import Funktor.Open.P58.Checker
import Funktor.Open.P58.Order

/-!
# Proper parts of normal terms

`Tm.D a` lists terms for the maximal proper parts of the space of `a`. We prove:

* `Tm.fe_of_mem_D`: every term of `D a` embeds in finitely many copies of `a`;
* `Tm.fe_D_false`: if `a` is *normal* (a sum of pairwise incomparable primes, hereditarily), then
  `a` does not embed in finitely many copies of a term of `D a`;
* `Tm.fe_dT_self`: a normal prime does not embed in finitely many copies of its proper part.
-/

namespace Funktor.Open.P58

namespace Tm

theorem fe_sumL {l : List Tm} {s : Tm} (h : ∀ t ∈ l, fe t s = true) : fe (sumL l) s = true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change fe (sum x (sumL l)) s = true
    rw [fe_sum, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)⟩

theorem fe_mem_sumL {l : List Tm} {t : Tm} (h : t ∈ l) : fe t (sumL l) = true :=
  (fe_iff _ _).mpr (FinEmb.of_emb (emb_sumL h))

theorem fe_sum_left (a b : Tm) : fe a (sum a b) = true :=
  (fe_iff _ _).mpr (FinEmb.of_emb (emb_inl (X := a.space) (Y := b.space)))

theorem fe_sum_right (a b : Tm) : fe b (sum a b) = true :=
  (fe_iff _ _).mpr (FinEmb.of_emb (emb_inr (X := a.space) (Y := b.space)))

/-- Countably many copies of a term embed in the cone over it. -/
theorem fo_self_cone (a : Tm) : fo a (cone a) = true :=
  (fo_iff _ _).mpr (FinEmb.of_emb (emb_sigma_scone (X := fun _ ↦ a.space)))

theorem fe_self_om (a : Tm) : fe a (om a) = true :=
  (fe_iff _ _).mpr (FinEmb.of_emb (emb_sigma_nat_self (X := a.space)))

/-- Countable sums are monotone. -/
theorem fo_om_of_fe {a b : Tm} (h : fe a b = true) : fo a (om b) = true := by
  obtain ⟨k, hk⟩ := (fe_iff _ _).mp h
  refine (fo_iff _ _).mpr (FinEmb.of_emb ?_)
  exact (Emb.sigma (X := fun _ ↦ a.space) (Y := fun _ ↦ Σ _ : Fin k, b.space) fun _ ↦ hk).trans
    ((Emb.sigma (X := fun _ ↦ Σ _ : Fin k, b.space) (Y := fun _ ↦ Σ _ : ℕ, b.space)
      fun _ ↦ fin_sigma_emb_nat_sigma k).trans sigma_nat_sigma_nat)

/-- Cones are monotone. -/
theorem fe_cone_of_fe {a b : Tm} (h : fe a b = true) : fe (cone a) (cone b) = true := by
  rw [fe_cone_cone, h, Bool.or_true]

/-- Every proper part embeds in finitely many copies of the whole. -/
theorem fe_of_mem_D : ∀ (a : Tm) {a' : Tm}, a' ∈ D a → fe a' a = true
  | zero, a', h => by simp [D] at h
  | pt, a', h => by
    obtain rfl : a' = zero := by simpa [D] using h
    rfl
  | cone a, a', h => by
    obtain rfl : a' = sum (om a) (sumL ((D a).map cone)) := by simpa [D] using h
    rw [fe_sum, Bool.and_eq_true]
    refine ⟨fo_self_cone a, fe_sumL fun t ht ↦ ?_⟩
    obtain ⟨a'', ha'', rfl⟩ := List.mem_map.mp ht
    exact fe_cone_of_fe (fe_of_mem_D a ha'')
  | om a, a', h => by
    obtain rfl : a' = sum a (sumL ((D a).map om)) := by simpa [D] using h
    rw [fe_sum, Bool.and_eq_true]
    refine ⟨fe_self_om a, fe_sumL fun t ht ↦ ?_⟩
    obtain ⟨a'', ha'', rfl⟩ := List.mem_map.mp ht
    rw [fe_om]
    exact fo_om_of_fe (fe_of_mem_D a ha'')
  | sum a b, a', h => by
    simp only [D, List.mem_append, List.mem_map] at h
    rcases h with ⟨a'', ha'', rfl⟩ | ⟨b'', hb'', rfl⟩
    · rw [fe_sum, Bool.and_eq_true]
      exact ⟨fe_trans (fe_of_mem_D a ha'') (fe_sum_left a b), fe_sum_right a b⟩
    · rw [fe_sum, Bool.and_eq_true]
      exact ⟨fe_sum_left a b, fe_trans (fe_of_mem_D b hb'') (fe_sum_right a b)⟩

/-- A prime embeds in finitely many copies of a sum only if it does so for a summand. -/
theorem fe_prime_sum : ∀ {p : Tm}, primeAtom p = true → ∀ x y : Tm,
    fe p (sum x y) = (fe p x || fe p y)
  | pt, _, _, _ => rfl
  | cone _, _, _, _ => rfl
  | om pt, _, _, _ => rfl
  | om (cone _), _, _, _ => rfl

theorem fe_prime_zero : ∀ {p : Tm}, primeAtom p = true → fe p zero = false
  | pt, _ => rfl
  | cone _, _ => rfl
  | om pt, _ => rfl
  | om (cone _), _ => rfl

/-- A prime embedded in finitely many copies of a term embeds in finitely many copies of one of
its atoms. -/
theorem exists_atom_of_fe {p : Tm} (hp : primeAtom p = true) :
    ∀ b : Tm, fe p b = true → ∃ q ∈ atoms b, fe p q = true
  | zero, h => by rw [fe_prime_zero hp] at h; exact absurd h (by simp)
  | pt, h => ⟨pt, List.mem_singleton.mpr rfl, h⟩
  | cone b, h => ⟨cone b, List.mem_singleton.mpr rfl, h⟩
  | om b, h => ⟨om b, List.mem_singleton.mpr rfl, h⟩
  | sum b c, h => by
    rw [fe_prime_sum hp, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨q, hq, hpq⟩ := exists_atom_of_fe hp b h
      exact ⟨q, List.mem_append_left _ hq, hpq⟩
    · obtain ⟨q, hq, hpq⟩ := exists_atom_of_fe hp c h
      exact ⟨q, List.mem_append_right _ hq, hpq⟩

/-- A term embeds in finitely many copies of `s` if all its atoms do. -/
theorem fe_of_atoms : ∀ (a : Tm) {s : Tm}, (∀ p ∈ atoms a, fe p s = true) → fe a s = true
  | zero, _, _ => rfl
  | pt, _, h => h pt (List.mem_singleton.mpr rfl)
  | cone a, _, h => h (cone a) (List.mem_singleton.mpr rfl)
  | om a, _, h => h (om a) (List.mem_singleton.mpr rfl)
  | sum a b, s, h => by
    rw [fe_sum, Bool.and_eq_true]
    exact ⟨fe_of_atoms a fun p hp ↦ h p (List.mem_append_left _ hp),
      fe_of_atoms b fun p hp ↦ h p (List.mem_append_right _ hp)⟩

/-- A normal term: a sum of pairwise incomparable primes, whose cones are over normal terms. -/
def normal : Tm → Bool
  | zero => false
  | pt => true
  | cone a => normal a
  | om pt => true
  | om (cone a) => normal a
  | om _ => false
  | sum a b => normal a && (normal b &&
      (atoms a).all fun p ↦ (atoms b).all fun q ↦ !fe p q && !fe q p)

theorem primeAtom_of_normal : ∀ {a : Tm}, normal a = true → ∀ p ∈ atoms a, primeAtom p = true
  | pt, _, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | cone a, _, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | om pt, _, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | om (cone a), _, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    rfl
  | sum a b, h, p, hp => by
    simp only [normal, Bool.and_eq_true] at h
    rcases List.mem_append.mp hp with hp | hp
    · exact primeAtom_of_normal h.1 p hp
    · exact primeAtom_of_normal h.2.1 p hp

theorem nonempty_of_normal : ∀ {a : Tm}, normal a = true → a.nonempty = true
  | pt, _ => rfl
  | cone _, _ => rfl
  | om pt, _ => rfl
  | om (cone _), _ => rfl
  | sum a b, h => by
    simp only [normal, Bool.and_eq_true] at h
    simp [nonempty, nonempty_of_normal h.1]

/-- A cone embedded in finitely many copies of a sum of a list embeds in a member. -/
theorem exists_of_fe_cone_sumL {a : Tm} :
    ∀ l : List Tm, fe (cone a) (sumL l) = true → ∃ t ∈ l, fe (cone a) t = true
  | [], h => by
    change fe (cone a) zero = true at h
    rw [fe_cone_zero] at h
    exact absurd h (by simp)
  | x :: l, h => by
    change fe (cone a) (sum x (sumL l)) = true at h
    rw [fe_cone_sum, Bool.or_eq_true] at h
    rcases h with h | h
    · exact ⟨x, List.mem_cons_self, h⟩
    · obtain ⟨t, ht, h'⟩ := exists_of_fe_cone_sumL l h
      exact ⟨t, List.mem_cons_of_mem _ ht, h'⟩

/-- The cone over a normal term does not embed in finitely many copies of its proper part. -/
theorem fe_cone_D_false {a : Tm} (ha : normal a = true)
    (ih : ∀ a' ∈ D a, fe a a' = false) :
    fe (cone a) (sum (om a) (sumL ((D a).map cone))) = false := by
  have hne := nonempty_of_normal ha
  rw [fe_cone_sum, fe_cone_om, fe_cone_self hne, Bool.false_or]
  by_contra h
  obtain ⟨t, ht, h'⟩ := exists_of_fe_cone_sumL _ (by simpa using h)
  obtain ⟨a'', ha'', rfl⟩ := List.mem_map.mp ht
  rw [fe_cone_cone, Bool.or_eq_true] at h'
  rcases h' with h' | h'
  · have := fe_trans h' (fe_of_mem_D a ha'')
    rw [fe_cone_self hne] at this
    exact absurd this (by simp)
  · rw [ih a'' ha''] at h'
    exact absurd h' (by simp)

/-- A normal term does not embed in finitely many copies of any of its proper parts. -/
theorem fe_D_false : ∀ {a : Tm}, normal a = true → ∀ a' ∈ D a, fe a a' = false
  | pt, _, a', h => by
    obtain rfl : a' = zero := by simpa [D] using h
    rfl
  | cone a, ha, a', h => by
    obtain rfl : a' = sum (om a) (sumL ((D a).map cone)) := by simpa [D] using h
    have ha' : normal a = true := ha
    exact fe_cone_D_false ha' (fe_D_false ha')
  | om pt, _, a', h => by
    obtain rfl : a' = sum pt (sumL ((D pt).map om)) := by simpa [D] using h
    rfl
  | om (cone a), ha, a', h => by
    obtain rfl : a' = sum (cone a) (sumL ((D (cone a)).map om)) := by simpa [D] using h
    have ha' : normal a = true := ha
    have hne := nonempty_of_normal ha'
    have hd := fe_cone_D_false ha' (fe_D_false ha')
    change fo (cone a) (sum (cone a)
      (sum (om (sum (om a) (sumL ((D a).map cone)))) zero)) = false
    rw [fo_cone_sum, fo_cone_cone, fe_cone_self hne, fo_cone_sum, fo_cone_om, hd, fo_cone_zero]
    rfl
  | sum a b, hab, a', h => by
    simp only [normal, Bool.and_eq_true] at hab
    obtain ⟨ha, hb, hinc⟩ := hab
    simp only [D, List.mem_append, List.mem_map] at h
    rcases h with ⟨a'', ha'', rfl⟩ | ⟨b'', hb'', rfl⟩
    · by_contra hcon
      have hcon' : fe (sum a b) (sum a'' b) = true := by simpa using hcon
      rw [fe_sum, Bool.and_eq_true] at hcon'
      have hall : ∀ p ∈ atoms a, fe p a'' = true := by
        intro p hp
        have hpr := primeAtom_of_normal ha p hp
        have h1 := fe_trans ((fe_iff _ _).mpr (FinEmb.of_emb (atom_emb hp))) hcon'.1
        rw [fe_prime_sum hpr, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · exact h1
        · obtain ⟨q, hq, hpq⟩ := exists_atom_of_fe hpr b h1
          have := List.all_eq_true.mp (List.all_eq_true.mp hinc p hp) q hq
          simp [hpq] at this
      have := fe_of_atoms a hall
      rw [fe_D_false ha a'' ha''] at this
      exact absurd this (by simp)
    · by_contra hcon
      have hcon' : fe (sum a b) (sum a b'') = true := by simpa using hcon
      rw [fe_sum, Bool.and_eq_true] at hcon'
      have hall : ∀ q ∈ atoms b, fe q b'' = true := by
        intro q hq
        have hpr := primeAtom_of_normal hb q hq
        have h1 := fe_trans ((fe_iff _ _).mpr (FinEmb.of_emb (atom_emb hq))) hcon'.2
        rw [fe_prime_sum hpr, Bool.or_eq_true] at h1
        rcases h1 with h1 | h1
        · obtain ⟨p, hp, hqp⟩ := exists_atom_of_fe hpr a h1
          have := List.all_eq_true.mp (List.all_eq_true.mp hinc p hp) q hq
          simp [hqp] at this
        · exact h1
      have := fe_of_atoms b hall
      rw [fe_D_false hb b'' hb''] at this
      exact absurd this (by simp)

/-- A normal prime does not embed in finitely many copies of its proper part. -/
theorem fe_dT_self {p : Tm} (hn : normal p = true) (hp : primeAtom p = true) :
    fe p (dT p) = false := by
  have key : ∀ l : List Tm, (∀ t ∈ l, fe p t = false) → fe p (sumL l) = false := by
    intro l
    induction l with
    | nil => intro _; exact fe_prime_zero hp
    | cons x l ih =>
      intro h
      change fe p (sum x (sumL l)) = false
      rw [fe_prime_sum hp, h x List.mem_cons_self,
        ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)]
      rfl
  exact key (D p) (fe_D_false hn)

end Tm

end Funktor.Open.P58
