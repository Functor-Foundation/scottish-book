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
import Funktor.Open.P58.Shorten

/-!
# The primes below a term

`Tm.primesBelow t` is a finite list of normal primes such that every prime which embeds in
finitely many copies of the space of `t` is equivalent to a member of the list
(`Tm.primesBelow_complete`). Here two terms are equivalent (`Tm.Eqv`) if each embeds in finitely
many copies of the other. So below a given term there are only finitely many primes up to
equivalence.

Auxiliary notions: `Tm.omP p` (the prime `ω·p` for a prime `p`), `Tm.pr t` (primes whose sum is
equivalent to `t`), `Tm.prune l` (an antichain of maximal members of a list) and `Tm.coneOf l`
(a normal form of the cone over the sum of a list of normal primes).
-/

namespace Funktor.Open.P58

namespace Tm

/-- Two terms are equivalent: each embeds in finitely many copies of the other. -/
def Eqv (a b : Tm) : Prop := fe a b = true ∧ fe b a = true

theorem Eqv.refl (a : Tm) : Eqv a a := ⟨fe_refl a, fe_refl a⟩

theorem Eqv.symm {a b : Tm} (h : Eqv a b) : Eqv b a := ⟨h.2, h.1⟩

theorem Eqv.trans {a b c : Tm} (h : Eqv a b) (h' : Eqv b c) : Eqv a c :=
  ⟨fe_trans h.1 h'.1, fe_trans h'.2 h.2⟩

theorem Eqv.cone {a b : Tm} (h : Eqv a b) : Eqv (cone a) (cone b) :=
  ⟨fe_cone_of_fe h.1, fe_cone_of_fe h.2⟩

theorem primeAtom_cases {g : Tm} (h : primeAtom g = true) :
    g = pt ∨ g = om pt ∨ (∃ a, g = cone a) ∨ ∃ a, g = om (cone a) := by
  match g, h with
  | pt, _ => exact Or.inl rfl
  | cone a, _ => exact Or.inr (Or.inr (Or.inl ⟨a, rfl⟩))
  | om pt, _ => exact Or.inr (Or.inl rfl)
  | om (cone a), _ => exact Or.inr (Or.inr (Or.inr ⟨a, rfl⟩))

/-- If `a` embeds in finitely many copies of `b`, then so do countably many copies, provided
countably many copies of `b` embed in `s`. -/
theorem fo_of_fe_of_fo {a b s : Tm} (h : fe a b = true) (h' : fo b s = true) : fo a s = true :=
  fo_trans (fo_om_of_fe h) (by rw [fe_om]; exact h')


/-- The sum of countably many copies of a prime, as a prime. -/
def omP : Tm → Tm
  | om a => om a
  | p => om p

theorem primeAtom_omP : ∀ {p : Tm}, primeAtom p = true → primeAtom (omP p) = true
  | pt, _ => rfl
  | cone _, _ => rfl
  | om pt, _ => rfl
  | om (cone _), _ => rfl

theorem normal_omP : ∀ {p : Tm}, primeAtom p = true → normal p = true → normal (omP p) = true
  | pt, _, _ => rfl
  | cone _, _, h => h
  | om pt, _, _ => rfl
  | om (cone _), _, h => h

theorem fe_omP : ∀ {p : Tm}, primeAtom p = true → ∀ s : Tm, fe (omP p) s = fo p s
  | pt, _, _ => rfl
  | cone _, _, _ => rfl
  | om pt, _, _ => rfl
  | om (cone _), _, _ => rfl

theorem fo_self_omP : ∀ {p : Tm}, primeAtom p = true → fo p (omP p) = true
  | pt, _ => fo_om_of_fe (a := pt) (b := pt) (fe_refl pt)
  | cone a, _ => fo_om_of_fe (a := cone a) (b := cone a) (fe_refl (cone a))
  | om pt, _ => fo_om_of_fe (a := pt) (b := pt) (fe_refl pt)
  | om (cone a), _ => fo_om_of_fe (a := cone a) (b := cone a) (fe_refl (cone a))

theorem fe_omP_omP {p q : Tm} (hp : primeAtom p = true) (hq : primeAtom q = true)
    (h : fe p q = true) : fe (omP p) (omP q) = true := by
  rw [fe_omP hp]
  exact fo_of_fe_of_fo h (fo_self_omP hq)

theorem Eqv.omP {p q : Tm} (hp : primeAtom p = true) (hq : primeAtom q = true) (h : Eqv p q) :
    Eqv (omP p) (omP q) :=
  ⟨fe_omP_omP hp hq h.1, fe_omP_omP hq hp h.2⟩


/-- Primes whose sum is equivalent to the term. -/
def pr : Tm → List Tm
  | zero => []
  | pt => [pt]
  | cone a => [cone a]
  | om a => (pr a).map omP
  | sum a b => pr a ++ pr b

theorem primeAtom_of_mem_pr : ∀ (t : Tm), ∀ p ∈ pr t, primeAtom p = true
  | zero, p, h => by simp [pr] at h
  | pt, p, h => by
    obtain rfl := List.mem_singleton.mp h
    rfl
  | cone a, p, h => by
    obtain rfl := List.mem_singleton.mp h
    rfl
  | om a, p, h => by
    obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
    exact primeAtom_omP (primeAtom_of_mem_pr a q hq)
  | sum a b, p, h => by
    rcases List.mem_append.mp h with h | h
    · exact primeAtom_of_mem_pr a p h
    · exact primeAtom_of_mem_pr b p h

theorem eqv_sumL_pr : ∀ t : Tm, Eqv t (sumL (pr t))
  | zero => ⟨rfl, rfl⟩
  | pt => ⟨fe_sum_left pt zero, by change fe (sum pt zero) pt = true; rfl⟩
  | cone a => ⟨fe_sum_left (cone a) zero, by
      change fe (sum (cone a) zero) (cone a) = true
      rw [fe_sum, fe_refl, fe_zero]
      rfl⟩
  | om a => by
    obtain ⟨h1, h2⟩ := eqv_sumL_pr a
    constructor
    · rw [fe_om]
      refine fo_of_fe_of_fo h1 (fo_sumL fun q hq ↦ ?_)
      rw [← fe_omP (primeAtom_of_mem_pr a q hq)]
      exact fe_mem_sumL (List.mem_map_of_mem hq)
    · refine fe_sumL fun t ht ↦ ?_
      obtain ⟨q, hq, rfl⟩ := List.mem_map.mp ht
      rw [fe_omP (primeAtom_of_mem_pr a q hq)]
      exact fo_om_of_fe (fe_trans (fe_mem_sumL hq) h2)
  | sum a b => by
    obtain ⟨h1, h2⟩ := eqv_sumL_pr a
    obtain ⟨h3, h4⟩ := eqv_sumL_pr b
    constructor
    · rw [fe_sum, Bool.and_eq_true]
      exact ⟨fe_trans h1 (fe_sumL fun t ht ↦ fe_mem_sumL (List.mem_append_left _ ht)),
        fe_trans h3 (fe_sumL fun t ht ↦ fe_mem_sumL (List.mem_append_right _ ht))⟩
    · refine fe_sumL fun t ht ↦ ?_
      rcases List.mem_append.mp ht with ht | ht
      · exact fe_trans (fe_mem_sumL ht) (fe_trans h2 (fe_sum_left a b))
      · exact fe_trans (fe_mem_sumL ht) (fe_trans h4 (fe_sum_right a b))

/-- A member of `pr t` embeds in finitely many copies of `t`. -/
theorem fe_of_mem_pr {t p : Tm} (h : p ∈ pr t) : fe p t = true :=
  fe_trans (fe_mem_sumL h) (eqv_sumL_pr t).2


/-- An antichain of maximal members of a list. -/
def prune : List Tm → List Tm
  | [] => []
  | x :: l => if (prune l).any (fun g ↦ fe x g) then prune l
      else x :: (prune l).filter (fun g ↦ !fe g x)

theorem mem_of_mem_prune : ∀ (l : List Tm), ∀ g ∈ prune l, g ∈ l
  | [], g, h => by simp [prune] at h
  | x :: l, g, h => by
    rw [prune] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_prune l g h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_prune l g (List.mem_filter.mp h).1)

theorem pairwise_prune : ∀ l : List Tm, (prune l).Pairwise Inc
  | [] => List.Pairwise.nil
  | x :: l => by
    rw [prune]
    split
    · exact pairwise_prune l
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun g hg ↦ ?_, (pairwise_prune l).filter _⟩
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      refine ⟨?_, by simpa using hg2⟩
      by_contra hc
      exact h (List.any_eq_true.mpr ⟨g, hg1, by simpa using hc⟩)

/-- Every member of the list lies under a member of the pruned list. -/
theorem exists_prune_of_mem : ∀ (l : List Tm), ∀ g ∈ l, ∃ g' ∈ prune l, fe g g' = true
  | [], g, h => by simp at h
  | x :: l, g, h => by
    rw [prune]
    split
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨g', hg', h'⟩ := List.any_eq_true.mp hx
        exact ⟨g', hg', h'⟩
      · exact exists_prune_of_mem l g h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨g, List.mem_cons_self, fe_refl g⟩
      · obtain ⟨g', hg', h'⟩ := exists_prune_of_mem l g h
        by_cases hx : fe g' x = true
        · exact ⟨x, List.mem_cons_self, fe_trans h' hx⟩
        · exact ⟨g', List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hg', by simpa using hx⟩), h'⟩

theorem eqv_sumL_prune (l : List Tm) : Eqv (sumL (prune l)) (sumL l) := by
  constructor
  · exact fe_sumL fun t ht ↦ fe_mem_sumL (mem_of_mem_prune l t ht)
  · refine fe_sumL fun t ht ↦ ?_
    obtain ⟨g', hg', h'⟩ := exists_prune_of_mem l t ht
    exact fe_trans h' (fe_mem_sumL hg')


/-- The cone over the sum of a list (a point for the empty list). -/
def coneL : List Tm → Tm
  | [] => pt
  | x :: r => cone (sumN x r)

theorem primeAtom_coneL (l : List Tm) : primeAtom (coneL l) = true := by
  cases l <;> rfl

theorem normal_coneL {l : List Tm} (h : ∀ p ∈ l, normal p = true ∧ primeAtom p = true)
    (hp : l.Pairwise Inc) : normal (coneL l) = true := by
  cases l with
  | nil => rfl
  | cons x r => exact normal_sumN x r h hp

theorem eqv_coneL (l : List Tm) : Eqv (coneL l) (cone (sumL l)) := by
  cases l with
  | nil => exact ⟨rfl, rfl⟩
  | cons x r =>
    exact ⟨fe_cone_of_fe (fe_sumN x r fun g hg ↦ fe_mem_sumL hg),
      fe_cone_of_fe (fe_sumL fun t ht ↦ fe_mem_sumN x r ht)⟩

/-- A normal form of the cone over the sum of a list of normal primes. -/
def coneOf (l : List Tm) : Tm := coneL (prune l)

theorem primeAtom_coneOf (l : List Tm) : primeAtom (coneOf l) = true := primeAtom_coneL _

theorem normal_coneOf {l : List Tm} (h : ∀ p ∈ l, normal p = true ∧ primeAtom p = true) :
    normal (coneOf l) = true :=
  normal_coneL (fun p hp ↦ h p (mem_of_mem_prune l p hp)) (pairwise_prune l)

theorem eqv_coneOf (l : List Tm) : Eqv (coneOf l) (cone (sumL l)) :=
  (eqv_coneL _).trans (eqv_sumL_prune l).cone


/-- Normal primes such that every prime below the term is equivalent to one of them. -/
def primesBelow : Tm → List Tm
  | zero => []
  | pt => [pt]
  | cone a => pt :: om pt ::
      (primesBelow a ++ ((primesBelow a).map omP ++ (primesBelow a).sublists.map coneOf))
  | om a => primesBelow a ++ (primesBelow a).map omP
  | sum a b => primesBelow a ++ primesBelow b

theorem primesBelow_prime_normal : ∀ (t : Tm), ∀ g ∈ primesBelow t,
    primeAtom g = true ∧ normal g = true
  | zero, g, h => by simp [primesBelow] at h
  | pt, g, h => by
    obtain rfl := List.mem_singleton.mp h
    exact ⟨rfl, rfl⟩
  | cone a, g, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl⟩
    rcases List.mem_cons.mp h with rfl | h
    · exact ⟨rfl, rfl⟩
    rcases List.mem_append.mp h with h | h
    · exact primesBelow_prime_normal a g h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := primesBelow_prime_normal a q hq
      exact ⟨primeAtom_omP h1, normal_omP h1 h2⟩
    · obtain ⟨l, hl, rfl⟩ := List.mem_map.mp h
      refine ⟨primeAtom_coneOf l, normal_coneOf fun p hp ↦ ?_⟩
      obtain ⟨h1, h2⟩ := primesBelow_prime_normal a p ((List.mem_sublists.mp hl).subset hp)
      exact ⟨h2, h1⟩
  | om a, g, h => by
    rcases List.mem_append.mp h with h | h
    · exact primesBelow_prime_normal a g h
    · obtain ⟨q, hq, rfl⟩ := List.mem_map.mp h
      obtain ⟨h1, h2⟩ := primesBelow_prime_normal a q hq
      exact ⟨primeAtom_omP h1, normal_omP h1 h2⟩
  | sum a b, g, h => by
    rcases List.mem_append.mp h with h | h
    · exact primesBelow_prime_normal a g h
    · exact primesBelow_prime_normal b g h

theorem mem_primesBelow_cone_of_mem {a g : Tm} (h : g ∈ primesBelow a) : g ∈ primesBelow (cone a) :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_left _ h))

theorem omP_mem_primesBelow_cone {a g : Tm} (h : g ∈ primesBelow a) :
    omP g ∈ primesBelow (cone a) :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_left _ (List.mem_map_of_mem h))))

theorem coneOf_mem_primesBelow_cone {a : Tm} {l : List Tm} (h : l.Sublist (primesBelow a)) :
    coneOf l ∈ primesBelow (cone a) :=
  List.mem_cons_of_mem _ (List.mem_cons_of_mem _ (List.mem_append_right _
    (List.mem_append_right _ (List.mem_map_of_mem (List.mem_sublists.mpr h)))))

/-- **Completeness of `primesBelow`.** Every prime which embeds in finitely many copies of the
space of `t` is equivalent to a member of `primesBelow t`. -/
theorem primesBelow_complete : ∀ (t g : Tm), primeAtom g = true → fe g t = true →
    ∃ g' ∈ primesBelow t, Eqv g g'
  | zero, g, hg, h => by
    rw [fe_prime_zero hg] at h
    exact absurd h (by simp)
  | pt, g, hg, h => by
    rcases primeAtom_cases hg with rfl | rfl | ⟨a, rfl⟩ | ⟨a, rfl⟩
    · exact ⟨pt, List.mem_singleton.mpr rfl, Eqv.refl pt⟩
    · exact absurd h (by decide)
    · exact ⟨pt, List.mem_singleton.mpr rfl, h, rfl⟩
    · rw [fe_om, fo_cone_pt] at h
      exact absurd h (by simp)
  | sum a b, g, hg, h => by
    rw [fe_prime_sum hg, Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨g', hg', he⟩ := primesBelow_complete a g hg h
      exact ⟨g', List.mem_append_left _ hg', he⟩
    · obtain ⟨g', hg', he⟩ := primesBelow_complete b g hg h
      exact ⟨g', List.mem_append_right _ hg', he⟩
  | om a, g, hg, h => by
    rcases primeAtom_cases hg with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · obtain ⟨g', hg', he⟩ := primesBelow_complete a pt rfl h
      exact ⟨g', List.mem_append_left _ hg', he⟩
    · obtain ⟨g', hg', he⟩ := primesBelow_complete a pt rfl h
      exact ⟨omP g', List.mem_append_right _ (List.mem_map_of_mem hg'),
        Eqv.omP (p := pt) rfl (primesBelow_prime_normal a g' hg').1 he⟩
    · rw [fe_cone_om] at h
      obtain ⟨g', hg', he⟩ := primesBelow_complete a (cone x) rfl h
      exact ⟨g', List.mem_append_left _ hg', he⟩
    · rw [fe_om, fo_cone_om] at h
      obtain ⟨g', hg', he⟩ := primesBelow_complete a (cone x) rfl h
      exact ⟨omP g', List.mem_append_right _ (List.mem_map_of_mem hg'),
        Eqv.omP (p := cone x) rfl (primesBelow_prime_normal a g' hg').1 he⟩
  | cone a, g, hg, h => by
    rcases primeAtom_cases hg with rfl | rfl | ⟨x, rfl⟩ | ⟨x, rfl⟩
    · exact ⟨pt, List.mem_cons_self, Eqv.refl pt⟩
    · exact ⟨om pt, List.mem_cons_of_mem _ List.mem_cons_self, Eqv.refl _⟩
    · rw [fe_cone_cone, Bool.or_eq_true] at h
      rcases h with h | h
      · obtain ⟨g', hg', he⟩ := primesBelow_complete a (cone x) rfl h
        exact ⟨g', mem_primesBelow_cone_of_mem hg', he⟩
      · refine ⟨coneOf ((primesBelow a).filter fun g' ↦ fe g' x),
          coneOf_mem_primesBelow_cone List.filter_sublist,
          Eqv.symm ((eqv_coneOf _).trans (Eqv.cone ?_))⟩
        constructor
        · exact fe_sumL fun t ht ↦ (List.mem_filter.mp ht).2
        · refine fe_trans (eqv_sumL_pr x).1 (fe_sumL fun p hp ↦ ?_)
          obtain ⟨g', hg', he⟩ := primesBelow_complete a p (primeAtom_of_mem_pr x p hp)
            (fe_trans (fe_of_mem_pr hp) h)
          exact fe_trans he.1 (fe_mem_sumL
            (List.mem_filter.mpr ⟨hg', fe_trans he.2 (fe_of_mem_pr hp)⟩))
    · rw [fe_om, fo_cone_cone] at h
      obtain ⟨g', hg', he⟩ := primesBelow_complete a (cone x) rfl h
      exact ⟨omP g', omP_mem_primesBelow_cone hg',
        Eqv.omP (p := cone x) rfl (primesBelow_prime_normal a g' hg').1 he⟩

end Tm

end Funktor.Open.P58
