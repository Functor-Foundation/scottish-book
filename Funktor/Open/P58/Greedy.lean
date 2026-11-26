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
import Funktor.Open.P58.Below

/-!
# Chains of ideals exist: the greedy construction

Let `Tm.Base z₂ W` hold and `P = C(z₂)`. Below `P` there are finitely many primes up to
equivalence (`Tm.primesBelow_complete`), so blocks can be added to `W` one at a time, each time a
minimal prime under `P` not yet under the collected blocks (`Tm.greedy`): first the primes not
above `z₂`, then the rest (`Tm.exists_chain`). The first part consists of movable blocks, the
second part of representatives of all primes between `z₂` and `P`.

Consequently (`Tm.hasChain_of_base`): if `l₁` is a list containing a representative of every prime
between `z₂` and `P`, and `l₂` is a list of pairwise inequivalent primes under `P` and not under
`W`, then part (a) of the problem holds for every `N` with `l₁.length ≤ N ≤ l₂.length`.
-/

namespace Funktor.Open.P58

namespace Tm

theorem fe_dT_le (Y : Tm) : fe (dT Y) Y = true :=
  fe_sumL fun _ ht ↦ fe_of_mem_D Y ht

/-- The blocks `Wc` together with the blocks of a list. -/
def acc : Tm → List Tm → Tm
  | Wc, [] => Wc
  | Wc, Y :: l => acc (sum Wc Y) l

theorem acc_append : ∀ (l l' : List Tm) (Wc : Tm), acc Wc (l ++ l') = acc (acc Wc l) l'
  | [], _, _ => rfl
  | Y :: l, l', Wc => acc_append l l' (sum Wc Y)

theorem fe_acc_left : ∀ (l : List Tm) (Wc : Tm), fe Wc (acc Wc l) = true
  | [], Wc => fe_refl Wc
  | Y :: l, Wc => fe_trans (fe_sum_left Wc Y) (fe_acc_left l (sum Wc Y))

theorem fe_mem_acc : ∀ (l : List Tm) (Wc : Tm), ∀ Y ∈ l, fe Y (acc Wc l) = true
  | Y' :: l, Wc, Y, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact fe_trans (fe_sum_right Wc Y) (fe_acc_left l (sum Wc Y))
    · exact fe_mem_acc l (sum Wc Y') Y h

theorem fe_prime_acc {p : Tm} (hp : primeAtom p = true) : ∀ (l : List Tm) (Wc : Tm),
    fe p (acc Wc l) = true → fe p Wc = true ∨ ∃ Y ∈ l, fe p Y = true
  | [], _, h => Or.inl h
  | Y :: l, Wc, h => by
    rcases fe_prime_acc hp l (sum Wc Y) h with h | ⟨Y', hY', h⟩
    · rw [fe_prime_sum hp, Bool.or_eq_true] at h
      rcases h with h | h
      · exact Or.inl h
      · exact Or.inr ⟨Y, List.mem_cons_self, h⟩
    · exact Or.inr ⟨Y', List.mem_cons_of_mem _ hY', h⟩

/-- The hypotheses on the blocks added to the point, without the condition that the blocks reach
`P`. -/
def Steps (z₂ : Tm) : Tm → List Tm → Prop
  | _, [] => True
  | Wc, Y :: Ys => primeAtom Y = true ∧ fe Y (cone z₂) = true ∧ fe (dT Y) Wc = true ∧
      fe Y Wc = false ∧ Steps z₂ (sum Wc Y) Ys

section steps

variable {z₂ : Tm}

theorem steps_append : ∀ {l l' : List Tm} {Wc : Tm}, Steps z₂ Wc l → Steps z₂ (acc Wc l) l' →
    Steps z₂ Wc (l ++ l')
  | [], _, _, _, h => h
  | _ :: _, _, _, ⟨h1, h2, h3, h4, h5⟩, h => ⟨h1, h2, h3, h4, steps_append h5 h⟩

theorem chainHyp_of_steps : ∀ {l : List Tm} {Wc : Tm}, Steps z₂ Wc l →
    fe (cone z₂) (acc Wc l) = true → ChainHyp z₂ Wc l
  | [], _, _, h => h
  | _ :: _, _, ⟨h1, h2, h3, h4, h5⟩, h => ⟨h1, h2, h3, h4, chainHyp_of_steps h5 h⟩

theorem Steps.prime_of_mem : ∀ {l : List Tm} {Wc : Tm}, Steps z₂ Wc l →
    ∀ Y ∈ l, primeAtom Y = true ∧ fe Y (cone z₂) = true
  | Y' :: l, Wc, ⟨h1, h2, _, _, h5⟩, Y, hY => by
    rcases List.mem_cons.mp hY with rfl | hY
    · exact ⟨h1, h2⟩
    · exact Steps.prime_of_mem h5 Y hY

/-- A block does not lie under the blocks from which the chain starts. -/
theorem Steps.not_le_of_mem : ∀ {l : List Tm} {Wc : Tm}, Steps z₂ Wc l →
    ∀ Y ∈ l, fe Y Wc = false
  | Y' :: l, Wc, ⟨_, _, _, h4, h5⟩, Y, hY => by
    rcases List.mem_cons.mp hY with rfl | hY
    · exact h4
    · by_contra hc
      have := Steps.not_le_of_mem h5 Y hY
      rw [fe_mono_left Y' (by simpa using hc)] at this
      exact absurd this (by simp)

/-- The blocks are pairwise inequivalent. -/
theorem Steps.pairwise : ∀ {l : List Tm} {Wc : Tm}, Steps z₂ Wc l →
    l.Pairwise fun a b ↦ ¬Eqv a b
  | [], _, _ => List.Pairwise.nil
  | Y :: l, Wc, ⟨_, _, _, _, h5⟩ => by
    refine List.pairwise_cons.mpr ⟨fun Y' hY' he ↦ ?_, Steps.pairwise h5⟩
    have := Steps.not_le_of_mem h5 Y' hY'
    rw [fe_trans he.2 (fe_sum_right Wc Y)] at this
    exact absurd this (by simp)

/-- A prime under the collected blocks and not under the starting blocks is equivalent to one of
the blocks. -/
theorem Steps.eqv_of_le {g : Tm} (hg : primeAtom g = true) : ∀ {l : List Tm} {Wc : Tm},
    Steps z₂ Wc l → fe g (acc Wc l) = true → fe g Wc = false → ∃ Y ∈ l, Eqv g Y
  | [], Wc, _, h, h' => by
    rw [show acc Wc [] = Wc from rfl, h'] at h
    exact absurd h (by simp)
  | Y :: l, Wc, ⟨h1, _, h3, _, h5⟩, h, h' => by
    by_cases hs : fe g (sum Wc Y) = true
    · rw [fe_prime_sum hg, h', Bool.false_or] at hs
      refine ⟨Y, List.mem_cons_self, hs, ?_⟩
      by_contra hc
      have := fe_trans (fe_dT_of_lt hg h1 hs (by simpa using hc)) h3
      rw [h'] at this
      exact absurd this (by simp)
    · obtain ⟨Y', hY', he⟩ := Steps.eqv_of_le hg h5 h (by simpa using hs)
      exact ⟨Y', List.mem_cons_of_mem _ hY', he⟩

end steps

/-- A nonempty list of terms has a minimal member. -/
theorem exists_minimal : ∀ l : List Tm, l ≠ [] →
    ∃ Y ∈ l, ∀ g ∈ l, fe g Y = true → fe Y g = true
  | [], h => absurd rfl h
  | [x], _ => ⟨x, List.mem_singleton.mpr rfl, fun g hg _ ↦ by
      obtain rfl := List.mem_singleton.mp hg
      exact fe_refl g⟩
  | x :: y :: l, _ => by
    obtain ⟨Y, hY, hmin⟩ := exists_minimal (y :: l) (List.cons_ne_nil _ _)
    by_cases hx : fe x Y = true ∧ fe Y x = false
    · refine ⟨x, List.mem_cons_self, fun g hg hgx ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact fe_refl g
      · exact fe_trans hx.1 (hmin g hg (fe_trans hgx hx.1))
    · refine ⟨Y, List.mem_cons_of_mem _ hY, fun g hg hgY ↦ ?_⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · by_contra hc
        exact hx ⟨hgY, by simpa using hc⟩
      · exact hmin g hg hgY

theorem length_filter_le_of_imp {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = true → q x = true) → (l.filter p).length ≤ (l.filter q).length
  | [], _ => le_rfl
  | x :: l, h => by
    have ih := length_filter_le_of_imp fun y hy ↦ h y (List.mem_cons_of_mem _ hy)
    have hx := h x List.mem_cons_self
    rw [List.filter_cons, List.filter_cons]
    cases hpx : p x
    · cases hqx : q x
      · simpa using ih
      · simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
        omega
    · rw [hx hpx]
      simp only [if_true, List.length_cons]
      omega

theorem length_filter_lt {α : Type} {p q : α → Bool} : ∀ {l : List α},
    (∀ x ∈ l, p x = true → q x = true) → ∀ y ∈ l, q y = true → p y = false →
    (l.filter p).length < (l.filter q).length
  | x :: l, h, y, hy, hqy, hpy => by
    have hl := fun z hz ↦ h z (List.mem_cons_of_mem _ hz)
    have hx := h x List.mem_cons_self
    rw [List.filter_cons, List.filter_cons]
    rcases List.mem_cons.mp hy with rfl | hy
    · have ih := length_filter_le_of_imp hl
      rw [hpy, hqy]
      simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
      omega
    · have ih := length_filter_lt hl y hy hqy hpy
      cases hpx : p x
      · cases hqx : q x
        · simpa using ih
        · simp only [Bool.false_eq_true, if_false, if_true, List.length_cons]
          omega
      · rw [hx hpx]
        simp only [if_true, List.length_cons]
        omega

/-- The candidates for the next block: primes under `P` satisfying `q` and not under `Wc`. -/
def cand (P : Tm) (q : Tm → Bool) (Wc : Tm) : List Tm :=
  (primesBelow P).filter fun g ↦ fe g P && (q g && !fe g Wc)

theorem mem_cand {P : Tm} {q : Tm → Bool} {Wc g : Tm} : g ∈ cand P q Wc ↔
    g ∈ primesBelow P ∧ fe g P = true ∧ q g = true ∧ fe g Wc = false := by
  simp [cand, List.mem_filter]

/-- **The greedy construction.** For a property `q` of primes which is inherited by smaller
primes, blocks with the property `q` can be added to `Wc` until every prime under `P` with the
property `q` lies under the collected blocks. -/
theorem greedy (z₂ : Tm) (q : Tm → Bool)
    (hq : ∀ g Y : Tm, q Y = true → fe g Y = true → q g = true) :
    ∀ (n : ℕ) (Wc : Tm), (cand (cone z₂) q Wc).length ≤ n →
      ∃ l, Steps z₂ Wc l ∧ (∀ Y ∈ l, Y ∈ primesBelow (cone z₂) ∧ q Y = true) ∧
        cand (cone z₂) q (acc Wc l) = []
  | 0, _, h => ⟨[], trivial, by simp, List.length_eq_zero_iff.mp (Nat.le_zero.mp h)⟩
  | n + 1, Wc, h => by
    by_cases hc : cand (cone z₂) q Wc = []
    · exact ⟨[], trivial, by simp, hc⟩
    obtain ⟨Y, hY, hmin⟩ := exists_minimal _ hc
    obtain ⟨hYb, hYP, hYq, hYW⟩ := mem_cand.mp hY
    obtain ⟨hYp, hYn⟩ := primesBelow_prime_normal _ Y hYb
    have hd : fe (dT Y) Wc = true := by
      refine fe_trans (eqv_sumL_pr (dT Y)).1 (fe_sumL fun p hp ↦ ?_)
      have hpp := primeAtom_of_mem_pr _ p hp
      have hpY : fe p Y = true := fe_trans (fe_of_mem_pr hp) (fe_dT_le Y)
      obtain ⟨g', hg', he⟩ := primesBelow_complete (cone z₂) p hpp (fe_trans hpY hYP)
      by_contra hcon
      have hg'W : fe g' Wc = false := by
        by_contra h'
        exact hcon (fe_trans he.1 (by simpa using h'))
      have hg'c : g' ∈ cand (cone z₂) q Wc :=
        mem_cand.mpr ⟨hg', fe_trans he.2 (fe_trans hpY hYP), hq g' Y hYq (fe_trans he.2 hpY), hg'W⟩
      have hYd : fe Y (dT Y) = true :=
        fe_trans (fe_trans (hmin g' hg'c (fe_trans he.2 hpY)) he.2) (fe_of_mem_pr hp)
      rw [fe_dT_self hYn hYp] at hYd
      exact absurd hYd (by simp)
    have hlt : (cand (cone z₂) q (sum Wc Y)).length < (cand (cone z₂) q Wc).length := by
      refine length_filter_lt (fun x _ hx ↦ ?_) Y hYb ?_ ?_
      · simp only [Bool.and_eq_true, Bool.not_eq_true'] at hx ⊢
        refine ⟨hx.1, hx.2.1, ?_⟩
        by_contra hc'
        rw [fe_mono_left Y (by simpa using hc')] at hx
        exact absurd hx.2.2 (by simp)
      · simp [hYP, hYq, hYW]
      · simp [fe_sum_right Wc Y]
    obtain ⟨l, hl, hmem, hfin⟩ := greedy z₂ q hq n (sum Wc Y) (by omega)
    refine ⟨Y :: l, ⟨hYp, hYP, hd, hYW, hl⟩, fun Y' hY' ↦ ?_, hfin⟩
    rcases List.mem_cons.mp hY' with rfl | hY'
    · exact ⟨hYb, hYq⟩
    · exact hmem Y' hY'

/-- **A chain of ideals exists.** From `Base z₂ W`: movable blocks `Us`, followed by blocks `Ys`
which lie above `z₂`, such that the hypotheses on the chain hold. -/
theorem exists_chain {z₂ W : Tm} (hb : Base z₂ W) :
    ∃ Us Ys : List Tm, ChainHyp z₂ W (Us ++ Ys) ∧ (∀ Y ∈ Us, Movable z₂ Y) ∧ Ys ≠ [] ∧
      Steps z₂ W (Us ++ Ys) ∧ (∀ Y ∈ Ys, fe z₂ Y = true) ∧
      fe (cone z₂) (acc W (Us ++ Ys)) = true := by
  obtain ⟨Us, hU, hUm, hUf⟩ := greedy z₂ (fun g ↦ !fe z₂ g) (fun g Y hY hgY ↦ by
    by_contra hc
    rw [fe_trans (by simpa using hc : fe z₂ g = true) hgY] at hY
    exact absurd hY (by simp)) _ W le_rfl
  obtain ⟨Ys, hY, hYm, hYf⟩ := greedy z₂ (fun _ ↦ true) (fun _ _ _ _ ↦ rfl) _ (acc W Us) le_rfl
  have hP : fe (cone z₂) (acc (acc W Us) Ys) = true := by
    obtain ⟨g', hg', he⟩ := primesBelow_complete (cone z₂) (cone z₂) rfl (fe_refl _)
    by_contra hc
    have : g' ∈ cand (cone z₂) (fun _ ↦ true) (acc (acc W Us) Ys) :=
      mem_cand.mpr ⟨hg', he.2, rfl, by
        by_contra h'
        exact hc (fe_trans he.1 (by simpa using h'))⟩
    rw [hYf] at this
    exact absurd this List.not_mem_nil
  have hsteps : Steps z₂ W (Us ++ Ys) := steps_append hU hY
  have hP' : fe (cone z₂) (acc W (Us ++ Ys)) = true := by rw [acc_append]; exact hP
  have hUz : ∀ Y ∈ Us, fe z₂ Y = false := fun Y hYU ↦ by simpa using (hUm Y hYU).2
  refine ⟨Us, Ys, chainHyp_of_steps hsteps hP', fun Y hYU ↦ ?_, ?_, hsteps, fun Y hYY ↦ ?_, hP'⟩
  · obtain ⟨hYp, hYn⟩ := primesBelow_prime_normal _ Y (hUm Y hYU).1
    refine ⟨hYn, ?_, hUz Y hYU⟩
    by_contra hc
    obtain ⟨W', hW', hK1, -⟩ := hb.hK
    have := fe_trans (fe_trans (fe_dT_of_lt hYp hb.pz (by simpa using hc) (hUz Y hYU)) hK1)
      (fe_of_mem_D W hW')
    rw [hU.not_le_of_mem Y hYU] at this
    exact absurd this (by simp)
  · rintro rfl
    rcases fe_prime_acc (p := cone z₂) rfl Us W hP with h | ⟨Y, hYU, h⟩
    · have := fe_trans (fe_self_cone z₂) h
      rw [hb.hzW] at this
      exact absurd this (by simp)
    · have := fe_trans (fe_self_cone z₂) h
      rw [hUz Y hYU] at this
      exact absurd this (by simp)
  · by_contra hc
    have : Y ∈ cand (cone z₂) (fun g ↦ !fe z₂ g) (acc W Us) :=
      mem_cand.mpr ⟨(hYm Y hYY).1, (hY.prime_of_mem Y hYY).2, by simpa using hc,
        hY.not_le_of_mem Y hYY⟩
    rw [hUf] at this
    exact absurd this List.not_mem_nil

/-- A list of pairwise inequivalent terms, each equivalent to a member of a second list, is not
longer than the second list. -/
theorem length_le_of_eqv : ∀ {l l' : List Tm}, l.Pairwise (fun a b ↦ ¬Eqv a b) →
    (∀ a ∈ l, ∃ b ∈ l', Eqv a b) → l.length ≤ l'.length
  | [], _, _, _ => Nat.zero_le _
  | a :: l, l', hp, h => by
    obtain ⟨hal, hl⟩ := List.pairwise_cons.mp hp
    obtain ⟨b, hb, hab⟩ := h a List.mem_cons_self
    have ih := length_le_of_eqv (l' := l'.erase b) hl fun a' ha' ↦ by
      obtain ⟨b', hb', hab'⟩ := h a' (List.mem_cons_of_mem _ ha')
      refine ⟨b', (List.mem_erase_of_ne ?_).mpr hb', hab'⟩
      rintro rfl
      exact hal a' ha' (hab.trans hab'.symm)
    rw [List.length_erase_of_mem hb] at ih
    have := List.length_pos_of_mem hb
    change l.length + 1 ≤ l'.length
    omega

/-- **Part (a) from the numbers of primes.** Let `Base z₂ W` hold, let `l₁` contain a
representative of every prime between `z₂` and `P = C(z₂)`, and let `l₂` be a list of pairwise
inequivalent primes under `P` and not under `W`. Then part (a) holds for every `N` between the
lengths of `l₁` and `l₂`. -/
theorem hasChain_of_base {z₂ W : Tm} (hb : Base z₂ W) (l₁ l₂ : List Tm)
    (h₁ : ∀ g : Tm, primeAtom g = true → fe z₂ g = true → fe g (cone z₂) = true →
      ∃ g' ∈ l₁, Eqv g g')
    (h₂ : l₂.Pairwise fun a b ↦ ¬Eqv a b)
    (h₂' : ∀ g ∈ l₂, primeAtom g = true ∧ fe g (cone z₂) = true ∧ fe g W = false) {N : ℕ}
    (hN₁ : l₁.length ≤ N) (hN₂ : N ≤ l₂.length) : HasChain N := by
  obtain ⟨Us, Ys, hc, hmov, hne, hsteps, hYz, hP⟩ := exists_chain hb
  have hYs : Ys.length ≤ l₁.length :=
    length_le_of_eqv (List.pairwise_append.mp hsteps.pairwise).2.1 fun Y hY ↦
      h₁ Y (hsteps.prime_of_mem Y (List.mem_append_right _ hY)).1 (hYz Y hY)
        (hsteps.prime_of_mem Y (List.mem_append_right _ hY)).2
  have hall : l₂.length ≤ (Us ++ Ys).length :=
    length_le_of_eqv h₂ fun g hg ↦
      hsteps.eqv_of_le (h₂' g hg).1 (fe_trans (h₂' g hg).2.1 hP) (h₂' g hg).2.2
  rw [List.length_append] at hall
  exact hasChain_interval hb Us Ys hne hc hmov (by omega) (by omega)

end Tm

end Funktor.Open.P58
