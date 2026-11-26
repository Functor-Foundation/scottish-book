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
import Funktor.Open.P58.Greedy

/-!
# The first point of the long chain exists

Let `z` be a normal prime of the form `ω·C(a)` and `P = C(z)`. If there are two inequivalent
primes under `P` which lie neither under nor above `z`, then there is a term `W` with
`Tm.Base z W` (`Tm.exists_base`): `W` is a normal form of the proper part of `z` together with the
first two blocks `u₁`, `u₂` of a greedy chain. Every prime under `W` lies under `z` or is
equivalent to `u₁` or `u₂`.

Consequently (`Tm.hasChain_of_two`): if `l₁` contains a representative of every prime between `z`
and `P`, and `l₂` is a list of pairwise inequivalent primes under `P` and not under `z`, then
part (a) of the problem holds for every `N` with `l₁.length ≤ N` and `N + 1 ≤ l₂.length`.
-/

namespace Funktor.Open.P58

namespace Tm

theorem length_filter_add {α : Type} (p : α → Bool) : ∀ l : List α,
    (l.filter p).length + (l.filter fun x ↦ !p x).length = l.length
  | [] => rfl
  | x :: l => by
    have ih := length_filter_add p l
    rw [List.filter_cons, List.filter_cons]
    cases hpx : p x <;>
      simp only [Bool.not_false, Bool.not_true, Bool.false_eq_true, if_true, if_false,
        List.length_cons] <;> omega

/-- For every prime of a sum of primes there is a proper part of the sum which contains the
proper part of this prime and all the other primes. -/
theorem exists_D_sumN : ∀ (x : Tm) (l : List Tm), (∀ p ∈ x :: l, primeAtom p = true) →
    ∀ g ∈ x :: l, ∃ W' ∈ D (sumN x l), fe (dT g) W' = true ∧
      ∀ g' ∈ x :: l, g' ≠ g → fe g' W' = true
  | x, [], h, g, hg => by
    obtain rfl := List.mem_singleton.mp hg
    obtain ⟨W', hW', h1, -⟩ := head_D_sumN g [] (h g List.mem_cons_self)
    exact ⟨W', hW', h1, fun g' hg' hne ↦ absurd (List.mem_singleton.mp hg') hne⟩
  | x, y :: l, h, g, hg => by
    by_cases hgx : g = x
    · obtain ⟨W', hW', h1, h2⟩ := head_D_sumN x (y :: l) (h x List.mem_cons_self)
      refine ⟨W', hW', hgx ▸ h1, fun g' hg' hne ↦ ?_⟩
      rcases List.mem_cons.mp hg' with rfl | hg'
      · exact absurd hgx.symm hne
      · exact h2 g' hg'
    · have hg' : g ∈ y :: l := (List.mem_cons.mp hg).resolve_left hgx
      obtain ⟨W'', hW'', h1, h2⟩ :=
        exists_D_sumN y l (fun p hp ↦ h p (List.mem_cons_of_mem _ hp)) g hg'
      refine ⟨sum x W'', ?_, fe_trans h1 (fe_sum_right _ _), fun g' hg'' hne ↦ ?_⟩
      · change sum x W'' ∈ (D x).map (fun a' ↦ sum a' (sumN y l)) ++
          (D (sumN y l)).map (fun b' ↦ sum x b')
        exact List.mem_append_right _ (List.mem_map_of_mem hW'')
      · rcases List.mem_cons.mp hg'' with rfl | hg''
        · exact fe_sum_left _ _
        · exact fe_trans (h2 g' hg'' hne) (fe_sum_right _ _)

/-- An antichain of normal primes whose sum is equivalent to the term. -/
def nrm (t : Tm) : List Tm := prune ((primesBelow t).filter fun g ↦ fe g t)

theorem nrm_mem {t g : Tm} (h : g ∈ nrm t) :
    primeAtom g = true ∧ normal g = true ∧ fe g t = true := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp (mem_of_mem_prune _ g h)
  exact ⟨(primesBelow_prime_normal t g h1).1, (primesBelow_prime_normal t g h1).2, h2⟩

theorem fe_sumL_nrm (t : Tm) : fe t (sumL (nrm t)) = true := by
  refine fe_trans (eqv_sumL_pr t).1 (fe_sumL fun p hp ↦ ?_)
  obtain ⟨g', hg', he⟩ := primesBelow_complete t p (primeAtom_of_mem_pr t p hp) (fe_of_mem_pr hp)
  obtain ⟨g'', hg'', h'⟩ := exists_prune_of_mem ((primesBelow t).filter fun g ↦ fe g t) g'
    (List.mem_filter.mpr ⟨hg', fe_trans he.2 (fe_of_mem_pr hp)⟩)
  exact fe_trans he.1 (fe_trans h' (fe_mem_sumL hg''))

/-- **The first point exists.** Version for a prime `z` such that `z` lies under the cone over
every term containing the proper part of `z`. -/
theorem exists_base_aux {z : Tm} (nz : normal z = true) (pz : primeAtom z = true)
    (hcz : ∀ s : Tm, fe (dT z) s = true → fe z (cone s) = true) {g₁ g₂ : Tm}
    (hg₁ : primeAtom g₁ = true) (hg₂ : primeAtom g₂ = true)
    (h₁P : fe g₁ (cone z) = true) (h₂P : fe g₂ (cone z) = true)
    (h₁z : fe g₁ z = false) (h₂z : fe g₂ z = false)
    (hz₁ : fe z g₁ = false) (hz₂ : fe z g₂ = false) (hne : ¬Eqv g₁ g₂) :
    ∃ W u₁ u₂ : Tm, Base z W ∧
      ∀ g : Tm, primeAtom g = true → fe g W = true → fe g z = true ∨ Eqv g u₁ ∨ Eqv g u₂ := by
  have hdz : fe (dT z) z = true := fe_dT_le z
  obtain ⟨l, hl, hm, hf⟩ := greedy z (fun g ↦ !fe z g) (fun g Y hY hgY ↦ by
    by_contra hc
    rw [fe_trans (by simpa using hc : fe z g = true) hgY] at hY
    exact absurd hY (by simp)) _ (dT z) le_rfl
  -- a prime under `P` which is incomparable with `z` is equivalent to a block
  have key : ∀ g : Tm, primeAtom g = true → fe g (cone z) = true → fe g z = false →
      fe z g = false → ∃ Y ∈ l, Eqv g Y := by
    intro g hg hgP hgz hzg
    obtain ⟨g', hg', he⟩ := primesBelow_complete (cone z) g hg hgP
    have hq' : (!fe z g') = true := by
      by_contra h'
      have := fe_trans (by simpa using h' : fe z g' = true) he.2
      rw [hzg] at this
      exact absurd this (by simp)
    have hacc : fe g' (acc (dT z) l) = true := by
      by_contra hc
      have : g' ∈ cand (cone z) (fun g ↦ !fe z g) (acc (dT z) l) :=
        mem_cand.mpr ⟨hg', fe_trans he.2 hgP, hq', by simpa using hc⟩
      rw [hf] at this
      exact absurd this List.not_mem_nil
    refine hl.eqv_of_le hg (fe_trans he.1 hacc) ?_
    by_contra hc
    have := fe_trans (by simpa using hc : fe g (dT z) = true) hdz
    rw [hgz] at this
    exact absurd this (by simp)
  have hlen : [g₁, g₂].length ≤ l.length :=
    length_le_of_eqv (List.pairwise_pair.mpr hne) fun g hg ↦ by
      rcases List.mem_pair.mp hg with rfl | rfl
      · exact key g hg₁ h₁P h₁z hz₁
      · exact key g hg₂ h₂P h₂z hz₂
  obtain ⟨u₁, u₂, rest, rfl⟩ : ∃ u₁ u₂ rest, l = u₁ :: u₂ :: rest := by
    match l, hlen with
    | _ :: _ :: _, _ => exact ⟨_, _, _, rfl⟩
    | [_], h => simp at h
    | [], h => simp at h
  obtain ⟨hu₁p, hu₁P, hu₁d, hu₁n, hu₂p, hu₂P, hu₂d, hu₂n, -⟩ := hl
  have hzu₁ : fe z u₁ = false := by simpa using (hm u₁ List.mem_cons_self).2
  have hzu₂ : fe z u₂ = false := by
    simpa using (hm u₂ (List.mem_cons_of_mem _ List.mem_cons_self)).2
  have hu₁z : fe u₁ z = false := by
    by_contra hc
    have := fe_dT_of_lt hu₁p pz (by simpa using hc) hzu₁
    rw [hu₁n] at this
    exact absurd this (by simp)
  have hu₂dz : fe u₂ (dT z) = false := by
    by_contra hc
    have := fe_mono_left u₁ (by simpa using hc : fe u₂ (dT z) = true)
    rw [hu₂n] at this
    exact absurd this (by simp)
  have hu₂z : fe u₂ z = false := by
    by_contra hc
    have := fe_dT_of_lt hu₂p pz (by simpa using hc) hzu₂
    rw [hu₂dz] at this
    exact absurd this (by simp)
  have hu₂u₁ : fe u₂ u₁ = false := by
    by_contra hc
    have := fe_trans (by simpa using hc : fe u₂ u₁ = true) (fe_sum_right (dT z) u₁)
    rw [hu₂n] at this
    exact absurd this (by simp)
  -- the term `T = dT z ⊔ u₁ ⊔ u₂`
  obtain ⟨T, hT1, hT2, hT3, hT4, hTP⟩ : ∃ T : Tm, fe (dT z) T = true ∧ fe u₁ T = true ∧
      fe u₂ T = true ∧ (∀ g : Tm, primeAtom g = true → fe g T = true →
        fe g (dT z) = true ∨ fe g u₁ = true ∨ fe g u₂ = true) ∧ fe T (cone z) = true := by
    refine ⟨sum (sum (dT z) u₁) u₂, fe_mono_left _ (fe_sum_left _ _),
      fe_mono_left _ (fe_sum_right _ _), fe_sum_right _ _, fun g hg h ↦ ?_, ?_⟩
    · rw [fe_prime_sum hg, fe_prime_sum hg, Bool.or_eq_true, Bool.or_eq_true] at h
      rcases h with (h | h) | h
      · exact Or.inl h
      · exact Or.inr (Or.inl h)
      · exact Or.inr (Or.inr h)
    · rw [fe_sum, fe_sum, fe_trans hdz (fe_self_cone z), hu₁P, hu₂P]
      rfl
  -- its normal form
  have hne' : nrm T ≠ [] := by
    intro h
    have := fe_trans hT2 (fe_sumL_nrm T)
    rw [h, show sumL [] = zero from rfl, fe_prime_zero hu₁p] at this
    exact absurd this (by simp)
  obtain ⟨x, r, hxr⟩ := List.exists_cons_of_ne_nil hne'
  have hA : ∀ p ∈ x :: r, primeAtom p = true ∧ normal p = true ∧ fe p T = true :=
    fun p hp ↦ nrm_mem (by rw [hxr]; exact hp)
  have hpw : (x :: r).Pairwise Inc := by
    rw [← hxr]
    exact pairwise_prune _
  have hprime : ∀ p ∈ x :: r, primeAtom p = true := fun p hp ↦ (hA p hp).1
  have hWT : fe (sumN x r) T = true := fe_sumN x r fun g hg ↦ (hA g hg).2.2
  have hTW : fe T (sumN x r) = true := by
    refine fe_trans (fe_sumL_nrm T) ?_
    rw [hxr]
    exact fe_sumL fun t ht ↦ fe_mem_sumN x r ht
  have hatom : ∀ g : Tm, primeAtom g = true → fe g T = true → ∃ α ∈ x :: r, fe g α = true :=
    fun g hg h ↦ by
      obtain ⟨α, hα, h'⟩ := exists_atom_of_fe hg _ (fe_trans h hTW)
      rw [atoms_sumN x r hprime] at hα
      exact ⟨α, hα, h'⟩
  -- every proper part of the normal form contains `u₁` or `u₂`
  have hpart : ∀ W' ∈ D (sumN x r), fe u₁ W' = true ∨ fe u₂ W' = true := by
    intro W' hW'
    obtain ⟨g, l₁, l₂, hl12, hg, hrest⟩ := mem_D_sumN x r hprime W' hW'
    have hgmem : g ∈ x :: r := by
      rw [hl12]
      exact List.mem_append_right _ List.mem_cons_self
    have hsplit : ∀ α ∈ x :: r, α = g ∨ fe α W' = true := fun α hα ↦ by
      rw [hl12] at hα
      rcases List.mem_append.mp hα with h | h
      · exact Or.inr (hrest α (List.mem_append_left _ h))
      · rcases List.mem_cons.mp h with h | h
        · exact Or.inl h
        · exact Or.inr (hrest α (List.mem_append_right _ h))
    obtain ⟨α₂, hα₂, h2⟩ := hatom u₂ hu₂p hT3
    rcases hsplit α₂ hα₂ with h | h
    · rw [h] at h2
      obtain ⟨α₁, hα₁, h1⟩ := hatom u₁ hu₁p hT2
      rcases hsplit α₁ hα₁ with h' | h'
      · rw [h'] at h1
        have hgu₁ : fe g u₁ = false := by
          by_contra hc
          have := fe_trans h2 (by simpa using hc : fe g u₁ = true)
          rw [hu₂u₁] at this
          exact absurd this (by simp)
        exact Or.inl (fe_trans (fe_dT_of_lt hu₁p (hprime g hgmem) h1 hgu₁) hg)
      · exact Or.inl (fe_trans h1 h')
    · exact Or.inr (fe_trans h2 h)
  refine ⟨sumN x r, u₁, u₂, ⟨nz, pz,
    normal_sumN x r (fun p hp ↦ ⟨(hA p hp).2.1, (hA p hp).1⟩) hpw, fe_trans hWT hTP,
    ?_, ?_, ?_, ?_⟩, ?_⟩
  · by_contra hc
    have := fe_trans (fe_trans hT2 hTW) (by simpa using hc : fe (sumN x r) z = true)
    rw [hu₁z] at this
    exact absurd this (by simp)
  · by_contra hc
    rcases hT4 z pz (fe_trans (by simpa using hc : fe z (sumN x r) = true) hWT) with h | h | h
    · rw [fe_dT_self nz pz] at h
      exact absurd h (by simp)
    · rw [hzu₁] at h
      exact absurd h (by simp)
    · rw [hzu₂] at h
      exact absurd h (by simp)
  · intro W' hW'
    by_contra hc
    have hc' : fe W' z = true := by simpa using hc
    rcases hpart W' hW' with h | h
    · have := fe_trans h hc'
      rw [hu₁z] at this
      exact absurd this (by simp)
    · have := fe_trans h hc'
      rw [hu₂z] at this
      exact absurd this (by simp)
  · obtain ⟨α₂, hα₂, h2⟩ := hatom u₂ hu₂p hT3
    obtain ⟨W', hW', hd, hothers⟩ := exists_D_sumN x r hprime α₂ hα₂
    have hdz' : fe (dT z) W' = true := by
      refine fe_trans (eqv_sumL_pr (dT z)).1 (fe_sumL fun p hp ↦ ?_)
      have hpp := primeAtom_of_mem_pr _ p hp
      have hpd : fe p (dT z) = true := fe_of_mem_pr hp
      obtain ⟨α, hα, h'⟩ := hatom p hpp (fe_trans hpd hT1)
      by_cases hαα : α = α₂
      · rw [hαα] at h'
        have hα₂p : fe α₂ p = false := by
          by_contra hc
          have := fe_trans (fe_trans h2 (by simpa using hc : fe α₂ p = true)) hpd
          rw [hu₂dz] at this
          exact absurd this (by simp)
        exact fe_trans (fe_dT_of_lt hpp (hprime α₂ hα₂) h' hα₂p) hd
      · exact fe_trans h' (hothers α hα hαα)
    exact ⟨W', hW', hdz', hcz W' hdz'⟩
  · intro g hg hgW
    have hlow : ∀ {u : Tm}, primeAtom u = true → fe (dT u) (dT z) = true → fe g u = true →
        fe g z = true ∨ Eqv g u := fun {u} hu hud h ↦ by
      by_cases hc : fe u g = true
      · exact Or.inr ⟨h, hc⟩
      · exact Or.inl (fe_trans (fe_trans (fe_dT_of_lt hg hu h (by simpa using hc)) hud) hdz)
    rcases hT4 g hg (fe_trans hgW hWT) with h | h | h
    · exact Or.inl (fe_trans h hdz)
    · rcases hlow hu₁p hu₁d h with h' | h'
      · exact Or.inl h'
      · exact Or.inr (Or.inl h')
    · by_cases hc : fe u₂ g = true
      · exact Or.inr (Or.inr ⟨h, hc⟩)
      · have h3 := fe_trans (fe_dT_of_lt hg hu₂p h (by simpa using hc)) hu₂d
        rw [fe_prime_sum hg, Bool.or_eq_true] at h3
        rcases h3 with h3 | h3
        · exact Or.inl (fe_trans h3 hdz)
        · rcases hlow hu₁p hu₁d h3 with h' | h'
          · exact Or.inl h'
          · exact Or.inr (Or.inl h')

/-- **The first point exists** for `z = ω·C(a)` with `a` normal. -/
theorem exists_base {a : Tm} (ha : normal a = true) {g₁ g₂ : Tm}
    (hg₁ : primeAtom g₁ = true) (hg₂ : primeAtom g₂ = true)
    (h₁P : fe g₁ (cone (om (cone a))) = true) (h₂P : fe g₂ (cone (om (cone a))) = true)
    (h₁z : fe g₁ (om (cone a)) = false) (h₂z : fe g₂ (om (cone a)) = false)
    (hz₁ : fe (om (cone a)) g₁ = false) (hz₂ : fe (om (cone a)) g₂ = false)
    (hne : ¬Eqv g₁ g₂) :
    ∃ W u₁ u₂ : Tm, Base (om (cone a)) W ∧ ∀ g : Tm, primeAtom g = true → fe g W = true →
      fe g (om (cone a)) = true ∨ Eqv g u₁ ∨ Eqv g u₂ := by
  refine exists_base_aux (z := om (cone a)) ha rfl (fun s hs ↦ ?_) hg₁ hg₂ h₁P h₂P h₁z h₂z hz₁ hz₂
    hne
  have h0 : fe (cone a) (dT (om (cone a))) = true := by
    change fe (cone a) (sum (sum (cone a) (sumL ((D (cone a)).map om))) zero) = true
    exact fe_trans (fe_sum_left _ _) (fe_sum_left _ _)
  rw [fe_om, fo_cone_cone]
  exact fe_trans h0 hs

/-- **Part (a) from the numbers of primes**, without a first point in the statement. Let
`z = ω·C(a)` with `a` normal and `P = C(z)`, and suppose that there are two inequivalent primes
under `P` which lie neither under nor above `z`. Let `l₁` contain a representative of every prime
between `z` and `P`, and let `l₂` be a list of pairwise inequivalent primes under `P` and not
under `z`. Then part (a) holds for every `N` with `l₁.length ≤ N` and `N + 1 ≤ l₂.length`. -/
theorem hasChain_of_two {a : Tm} (ha : normal a = true) {g₁ g₂ : Tm}
    (hg₁ : primeAtom g₁ = true) (hg₂ : primeAtom g₂ = true)
    (h₁P : fe g₁ (cone (om (cone a))) = true) (h₂P : fe g₂ (cone (om (cone a))) = true)
    (h₁z : fe g₁ (om (cone a)) = false) (h₂z : fe g₂ (om (cone a)) = false)
    (hz₁ : fe (om (cone a)) g₁ = false) (hz₂ : fe (om (cone a)) g₂ = false)
    (hne : ¬Eqv g₁ g₂) (l₁ l₂ : List Tm)
    (h₁ : ∀ g : Tm, primeAtom g = true → fe (om (cone a)) g = true →
      fe g (cone (om (cone a))) = true → ∃ g' ∈ l₁, Eqv g g')
    (h₂ : l₂.Pairwise fun x y ↦ ¬Eqv x y)
    (h₂' : ∀ g ∈ l₂, primeAtom g = true ∧ fe g (cone (om (cone a))) = true ∧
      fe g (om (cone a)) = false) {N : ℕ}
    (hN₁ : l₁.length ≤ N) (hN₂ : N + 1 ≤ l₂.length) : HasChain N := by
  obtain ⟨W, u₁, u₂, hb, hW⟩ := exists_base ha hg₁ hg₂ h₁P h₂P h₁z h₂z hz₁ hz₂ hne
  have hin : (l₂.filter fun g ↦ fe g W).length ≤ [u₁, u₂].length :=
    length_le_of_eqv (h₂.filter _) fun g hg ↦ by
      obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      rcases hW g (h₂' g hg1).1 hg2 with h | h | h
      · rw [(h₂' g hg1).2.2] at h
        exact absurd h (by simp)
      · exact ⟨u₁, List.mem_cons_self, h⟩
      · exact ⟨u₂, List.mem_cons_of_mem _ List.mem_cons_self, h⟩
  have hsum := length_filter_add (fun g ↦ fe g W) l₂
  have hin' : (l₂.filter fun g ↦ fe g W).length ≤ 2 := hin
  refine hasChain_of_base hb l₁ (om (cone a) :: l₂.filter fun g ↦ !fe g W) h₁
    (List.pairwise_cons.mpr ⟨fun g hg he ↦ ?_, h₂.filter _⟩) (fun g hg ↦ ?_) hN₁
    (by simp only [List.length_cons]; omega)
  · have := (h₂' g (List.mem_filter.mp hg).1).2.2
    rw [he.2] at this
    exact absurd this (by simp)
  · rcases List.mem_cons.mp hg with rfl | hg
    · exact ⟨rfl, fe_self_cone _, hb.hzW⟩
    · obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
      exact ⟨(h₂' g hg1).1, (h₂' g hg1).2.1, by simpa using hg2⟩

end Tm

end Funktor.Open.P58
