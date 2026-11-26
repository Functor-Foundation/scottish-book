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
import Funktor.Open.P58.ProperCone

/-!
# The number of primes between `z` and `C(z)`, and one step of the chain of ideals

`Tm.lam z` is the number of primes `g` with `z ≼ g ≼ C(z)` up to equivalence, defined as the
length of a list `Tm.enumTop z` of pairwise inequivalent representatives.

* `Tm.hasChain_step`: let `v` be normal with a witness (`Tm.Wit`), and let `v → v'` be a step
  satisfying the hypotheses of the injection lemma (`Tm.SHyp`). Then part (a) of the problem
  holds for every `N` with `lam (ω·C(v)) ≤ N < lam (ω·C(v'))`.
* `Tm.lam_ge_of_K`: a lower bound for `lam (ω·C(v))` by the number of pairwise inequivalent
  cones under `C(v)` which are not under `v`.
* `Tm.exists_normal`: every nonempty term is equivalent to a normal term.
-/

namespace Funktor.Open.P58

namespace Tm

/-- Equivalence as a Boolean. -/
def eqvB (a b : Tm) : Bool := fe a b && fe b a

theorem eqvB_iff {a b : Tm} : eqvB a b = true ↔ Eqv a b := by
  simp [eqvB, Eqv]

/-- One representative of every equivalence class of a list. -/
def dedupE : List Tm → List Tm
  | [] => []
  | x :: l => if (dedupE l).any (fun g ↦ eqvB x g) then dedupE l else x :: dedupE l

theorem mem_of_mem_dedupE : ∀ (l : List Tm), ∀ g ∈ dedupE l, g ∈ l
  | [], g, h => by simp [dedupE] at h
  | x :: l, g, h => by
    rw [dedupE] at h
    split at h
    · exact List.mem_cons_of_mem _ (mem_of_mem_dedupE l g h)
    · rcases List.mem_cons.mp h with rfl | h
      · exact List.mem_cons_self
      · exact List.mem_cons_of_mem _ (mem_of_mem_dedupE l g h)

theorem pairwise_dedupE : ∀ l : List Tm, (dedupE l).Pairwise fun a b ↦ ¬Eqv a b
  | [] => List.Pairwise.nil
  | x :: l => by
    rw [dedupE]
    split
    · exact pairwise_dedupE l
    · rename_i h
      refine List.pairwise_cons.mpr ⟨fun g hg he ↦ ?_, pairwise_dedupE l⟩
      exact h (List.any_eq_true.mpr ⟨g, hg, eqvB_iff.mpr he⟩)

theorem exists_dedupE : ∀ (l : List Tm), ∀ g ∈ l, ∃ g' ∈ dedupE l, Eqv g g'
  | [], g, h => by simp at h
  | x :: l, g, h => by
    rw [dedupE]
    split
    · rename_i hx
      rcases List.mem_cons.mp h with rfl | h
      · obtain ⟨g', hg', h'⟩ := List.any_eq_true.mp hx
        exact ⟨g', hg', eqvB_iff.mp h'⟩
      · exact exists_dedupE l g h
    · rcases List.mem_cons.mp h with rfl | h
      · exact ⟨g, List.mem_cons_self, Eqv.refl g⟩
      · obtain ⟨g', hg', h'⟩ := exists_dedupE l g h
        exact ⟨g', List.mem_cons_of_mem _ hg', h'⟩

/-- Pairwise inequivalent representatives of the primes between `z` and `C(z)`. -/
def enumTop (z : Tm) : List Tm :=
  dedupE ((primesBelow (cone z)).filter fun g ↦ fe z g && fe g (cone z))

/-- The number of primes between `z` and `C(z)` up to equivalence. -/
def lam (z : Tm) : ℕ := (enumTop z).length

theorem enumTop_mem {z g : Tm} (h : g ∈ enumTop z) :
    primeAtom g = true ∧ fe z g = true ∧ fe g (cone z) = true := by
  obtain ⟨h1, h2⟩ := List.mem_filter.mp (mem_of_mem_dedupE _ g h)
  rw [Bool.and_eq_true] at h2
  exact ⟨(primesBelow_prime_normal _ g h1).1, h2.1, h2.2⟩

theorem enumTop_complete (z g : Tm) (hg : primeAtom g = true) (h1 : fe z g = true)
    (h2 : fe g (cone z) = true) : ∃ g' ∈ enumTop z, Eqv g g' := by
  obtain ⟨g₀, hg₀, he⟩ := primesBelow_complete (cone z) g hg h2
  obtain ⟨g', hg', he'⟩ := exists_dedupE
    ((primesBelow (cone z)).filter fun g ↦ fe z g && fe g (cone z)) g₀
    (List.mem_filter.mpr ⟨hg₀, by rw [fe_trans h1 he.1, fe_trans he.2 h2]; rfl⟩)
  exact ⟨g', hg', he.trans he'⟩

theorem pairwise_enumTop (z : Tm) : (enumTop z).Pairwise fun a b ↦ ¬Eqv a b :=
  pairwise_dedupE _

/-- A list of pairwise inequivalent primes between `z` and `C(z)` has at most `lam z` members. -/
theorem length_le_lam {z : Tm} {l : List Tm} (hp : l.Pairwise fun a b ↦ ¬Eqv a b)
    (hl : ∀ g ∈ l, primeAtom g = true ∧ fe z g = true ∧ fe g (cone z) = true) :
    l.length ≤ lam z :=
  length_le_of_eqv hp fun g hg ↦ enumTop_complete z g (hl g hg).1 (hl g hg).2.1 (hl g hg).2.2

/-- A list containing a representative of every prime between `z` and `C(z)` has at least
`lam z` members. -/
theorem lam_le {z : Tm} {l : List Tm}
    (h : ∀ g : Tm, primeAtom g = true → fe z g = true → fe g (cone z) = true →
      ∃ g' ∈ l, Eqv g g') : lam z ≤ l.length :=
  length_le_of_eqv (pairwise_enumTop z) fun g hg ↦
    h g (enumTop_mem hg).1 (enumTop_mem hg).2.1 (enumTop_mem hg).2.2

/-- Every nonempty term is equivalent to a normal term. -/
theorem exists_normal {t : Tm} (ht : t.nonempty = true) :
    ∃ t' : Tm, normal t' = true ∧ fe t t' = true ∧ fe t' t = true := by
  have hne : nrm t ≠ [] := by
    intro h
    have := fe_sumL_nrm t
    rw [h] at this
    exact absurd (nonempty_of_fe this ht) (by decide)
  obtain ⟨x, r, hxr⟩ := List.exists_cons_of_ne_nil hne
  have hA : ∀ p ∈ x :: r, primeAtom p = true ∧ normal p = true ∧ fe p t = true :=
    fun p hp ↦ nrm_mem (by rw [hxr]; exact hp)
  have hpw : (x :: r).Pairwise Inc := by
    rw [← hxr]
    exact pairwise_prune _
  refine ⟨sumN x r, normal_sumN x r (fun p hp ↦ ⟨(hA p hp).2.1, (hA p hp).1⟩) hpw, ?_,
    fe_sumN x r fun g hg ↦ (hA g hg).2.2⟩
  refine fe_trans (fe_sumL_nrm t) ?_
  rw [hxr]
  exact fe_sumL fun g hg ↦ fe_mem_sumN x r hg

theorem cone_not_le_cone {a b : Tm} (h : fe a b = false) : fe (cone a) (cone b) = false := by
  rw [fe_cone_cone, h, Bool.or_false]
  by_contra hc
  rw [fe_of_fe_cone (by simpa using hc : fe (cone a) b = true)] at h
  exact absurd h (by simp)

/-- A witness for `v`: a term `x` under `v` with `v ⋠ x` and `C(x) ⋠ v`. -/
structure Wit (v x : Tm) : Prop where
  h1 : fe x v = true
  h2 : fe v x = false
  h3 : fe (cone x) v = false

theorem Wit.xne {v x : Tm} (hw : Wit v x) (hv : v.nonempty = true) : x.nonempty = true := by
  by_contra hc
  have h0 : fe (cone x) pt = true := by
    rw [fe_cone_pt]
    simpa using hc
  have := fe_trans h0 (by rw [fe_pt]; exact hv : fe pt v = true)
  rw [hw.h3] at this
  exact absurd this (by simp)

theorem Wit.cone_v_not_le {v x : Tm} (hw : Wit v x) (hv : v.nonempty = true) :
    fe (cone v) (cone x) = false ∧ fe (cone v) v = false := by
  refine ⟨cone_not_le_cone hw.h2, fe_cone_self hv⟩

/-- Part (a) from the numbers of primes, for a normal `v` with a witness. -/
theorem hasChain_of_wit {v x : Tm} (nv : normal v = true) (hw : Wit v x) (l₁ l₂ : List Tm)
    (h₁ : ∀ g : Tm, primeAtom g = true → fe (om (cone v)) g = true →
      fe g (cone (om (cone v))) = true → ∃ g' ∈ l₁, Eqv g g')
    (h₂ : l₂.Pairwise fun a b ↦ ¬Eqv a b)
    (h₂' : ∀ g ∈ l₂, primeAtom g = true ∧ fe g (cone (om (cone v))) = true ∧
      fe g (om (cone v)) = false) {N : ℕ}
    (hN₁ : l₁.length ≤ N) (hN₂ : N + 1 ≤ l₂.length) : HasChain N := by
  have hv := nonempty_of_normal nv
  have hx := hw.xne hv
  obtain ⟨hcx, hcv⟩ := hw.cone_v_not_le hv
  have hox : fe (om (cone x)) v = false := by
    by_contra hc
    have := fe_trans (fe_self_om (cone x)) (by simpa using hc : fe (om (cone x)) v = true)
    rw [hw.h3] at this
    exact absurd this (by simp)
  -- the two terms
  have a1 : fe (sum (sum v (om v)) (cone x)) (om (cone v)) = true := by
    rw [fe_sum, SHyp.v_le_z v, fe_cone_om, fe_cone_of_fe hw.h1]
    rfl
  have a2 : fe (sum (sum v (om v)) (om (cone x))) (om (cone v)) = true := by
    rw [fe_sum, SHyp.v_le_z v, fe_om, fo_om_of_fe (fe_cone_of_fe hw.h1)]
    rfl
  have b1 : fe (sum (sum v (om v)) (cone x)) v = false := by
    rw [fe_sum, hw.h3, Bool.and_false]
  have b2 : fe (sum (sum v (om v)) (om (cone x))) v = false := by
    rw [fe_sum, hox, Bool.and_false]
  have c1 : fe (om (cone v)) (cone (sum (sum v (om v)) (cone x))) = false := by
    rw [fe_om, fo_cone_cone, fe_cone_sum, fe_cone_sum, fe_cone_om, hcv, hcx]
    rfl
  have c2 : fe (om (cone v)) (cone (sum (sum v (om v)) (om (cone x)))) = false := by
    rw [fe_om, fo_cone_cone, fe_cone_sum, fe_cone_sum, fe_cone_om, fe_cone_om, hcv, hcx]
    rfl
  have hne : ¬Eqv (cone (sum (sum v (om v)) (cone x)))
      (cone (sum (sum v (om v)) (om (cone x)))) := by
    intro he
    have e := eqv_of_eqv_cone (by simp [nonempty, hv]) (by simp [nonempty, hv]) he
    have := fe_trans (fe_sum_right (sum v (om v)) (om (cone x))) e.2
    rw [fe_prime_sum (p := om (cone x)) rfl, fe_prime_sum (p := om (cone x)) rfl, hox] at this
    rw [fe_om, fo_cone_om, hw.h3, fe_om, fo_cone_cone, fe_cone_self hx] at this
    exact absurd this (by simp)
  exact hasChain_of_two nv (g₁ := cone (sum (sum v (om v)) (cone x)))
    (g₂ := cone (sum (sum v (om v)) (om (cone x)))) rfl rfl
    (SHyp.cone_in_U a1 b1).1 (SHyp.cone_in_U a2 b2).1 (SHyp.cone_in_U a1 b1).2
    (SHyp.cone_in_U a2 b2).2 c1 c2 hne l₁ l₂ h₁ h₂ h₂' hN₁ hN₂

/-- **One step of the chain of ideals.** If `v` is normal with a witness and the step `v → v'`
satisfies the hypotheses of the injection lemma, then part (a) holds for every `N` with
`lam (ω·C(v)) ≤ N < lam (ω·C(v'))`. -/
theorem hasChain_step {v y v' x xw : Tm} (nv : normal v = true) (hw : Wit v xw)
    (h : SHyp v y v' x) {N : ℕ} (h1 : lam (om (cone v)) ≤ N) (h2 : N < lam (om (cone v'))) :
    HasChain N := by
  obtain ⟨l₂, hlen, hp, hmem⟩ := h.lemmaS (enumTop (om (cone v'))) (pairwise_enumTop _)
    (fun g hg ↦ enumTop_mem hg)
  exact hasChain_of_wit nv hw (enumTop (om (cone v))) l₂ (enumTop_complete _) hp hmem h1
    (by rw [hlen]; exact h2)

/-- A cone under `C(v)` which is not under `v`. -/
def IsK (v g : Tm) : Prop := (∃ a, g = cone a) ∧ fe g (cone v) = true ∧ fe g v = false

/-- A cone over a term containing `C(v)` does not lie under `ω·C(v)`. -/
theorem top_not_le {v s : Tm} (hv : v.nonempty = true) (hcs : fe (cone v) s = true) :
    fe (cone s) (om (cone v)) = false := by
  have h0 : fe s v = false := by
    by_contra hc
    have := fe_trans hcs (by simpa using hc : fe s v = true)
    rw [fe_cone_self hv] at this
    exact absurd this (by simp)
  rw [fe_cone_om]
  exact cone_not_le_cone h0

/-- **A lower bound for `lam`.** -/
theorem lam_ge_of_K {v : Tm} {K : List Tm} (hv : v.nonempty = true)
    (hp : K.Pairwise fun a b ↦ ¬Eqv a b) (hK : ∀ g ∈ K, IsK v g) :
    K.length + 2 ≤ lam (om (cone v)) := by
  have hlen : (om (cone v) :: cone (cone v) ::
      K.map fun g ↦ cone (sum (cone v) (om g))).length = K.length + 2 := by
    simp
  rw [← hlen]
  -- a prime `ω·g` with `g ∈ K` does not lie under `C(v)`
  have hog : ∀ g ∈ K, fe (om g) (cone v) = false := by
    intro g hg
    obtain ⟨⟨a, rfl⟩, -, h3⟩ := hK g hg
    rw [fe_om, fo_cone_cone]
    exact h3
  refine length_le_lam (List.pairwise_cons.mpr ⟨fun e he hee ↦ ?_,
    List.pairwise_cons.mpr ⟨fun e he hee ↦ ?_, ?_⟩⟩) fun e he ↦ ?_
  · -- `z` is not equivalent to a cone over a term containing `C(v)`
    rcases List.mem_cons.mp he with rfl | he
    · have := hee.2
      rw [top_not_le hv (fe_refl _)] at this
      exact absurd this (by simp)
    · obtain ⟨g, -, rfl⟩ := List.mem_map.mp he
      have := hee.2
      rw [top_not_le hv (fe_sum_left _ _)] at this
      exact absurd this (by simp)
  · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
    have e := eqv_of_eqv_cone (a := cone v) (b := sum (cone v) (om g)) rfl rfl hee
    have := fe_trans (fe_sum_right (cone v) (om g)) e.2
    rw [hog g hg] at this
    exact absurd this (by simp)
  · rw [List.pairwise_map]
    refine hp.imp_of_mem fun {g g'} hg hg' hgg' hee ↦ hgg' ?_
    have e := eqv_of_eqv_cone (a := sum (cone v) (om g)) (b := sum (cone v) (om g')) rfl rfl hee
    obtain ⟨⟨a, rfl⟩, -, -⟩ := hK g hg
    obtain ⟨⟨a', rfl⟩, -, -⟩ := hK g' hg'
    have key : ∀ {a a' : Tm}, fe (om (cone a)) (cone v) = false →
        fe (sum (cone v) (om (cone a))) (sum (cone v) (om (cone a'))) = true →
        fe (cone a) (cone a') = true := by
      intro a a' h0 h
      have := fe_trans (fe_sum_right (cone v) (om (cone a))) h
      rw [fe_prime_sum (p := om (cone a)) rfl, h0, Bool.false_or, fe_om, fo_cone_om] at this
      exact this
    exact ⟨key (hog _ hg) e.1, key (hog _ hg') e.2⟩
  · rcases List.mem_cons.mp he with rfl | he
    · exact ⟨rfl, fe_refl _, fe_self_cone _⟩
    rcases List.mem_cons.mp he with rfl | he
    · refine ⟨rfl, ?_, fe_cone_of_fe (fe_self_om _)⟩
      rw [fe_om, fo_cone_cone]
      exact fe_refl _
    · obtain ⟨g, hg, rfl⟩ := List.mem_map.mp he
      refine ⟨rfl, ?_, fe_cone_of_fe ?_⟩
      · rw [fe_om, fo_cone_cone]
        exact fe_sum_left _ _
      · rw [fe_sum, fe_self_om, Bool.true_and, fe_om]
        exact fo_om_of_fe (hK g hg).2.1

end Tm

end Funktor.Open.P58
