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
import Funktor.Open.P58.CheckerMulti
import Funktor.Open.P58.Proper

/-!
# The test passes for every chain of ideals

Let `z₂` and `W` be normal terms, `P = C(z₂)`, and let the absorbing part of the flag be
`absOf W`, the sum of the cones over the proper parts of `W`. `Tm.mcheck_of_chain` shows that
`Tm.mcheck (absOf W) z₂ W Ys = true` under hypotheses stated with `Tm.fe` only:

* `Tm.Base z₂ W`: `z₂` is a prime; `W` lies under `P` but neither under `z₂` nor above `z₂`; no
  proper part of `W` lies under `z₂`; some proper part of `W` contains the proper part of `z₂`
  and has `z₂` under its cone;
* `Tm.ChainHyp z₂ W Ys`: every `Y` of the list is a prime under `P`, its proper part lies under
  the blocks collected so far and `Y` itself does not; at the end `P` lies under the blocks.

Together with `Tm.example_of_mcheck` this gives sets of reals with `A p B p C` and
`A p A₁ p ⋯ p A_N p C`, `N = Ys.length` (`Tm.example_of_chain_hyp`).
-/

namespace Funktor.Open.P58

open ScottishBook58

namespace Tm

theorem fe_self_cone (a : Tm) : fe a (cone a) = true :=
  fe_trans (fe_self_om a) (by rw [fe_om]; exact fo_self_cone a)

theorem fe_of_fe_cone {a s : Tm} (h : fe (cone a) s = true) : fe a s = true :=
  fe_trans (fe_self_cone a) h

theorem fe_of_fo {t s : Tm} (h : fo t s = true) : fe t s = true :=
  (fe_iff t s).mpr (FinEmb.emb_trans (emb_sigma_nat_self (X := t.space)) ((fo_iff t s).mp h))

theorem fe_mono_left {t a : Tm} (b : Tm) (h : fe t a = true) : fe t (sum a b) = true :=
  fe_trans h (fe_sum_left a b)

theorem fo_mono_right {t b : Tm} (a : Tm) (h : fo t b = true) : fo t (sum a b) = true :=
  fo_trans h (fe_sum_right a b)

theorem fo_sumL {l : List Tm} {s : Tm} (h : ∀ t ∈ l, fo t s = true) : fo (sumL l) s = true := by
  induction l with
  | nil => rfl
  | cons x l ih =>
    change fo (sum x (sumL l)) s = true
    rw [fo_sum, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, ih fun t ht ↦ h t (List.mem_cons_of_mem _ ht)⟩

theorem atomic_of_primeAtom : ∀ {p : Tm}, primeAtom p = true → atomic p = true
  | pt, _ => rfl
  | cone _, _ => rfl
  | om pt, _ => rfl
  | om (cone _), _ => rfl

theorem atoms_of_primeAtom : ∀ {p : Tm}, primeAtom p = true → atoms p = [p]
  | pt, _ => rfl
  | cone _, _ => rfl
  | om pt, _ => rfl
  | om (cone _), _ => rfl

/-- The absorbing part of the flag for a first point over `W`: the cones over the proper parts
of `W`. -/
def absOf (W : Tm) : Tm := sumL ((D W).map cone)

theorem absOk_sumL_cone : ∀ l : List Tm, absOk (sumL (l.map cone)) = true
  | [] => rfl
  | x :: l => by
    change (absOk (cone x) && absOk (sumL (l.map cone))) = true
    rw [absOk_sumL_cone l]
    rfl

theorem bases_sumL_cone : ∀ l : List Tm, bases (sumL (l.map cone)) = l
  | [] => rfl
  | x :: l => by
    change bases (cone x) ++ bases (sumL (l.map cone)) = x :: l
    rw [bases_sumL_cone l]
    rfl

theorem fe_cone_mflag (X F z₂ : Tm) :
    fe (cone X) (mflag F z₂) = (fe (cone X) F || fe (cone X) (cone z₂)) := rfl

theorem exists_of_fe_cone_absOf {X W : Tm} (h : fe (cone X) (absOf W) = true) :
    ∃ W' ∈ D W, fe (cone X) (cone W') = true := by
  obtain ⟨t, ht, h'⟩ := exists_of_fe_cone_sumL _ h
  obtain ⟨W', hW', rfl⟩ := List.mem_map.mp ht
  exact ⟨W', hW', h'⟩

theorem fe_cone_absOf {W W' : Tm} (hW' : W' ∈ D W) : fe (cone W') (absOf W) = true :=
  fe_mem_sumL (List.mem_map_of_mem hW')

theorem smallB_absOf {W s : Tm} (h : ∀ W' ∈ D W, fo (cone W') s = false) :
    smallB (absOf W) s = true := by
  unfold smallB absOf
  rw [bases_sumL_cone]
  exact List.all_eq_true.mpr fun a ha ↦ by rw [h a ha]; rfl

/-- The hypotheses on the first point `W` of the long chain, for the cone `P = C(z₂)`. -/
structure Base (z₂ W : Tm) : Prop where
  nz : normal z₂ = true
  pz : primeAtom z₂ = true
  nW : normal W = true
  hWP : fe W (cone z₂) = true
  hWz : fe W z₂ = false
  hzW : fe z₂ W = false
  hD1 : ∀ W' ∈ D W, fe W' z₂ = false
  hK : ∃ W' ∈ D W, fe (dT z₂) W' = true ∧ fe z₂ (cone W') = true

/-- The hypotheses on the list of blocks added to the point, starting from the blocks `Wc`. -/
def ChainHyp (z₂ : Tm) : Tm → List Tm → Prop
  | Wc, [] => fe (cone z₂) Wc = true
  | Wc, Y :: Ys => primeAtom Y = true ∧ fe Y (cone z₂) = true ∧ fe (dT Y) Wc = true ∧
      fe Y Wc = false ∧ ChainHyp z₂ (sum Wc Y) Ys

section base

variable {z₂ W : Tm}

/-- If a block is still to be added, `P` does not lie under the blocks collected so far. -/
theorem ChainHyp.top_new {Wc Y : Tm} {Ys : List Tm} (h : ChainHyp z₂ Wc (Y :: Ys)) :
    fe (cone z₂) Wc = false := by
  obtain ⟨-, hYP, -, hY, -⟩ := h
  by_contra h'
  have := fe_trans hYP (by simpa using h' : fe (cone z₂) Wc = true)
  rw [hY] at this
  exact absurd this (by simp)

theorem Base.nonempty_z (hb : Base z₂ W) : z₂.nonempty = true := nonempty_of_normal hb.nz

/-- `z₂` does not lie under a proper part of `W`. -/
theorem Base.hD2 (hb : Base z₂ W) : ∀ W' ∈ D W, fe z₂ W' = false := fun W' hW' ↦ by
  by_contra h
  have := fe_trans (by simpa using h : fe z₂ W' = true) (fe_of_mem_D W hW')
  rw [hb.hzW] at this
  exact absurd this (by simp)

/-- The cones of the flag do not lie under `P`. -/
theorem Base.part_not_le (hb : Base z₂ W) {W' : Tm} (hW' : W' ∈ D W) :
    fe (cone W') (cone z₂) = false := by
  rw [fe_cone_cone, hb.hD1 W' hW', Bool.or_false]
  by_contra h
  have h1 := fe_of_fe_cone (by simpa using h : fe (cone W') z₂ = true)
  rw [hb.hD1 W' hW'] at h1
  exact absurd h1 (by simp)

/-- A point over blocks containing `W` does not lie under `P`. -/
theorem Base.cone_not_le_top (hb : Base z₂ W) {Wc : Tm} (h : fe W Wc = true) :
    fe (cone Wc) (cone z₂) = false := by
  have hz : fe Wc z₂ = false := by
    by_contra h'
    have := fe_trans h (by simpa using h' : fe Wc z₂ = true)
    rw [hb.hWz] at this
    exact absurd this (by simp)
  rw [fe_cone_cone, hz, Bool.or_false]
  by_contra h'
  have := fe_of_fe_cone (by simpa using h' : fe (cone Wc) z₂ = true)
  rw [hz] at this
  exact absurd this (by simp)

/-- A point over blocks containing `W` is not absorbed by the flag. -/
theorem Base.cone_not_abs (hb : Base z₂ W) {Wc : Tm} (h : fe W Wc = true) :
    fe (cone Wc) (mflag (absOf W) z₂) = false := by
  rw [fe_cone_mflag, hb.cone_not_le_top h, Bool.or_false]
  by_contra h'
  obtain ⟨W', hW', h1⟩ :=
    exists_of_fe_cone_absOf (by simpa using h' : fe (cone Wc) (absOf W) = true)
  have hne : Wc.nonempty = true := nonempty_of_fe h (nonempty_of_normal hb.nW)
  rw [fe_cone_cone, Bool.or_eq_true] at h1
  rcases h1 with h1 | h1
  · have := fe_trans h1 (fe_trans (fe_of_mem_D W hW') h)
    rw [fe_cone_self hne] at this
    exact absurd this (by simp)
  · have := fe_trans h h1
    rw [fe_D_false hb.nW W' hW'] at this
    exact absurd this (by simp)

/-- Countably many copies of a cone of the flag do not embed in blocks lying under `P`. -/
theorem Base.small_of_le (hb : Base z₂ W) {s : Tm} (h : fe s (cone z₂) = true) :
    smallB (absOf W) s = true := by
  refine smallB_absOf fun W' hW' ↦ ?_
  by_contra h'
  have := fe_trans (fe_of_fo (by simpa using h' : fo (cone W') s = true)) h
  rw [hb.part_not_le hW'] at this
  exact absurd this (by simp)

/-- Countably many copies of `P` do not embed in blocks lying under `P`. -/
theorem Base.fo_top_false (hb : Base z₂ W) {s : Tm} (h : fe s (cone z₂) = true) :
    fo (cone z₂) s = false := by
  by_contra h'
  have := fo_trans (by simpa using h' : fo (cone z₂) s = true) h
  rw [fo_cone_cone, fe_cone_self hb.nonempty_z] at this
  exact absurd this (by simp)

/-- `P` does not lie under a cone of the flag, as long as `P` does not lie under `W`. -/
theorem Base.top_not_le_part (hb : Base z₂ W) (hP : fe (cone z₂) W = false) {W' : Tm}
    (hW' : W' ∈ D W) : fe (cone z₂) (cone W') = false := by
  rw [fe_cone_cone, hb.hD2 W' hW', Bool.or_false]
  by_contra h
  have := fe_trans (by simpa using h : fe (cone z₂) W' = true) (fe_of_mem_D W hW')
  rw [hP] at this
  exact absurd this (by simp)

theorem Base.first (hb : Base z₂ W) (hP : fe (cone z₂) W = false) :
    mfirstGenOk (absOf W) z₂ W = true := by
  simp only [mfirstGenOk, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true]
  refine ⟨fun W' hW' ↦ ?_, ?_, hb.cone_not_abs (fe_refl W), ?_, ?_⟩
  · rw [fe_cone_mflag, fe_cone_absOf hW', Bool.true_or]
  · exact fo_mono_right _ (fo_om_of_fe hb.hWP)
  · refine smallB_absOf fun W' hW' ↦ ?_
    rw [fo_cone_cone]
    by_contra h
    have := fe_trans (by simpa using h : fe (cone W') W = true) hb.hWP
    rw [hb.part_not_le hW'] at this
    exact absurd this (by simp)
  · rw [fo_cone_cone]
    exact hP

theorem Base.short (hb : Base z₂ W) (hP : fe (cone z₂) W = false) :
    mshortOk (absOf W) z₂ = true := by
  have hz := hb.nonempty_z
  simp only [mshortOk, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · exact smallB_absOf fun W' hW' ↦ by rw [fo_cone_cone]; exact hb.part_not_le hW'
  · rw [fo_cone_om]
    by_contra h
    obtain ⟨W', hW', h1⟩ :=
      exists_of_fe_cone_absOf (by simpa using h : fe (cone z₂) (absOf W) = true)
    rw [hb.top_not_le_part hP hW'] at h1
    exact absurd h1 (by simp)
  · rw [fo_cone_cone]
    exact fe_cone_self hz
  · rw [fo_cone_cone]
    exact fe_dT_self (p := cone z₂) hb.nz rfl
  · exact smallB_absOf fun W' hW' ↦ by rw [fo_cone_om]; exact hb.part_not_le hW'
  · have hPz : fe (cone (cone z₂)) (cone z₂) = false := fe_cone_self rfl
    rw [fe_cone_mflag, hPz, Bool.or_false]
    by_contra h
    obtain ⟨W', hW', h1⟩ :=
      exists_of_fe_cone_absOf (by simpa using h : fe (cone (cone z₂)) (absOf W) = true)
    rw [fe_cone_cone, Bool.or_eq_true] at h1
    have hPW' : fe (cone z₂) W' = false := by
      by_contra h2
      have := fe_trans (by simpa using h2 : fe (cone z₂) W' = true) (fe_of_mem_D W hW')
      rw [hP] at this
      exact absurd this (by simp)
    rcases h1 with h1 | h1
    · have := fe_of_fe_cone h1
      rw [hPW'] at this
      exact absurd this (by simp)
    · rw [hPW'] at h1
      exact absurd h1 (by simp)
  · obtain ⟨W', hW', hK1, hK2⟩ := hb.hK
    refine fo_sumL fun t ht ↦ ?_
    obtain rfl : t = sum (om z₂) (sumL ((D z₂).map cone)) := by simpa [D] using ht
    rw [fo_sum, Bool.and_eq_true]
    refine ⟨?_, fo_sumL fun t ht ↦ ?_⟩
    · rw [fo_om]
      exact fo_om_of_fe (fe_trans hK2 (fe_cone_absOf hW'))
    · obtain ⟨z', hz', rfl⟩ := List.mem_map.mp ht
      rw [fo_cone_om]
      exact fe_trans (fe_cone_of_fe (fe_trans (fe_mem_sumL hz') hK1)) (fe_cone_absOf hW')
  · exact fe_cone_self rfl

theorem Base.step (hb : Base z₂ W) {Wc Y : Tm} (hpr : allPrime Wc = true)
    (hW : fe W Wc = true) (hWc : fe Wc (cone z₂) = true) (hY : primeAtom Y = true)
    (hYP : fe Y (cone z₂) = true) (hd : fe (dT Y) Wc = true) (hnew : fe Y Wc = false) :
    mstepOk (absOf W) z₂ Wc Y = true := by
  have hsum : fe (sum Wc Y) (cone z₂) = true := by rw [fe_sum, hWc, hYP]; rfl
  have hne : Wc.nonempty = true := nonempty_of_fe hW (nonempty_of_normal hb.nW)
  have hW' : fe W (sum Wc Y) = true := fe_mono_left Y hW
  simp only [mstepOk, Bool.and_eq_true, Bool.not_eq_true']
  refine ⟨hpr, atomic_of_primeAtom hY, hd, fo_mono_right _ (fo_om_of_fe hsum),
    hb.cone_not_abs hW, ?_, hb.small_of_le hsum, hb.fo_top_false hsum, ?_⟩
  · rw [fe_cone_sum, fe_cone_self hne, Bool.false_or]
    by_contra h
    have := fe_trans (by simpa using h : fe (cone Wc) Y = true) hYP
    rw [hb.cone_not_le_top hW] at this
    exact absurd this (by simp)
  · rw [fe_cone_sum, hb.cone_not_abs hW', Bool.false_or, fe_cone_cone]
    have h1 : fe (cone (sum Wc Y)) Wc = false := by
      by_contra h
      have := fe_trans (by simpa using h : fe (cone (sum Wc Y)) Wc = true) (fe_sum_left Wc Y)
      rw [fe_cone_self (by simp [nonempty, hne])] at this
      exact absurd this (by simp)
    have h2 : fe (sum Wc Y) Wc = false := by rw [fe_sum, hnew, Bool.and_false]
    rw [h1, h2]
    rfl

theorem Base.chain (hb : Base z₂ W) : ∀ (Ys : List Tm) (Wc : Tm), allPrime Wc = true →
    fe W Wc = true → fe Wc (cone z₂) = true → ChainHyp z₂ Wc Ys →
    mchainOk (absOf W) z₂ Wc Ys = true
  | [], Wc, _, _, hWc, h => by
    simp only [mchainOk, Bool.and_eq_true]
    exact ⟨hWc, h⟩
  | Y :: Ys, Wc, hpr, hW, hWc, h => by
    obtain ⟨hY, hYP, hd, hnew, hrest⟩ := h
    simp only [mchainOk, Bool.and_eq_true]
    refine ⟨hb.step hpr hW hWc hY hYP hd hnew, hb.chain Ys (sum Wc Y) ?_ (fe_mono_left Y hW)
      (by rw [fe_sum, hWc, hYP]; rfl) hrest⟩
    unfold allPrime at hpr ⊢
    change (atoms Wc ++ atoms Y).all primeAtom = true
    rw [atoms_of_primeAtom hY, List.all_append, hpr]
    simp [hY]

/-- **The test passes for every chain of ideals.** -/
theorem mcheck_of_chain (hb : Base z₂ W) {Y : Tm} {Ys : List Tm}
    (hc : ChainHyp z₂ W (Y :: Ys)) : mcheck (absOf W) z₂ W (Y :: Ys) = true := by
  have hP := hc.top_new
  have hpr : allPrime W = true :=
    List.all_eq_true.mpr fun p hp ↦ primeAtom_of_normal hb.nW p hp
  simp only [mcheck, Bool.and_eq_true]
  exact ⟨absOk_sumL_cone _, hb.first hP, hb.chain _ W hpr (fe_refl W) hb.hWP hc, hb.short hP⟩

/-- Sets of reals from a chain of ideals: `A p B p C` and `A p A₁ p ⋯ p A_N p C` with `N` the
length of the list of blocks. -/
theorem example_of_chain_hyp (hb : Base z₂ W) {Y : Tm} {Ys : List Tm}
    (hc : ChainHyp z₂ W (Y :: Ys)) :
    ∃ (A B C : Set ℝ) (As : Fin ((Y :: Ys).length + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
      As 0 = A ∧ As (Fin.last _) = C ∧
      ∀ i : Fin ((Y :: Ys).length + 1), Precedes (As i.castSucc) (As i.succ) :=
  example_of_mcheck _ _ _ _ (mcheck_of_chain hb hc)

end base

end Tm

end Funktor.Open.P58
