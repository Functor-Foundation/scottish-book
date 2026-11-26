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
import Funktor.Open.P58.Chain

/-!
# Shortening a chain of ideals by one step

If `Tm.Base z₂ W` and `Tm.ChainHyp z₂ W (Y :: Y' :: Ys)` hold and the first block `Y` is a normal
prime which lies neither under nor above `z₂`, then the first point can be replaced by a point
over `W` and `Y`: there is a normal term `W⁺` with `Tm.Base z₂ W⁺` and
`Tm.ChainHyp z₂ W⁺ (Y' :: Ys)` (`Tm.shorten_chain`). So one long chain gives chains of all smaller
lengths, as long as the removed blocks satisfy the side conditions: `Tm.hasChain_interval` gives
part (a) of the problem (`HasChain N`) for every `N` between the number of the blocks which are
kept and the number of all blocks.
-/

namespace Funktor.Open.P58

open ScottishBook58

/-- Part (a) of Problem 58 for a given `N`: sets of reals `A p B p C` and
`A p A₁ p ⋯ p A_N p C`. -/
def HasChain (N : ℕ) : Prop :=
  ∃ (A B C : Set ℝ) (As : Fin (N + 2) → Set ℝ), Precedes A B ∧ Precedes B C ∧
    As 0 = A ∧ As (Fin.last _) = C ∧ ∀ i : Fin (N + 1), Precedes (As i.castSucc) (As i.succ)

namespace Tm

/-- A prime lying strictly under a prime `Y` lies under the proper part of `Y`. -/
theorem fe_dT_of_lt {a Y : Tm} (ha : primeAtom a = true) (hY : primeAtom Y = true)
    (h : fe a Y = true) (hn : fe Y a = false) : fe a (dT Y) = true := by
  obtain ⟨k, hk⟩ := (fe_iff a Y).mp h
  obtain ⟨-, f, hf⟩ := isPrime_of_primeAtom a ha (Fin k) (fun _ ↦ Y.space) hk
  have e := hf.toHomeomorph
  rcases atomic_dich (atomic_of_primeAtom hY) (Set.range f) with h' | h'
  · have := (fe_iff Y a).mpr (FinEmb.of_emb (h'.trans (Emb.of_homeomorph e.symm)))
    rw [hn] at this
    exact absurd this (by simp)
  · exact (fe_iff a (dT Y)).mpr (FinEmb.emb_trans (Emb.of_homeomorph e) h')

/-- The sum of a nonempty list of terms. -/
def sumN : Tm → List Tm → Tm
  | x, [] => x
  | x, y :: l => sum x (sumN y l)

theorem atoms_sumN : ∀ (x : Tm) (l : List Tm), (∀ p ∈ x :: l, primeAtom p = true) →
    atoms (sumN x l) = x :: l
  | x, [], h => atoms_of_primeAtom (h x List.mem_cons_self)
  | x, y :: l, h => by
    change atoms x ++ atoms (sumN y l) = x :: y :: l
    rw [atoms_of_primeAtom (h x List.mem_cons_self),
      atoms_sumN y l fun p hp ↦ h p (List.mem_cons_of_mem _ hp)]
    rfl

theorem fe_mem_sumN : ∀ (x : Tm) (l : List Tm) {g : Tm}, g ∈ x :: l → fe g (sumN x l) = true
  | x, [], g, h => by
    obtain rfl := List.mem_singleton.mp h
    exact fe_refl g
  | x, y :: l, g, h => by
    rcases List.mem_cons.mp h with rfl | h
    · exact fe_sum_left _ _
    · exact fe_trans (fe_mem_sumN y l h) (fe_sum_right _ _)

theorem fe_sumN : ∀ (x : Tm) (l : List Tm) {s : Tm}, (∀ g ∈ x :: l, fe g s = true) →
    fe (sumN x l) s = true
  | x, [], _, h => h x List.mem_cons_self
  | x, y :: l, s, h => by
    change fe (sum x (sumN y l)) s = true
    rw [fe_sum, Bool.and_eq_true]
    exact ⟨h x List.mem_cons_self, fe_sumN y l fun g hg ↦ h g (List.mem_cons_of_mem _ hg)⟩

theorem normal_of_mem_atoms : ∀ {a : Tm}, normal a = true → ∀ p ∈ atoms a, normal p = true
  | pt, h, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact h
  | cone a, h, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact h
  | om pt, h, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact h
  | om (cone a), h, p, hp => by
    obtain rfl := List.mem_singleton.mp hp
    exact h
  | sum a b, h, p, hp => by
    simp only [normal, Bool.and_eq_true] at h
    rcases List.mem_append.mp hp with hp | hp
    · exact normal_of_mem_atoms h.1 p hp
    · exact normal_of_mem_atoms h.2.1 p hp

/-- Two primes are incomparable. -/
def Inc (p q : Tm) : Prop := fe p q = false ∧ fe q p = false

theorem pairwise_atoms_of_normal : ∀ {a : Tm}, normal a = true → (atoms a).Pairwise Inc
  | pt, _ => List.pairwise_singleton _ _
  | cone _, _ => List.pairwise_singleton _ _
  | om pt, _ => List.pairwise_singleton _ _
  | om (cone _), _ => List.pairwise_singleton _ _
  | sum a b, h => by
    simp only [normal, Bool.and_eq_true] at h
    refine List.pairwise_append.mpr ⟨pairwise_atoms_of_normal h.1, pairwise_atoms_of_normal h.2.1,
      fun p hp q hq ↦ ?_⟩
    have := List.all_eq_true.mp (List.all_eq_true.mp h.2.2 p hp) q hq
    simpa [Inc] using this

theorem normal_sumN : ∀ (x : Tm) (l : List Tm),
    (∀ p ∈ x :: l, normal p = true ∧ primeAtom p = true) → (x :: l).Pairwise Inc →
    normal (sumN x l) = true
  | x, [], h, _ => (h x List.mem_cons_self).1
  | x, y :: l, h, hp => by
    have hx := h x List.mem_cons_self
    have hrest : ∀ p ∈ y :: l, normal p = true ∧ primeAtom p = true :=
      fun p hp' ↦ h p (List.mem_cons_of_mem _ hp')
    obtain ⟨hxl, hl⟩ := List.pairwise_cons.mp hp
    change (normal x && (normal (sumN y l) &&
      (atoms x).all fun p ↦ (atoms (sumN y l)).all fun q ↦ !fe p q && !fe q p)) = true
    rw [hx.1, normal_sumN y l hrest hl, atoms_of_primeAtom hx.2,
      atoms_sumN y l fun p hp' ↦ (hrest p hp').2]
    simp only [Bool.true_and, List.all_cons, List.all_nil, Bool.and_true, List.all_eq_true,
      Bool.and_eq_true, Bool.not_eq_true']
    exact ⟨⟨(hxl y List.mem_cons_self).1, (hxl y List.mem_cons_self).2⟩,
      fun q hq ↦ ⟨(hxl q (List.mem_cons_of_mem _ hq)).1, (hxl q (List.mem_cons_of_mem _ hq)).2⟩⟩

theorem D_primeAtom : ∀ {p : Tm}, primeAtom p = true → ∃ d, D p = [d]
  | pt, _ => ⟨_, rfl⟩
  | cone _, _ => ⟨_, rfl⟩
  | om pt, _ => ⟨_, rfl⟩
  | om (cone _), _ => ⟨_, rfl⟩

theorem fe_dT_of_mem_D {p d : Tm} (hp : primeAtom p = true) (hd : d ∈ D p) :
    fe (dT p) d = true := by
  obtain ⟨d', hd'⟩ := D_primeAtom hp
  rw [hd'] at hd
  obtain rfl := List.mem_singleton.mp hd
  unfold dT
  rw [hd']
  change fe (sum d zero) d = true
  rw [fe_sum, fe_refl, fe_zero]
  rfl

/-- A proper part of a sum of primes contains the proper part of one of them and all the
others. -/
theorem mem_D_sumN : ∀ (x : Tm) (l : List Tm), (∀ p ∈ x :: l, primeAtom p = true) →
    ∀ W' ∈ D (sumN x l), ∃ (g : Tm) (l₁ l₂ : List Tm), x :: l = l₁ ++ g :: l₂ ∧
      fe (dT g) W' = true ∧ ∀ g' ∈ l₁ ++ l₂, fe g' W' = true
  | x, [], h, W', hW' =>
    ⟨x, [], [], rfl, fe_dT_of_mem_D (h x List.mem_cons_self) hW', fun g' hg' ↦ by
      simp at hg'⟩
  | x, y :: l, h, W', hW' => by
    change W' ∈ (D x).map (fun a' ↦ sum a' (sumN y l)) ++
      (D (sumN y l)).map (fun b' ↦ sum x b') at hW'
    rcases List.mem_append.mp hW' with hW' | hW'
    · obtain ⟨d, hd, rfl⟩ := List.mem_map.mp hW'
      refine ⟨x, [], y :: l, rfl, fe_mono_left _ (fe_dT_of_mem_D (h x List.mem_cons_self) hd),
        fun g' hg' ↦ ?_⟩
      exact fe_trans (fe_mem_sumN y l (by simpa using hg')) (fe_sum_right _ _)
    · obtain ⟨W'', hW'', rfl⟩ := List.mem_map.mp hW'
      obtain ⟨g, l₁, l₂, hl, hg, hrest⟩ :=
        mem_D_sumN y l (fun p hp ↦ h p (List.mem_cons_of_mem _ hp)) W'' hW''
      refine ⟨g, x :: l₁, l₂, by rw [hl]; rfl, fe_trans hg (fe_sum_right _ _), fun g' hg' ↦ ?_⟩
      rcases List.mem_cons.mp (by simpa using hg' : g' ∈ x :: (l₁ ++ l₂)) with rfl | hg'
      · exact fe_sum_left _ _
      · exact fe_trans (hrest g' hg') (fe_sum_right _ _)

/-- The proper part of a sum of primes in which the first prime is replaced by its proper
part. -/
theorem head_D_sumN (x : Tm) (l : List Tm) (hx : primeAtom x = true) :
    ∃ W' ∈ D (sumN x l), fe (dT x) W' = true ∧ ∀ g' ∈ l, fe g' W' = true := by
  obtain ⟨d, hd⟩ := D_primeAtom hx
  have hdm : d ∈ D x := by rw [hd]; exact List.mem_singleton.mpr rfl
  cases l with
  | nil => exact ⟨d, hdm, fe_dT_of_mem_D hx hdm, fun g' hg' ↦ by simp at hg'⟩
  | cons y l =>
    refine ⟨sum d (sumN y l), ?_, fe_mono_left _ (fe_dT_of_mem_D hx hdm), fun g' hg' ↦
      fe_trans (fe_mem_sumN y l hg') (fe_sum_right _ _)⟩
    change sum d (sumN y l) ∈ (D x).map (fun a' ↦ sum a' (sumN y l)) ++
      (D (sumN y l)).map (fun b' ↦ sum x b')
    exact List.mem_append_left _ (List.mem_map_of_mem hdm)

section shorten

variable {z₂ W : Tm}

/-- The hypotheses on the chain depend only on the ideal of the collected blocks. -/
theorem ChainHyp.congr : ∀ (Ys : List Tm) {Wc Wc' : Tm}, fe Wc Wc' = true → fe Wc' Wc = true →
    ChainHyp z₂ Wc Ys → ChainHyp z₂ Wc' Ys
  | [], _, _, h, _, hc => fe_trans (hc : fe (cone z₂) _ = true) h
  | Y :: Ys, Wc, Wc', h, h', hc => by
    obtain ⟨hY, hYP, hd, hnew, hrest⟩ := hc
    refine ⟨hY, hYP, fe_trans hd h, ?_, ChainHyp.congr Ys ?_ ?_ hrest⟩
    · by_contra hcon
      have := fe_trans (by simpa using hcon : fe Y Wc' = true) h'
      rw [hnew] at this
      exact absurd this (by simp)
    · rw [fe_sum, Bool.and_eq_true]
      exact ⟨fe_mono_left Y h, fe_sum_right _ _⟩
    · rw [fe_sum, Bool.and_eq_true]
      exact ⟨fe_mono_left Y h', fe_sum_right _ _⟩

/-- Adding a new block `Y` to the first point: a normal term for the blocks of `W` together with
`Y`, satisfying the hypotheses on the first point again. -/
theorem Base.add_block (hb : Base z₂ W) {Y : Tm} (hYn : normal Y = true)
    (hYp : primeAtom Y = true) (hYP : fe Y (cone z₂) = true) (hnew : fe Y W = false)
    (hYz : fe Y z₂ = false) (hzY : fe z₂ Y = false) :
    ∃ W' : Tm, Base z₂ W' ∧ fe (sum W Y) W' = true ∧ fe W' (sum W Y) = true := by
  -- the atoms of `W` which do not lie under `Y`
  obtain ⟨K, hKdef⟩ : ∃ K : List Tm, K = (atoms W).filter fun g ↦ !fe g Y := ⟨_, rfl⟩
  have hKmem : ∀ g ∈ K, g ∈ atoms W ∧ fe g Y = false := by
    intro g hg
    rw [hKdef, List.mem_filter] at hg
    exact ⟨hg.1, by simpa using hg.2⟩
  have hatomW : ∀ g ∈ atoms W, fe g W = true := fun g hg ↦
    (fe_iff _ _).mpr (FinEmb.of_emb (atom_emb hg))
  have hYg : ∀ g ∈ atoms W, fe Y g = false := by
    intro g hg
    by_contra h
    have := fe_trans (by simpa using h : fe Y g = true) (hatomW g hg)
    rw [hnew] at this
    exact absurd this (by simp)
  have hprime : ∀ p ∈ Y :: K, primeAtom p = true := by
    intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hYp
    · exact primeAtom_of_normal hb.nW p (hKmem p hp).1
  have hnp : ∀ p ∈ Y :: K, normal p = true ∧ primeAtom p = true := by
    intro p hp
    refine ⟨?_, hprime p hp⟩
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hYn
    · exact normal_of_mem_atoms hb.nW p (hKmem p hp).1
  have hpw : (Y :: K).Pairwise Inc := by
    refine List.pairwise_cons.mpr ⟨fun g hg ↦ ⟨hYg g (hKmem g hg).1, (hKmem g hg).2⟩, ?_⟩
    rw [hKdef]
    exact (pairwise_atoms_of_normal hb.nW).filter _
  -- every atom of `W` lies under a term containing `K` and the proper part of `Y`
  have hWle : ∀ s : Tm, fe (dT Y) s = true → (∀ g ∈ K, fe g s = true) → fe W s = true := by
    intro s hs hK
    refine fe_of_atoms W fun a ha ↦ ?_
    by_cases haY : fe a Y = true
    · exact fe_trans (fe_dT_of_lt (primeAtom_of_normal hb.nW a ha) hYp haY (hYg a ha)) hs
    · exact hK a (by rw [hKdef, List.mem_filter]; exact ⟨ha, by simpa using haY⟩)
  have hWW' : fe W (sumN Y K) = true := by
    refine fe_of_atoms W fun a ha ↦ ?_
    by_cases haY : fe a Y = true
    · exact fe_trans haY (fe_mem_sumN Y K List.mem_cons_self)
    · exact fe_mem_sumN Y K (List.mem_cons_of_mem _
        (by rw [hKdef, List.mem_filter]; exact ⟨ha, by simpa using haY⟩))
  have hYW' : fe Y (sumN Y K) = true := fe_mem_sumN Y K List.mem_cons_self
  have hW'sum : fe (sumN Y K) (sum W Y) = true := by
    refine fe_sumN Y K fun g hg ↦ ?_
    rcases List.mem_cons.mp hg with rfl | hg
    · exact fe_sum_right _ _
    · exact fe_mono_left _ (hatomW g (hKmem g hg).1)
  have hsumP : fe (sum W Y) (cone z₂) = true := by rw [fe_sum, hb.hWP, hYP]; rfl
  refine ⟨sumN Y K, ⟨hb.nz, hb.pz, normal_sumN Y K hnp hpw, fe_trans hW'sum hsumP, ?_, ?_, ?_, ?_⟩,
    by rw [fe_sum, hWW', hYW']; rfl, hW'sum⟩
  · by_contra h
    have := fe_trans hYW' (by simpa using h : fe (sumN Y K) z₂ = true)
    rw [hYz] at this
    exact absurd this (by simp)
  · by_contra h
    have := fe_trans (by simpa using h : fe z₂ (sumN Y K) = true) hW'sum
    rw [fe_prime_sum hb.pz, hb.hzW, hzY] at this
    exact absurd this (by simp)
  · intro W'' hW''
    obtain ⟨g, l₁, l₂, hl, hg, hrest⟩ := mem_D_sumN Y K hprime W'' hW''
    by_contra h
    have hz : fe W'' z₂ = true := by simpa using h
    cases l₁ with
    | nil =>
      obtain ⟨rfl, rfl⟩ : Y = g ∧ K = l₂ := by simpa using hl
      have := fe_trans (hWle W'' hg fun g' hg' ↦ hrest g' (by simpa using hg')) hz
      rw [hb.hWz] at this
      exact absurd this (by simp)
    | cons a l₁ =>
      obtain ⟨rfl, -⟩ : Y = a ∧ K = l₁ ++ g :: l₂ := by simpa using hl
      have := fe_trans (hrest Y (by simp)) hz
      rw [hYz] at this
      exact absurd this (by simp)
  · obtain ⟨W'', hW'', h1, h2⟩ := head_D_sumN Y K hYp
    obtain ⟨Ws, hWs, hK1, hK2⟩ := hb.hK
    have hle : fe Ws W'' = true := fe_trans (fe_of_mem_D W hWs) (hWle W'' h1 h2)
    exact ⟨W'', hW'', fe_trans hK1 hle, fe_trans hK2 (fe_cone_of_fe hle)⟩

/-- **Shortening.** The first block of the chain can be moved into the first point. -/
theorem shorten_chain (hb : Base z₂ W) {Y : Tm} {Ys : List Tm}
    (hc : ChainHyp z₂ W (Y :: Ys)) (hYn : normal Y = true) (hYz : fe Y z₂ = false)
    (hzY : fe z₂ Y = false) : ∃ W' : Tm, Base z₂ W' ∧ ChainHyp z₂ W' Ys := by
  obtain ⟨hYp, hYP, -, hnew, hrest⟩ := hc
  obtain ⟨W', hb', h1, h2⟩ := hb.add_block hYn hYp hYP hnew hYz hzY
  exact ⟨W', hb', ChainHyp.congr Ys h1 h2 hrest⟩

end shorten

/-- The side conditions on a block which is moved into the first point: it is normal and lies
neither under nor above `z₂`. -/
def Movable (z₂ Y : Tm) : Prop := normal Y = true ∧ fe Y z₂ = false ∧ fe z₂ Y = false

/-- Shortening by several steps. -/
theorem shorten_chain_many (z₂ : Tm) : ∀ (Pre : List Tm) (W : Tm) (Ys : List Tm), Base z₂ W →
    ChainHyp z₂ W (Pre ++ Ys) → (∀ Y ∈ Pre, Movable z₂ Y) →
    ∃ W' : Tm, Base z₂ W' ∧ ChainHyp z₂ W' Ys
  | [], W, _, hb, hc, _ => ⟨W, hb, hc⟩
  | Y :: Pre, W, Ys, hb, hc, h => by
    obtain ⟨hn, h1, h2⟩ := h Y List.mem_cons_self
    obtain ⟨W', hb', hc'⟩ := shorten_chain hb (Ys := Pre ++ Ys) hc hn h1 h2
    exact shorten_chain_many z₂ Pre W' Ys hb' hc' fun Y' hY' ↦ h Y' (List.mem_cons_of_mem _ hY')

/-- A chain of ideals whose first blocks are movable gives the sets of part (a) with `N` the
number of the remaining blocks. -/
theorem hasChain_of_chain {z₂ W : Tm} (hb : Base z₂ W) (Pre Ys : List Tm) (hne : Ys ≠ [])
    (hc : ChainHyp z₂ W (Pre ++ Ys)) (h : ∀ Y ∈ Pre, Movable z₂ Y) : HasChain Ys.length := by
  obtain ⟨W', hb', hc'⟩ := shorten_chain_many z₂ Pre W Ys hb hc h
  cases Ys with
  | nil => exact absurd rfl hne
  | cons Y Ys => exact example_of_chain_hyp hb' hc'

/-- **One chain of ideals gives an interval of lengths.** If the blocks `Us` are movable, then
part (a) holds for every `N` between the number of the remaining blocks and the number of all
blocks. -/
theorem hasChain_interval {z₂ W : Tm} (hb : Base z₂ W) (Us Ys : List Tm) (hne : Ys ≠ [])
    (hc : ChainHyp z₂ W (Us ++ Ys)) (h : ∀ Y ∈ Us, Movable z₂ Y) {N : ℕ} (h1 : Ys.length ≤ N)
    (h2 : N ≤ Us.length + Ys.length) : HasChain N := by
  obtain ⟨k, rfl⟩ : ∃ k, N = Ys.length + k := ⟨N - Ys.length, by omega⟩
  have key := hasChain_of_chain hb (Us.take (Us.length - k)) (Us.drop (Us.length - k) ++ Ys)
    (by simp [hne]) (by rw [← List.append_assoc, List.take_append_drop]; exact hc)
    (fun Y hY ↦ h Y (List.mem_of_mem_take hY))
  have hlen : (Us.drop (Us.length - k) ++ Ys).length = Ys.length + k := by
    rw [List.length_append, List.length_drop]
    omega
  rw [hlen] at key
  exact key

end Tm

end Funktor.Open.P58
