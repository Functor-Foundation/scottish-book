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
import Funktor.Open.P58.Count

/-!
# The chain of ideals and part (a) for every `N ≥ 4`

A *stage* (`Tm.Stage v k`) is a normal term `v` containing `ω·pt`, closed under `ω` (`ω·v ≼ v`),
with a witness and with at least `k + 2` pairwise inequivalent cones under `C(v)` which are not
under `v`. One *round* (`Tm.Stage.round`) passes from a stage `v` to the stage `v ⊔ y ⊔ ω·y`,
where `y = C(x)` is a minimal prime under `C(v)` which is neither under `v` nor above `C(v)`:

* step A, `v → v ⊔ y`, satisfies the hypotheses of the injection lemma with the term `x`
  (by `Tm.fe_dT_cone_self`);
* step B, `v ⊔ y → v ⊔ y ⊔ ω·y`, satisfies them with the term `v`.

By `Tm.hasChain_step`, part (a) of the problem holds for every `N` from `lam (ω·C(v))` to
`lam (ω·C(v⁺)) - 1`, where `v⁺` is the next stage. At stage `k` the number `lam` is at least
`k + 4`, and for the first stage `v = ω·pt` it is at most `4`. Hence part (a) holds for every
`N ≥ 4` (`Tm.hasChain_of_four_le`).
-/

namespace Funktor.Open.P58

namespace Tm

/-- The choice of the next cone: a minimal prime under `C(v)` which is neither under `v` nor
above `C(v)` is a cone `C(x₀)` whose proper part lies under `v`. -/
theorem exists_min_cone {v xw : Tm} (hn : fe (om pt) v = true)
    (hω : fo v v = true) (hw : Wit v xw) :
    ∃ x₀ : Tm, normal x₀ = true ∧ Wit v x₀ ∧ fe (dT (cone x₀)) v = true ∧
      fe (cone v) (cone x₀) = false := by
  have hv : v.nonempty = true := nonempty_of_fe hn rfl
  obtain ⟨cands, hcands⟩ : ∃ l : List Tm, l = (primesBelow (cone v)).filter
      fun g ↦ fe g (cone v) && (!fe g v && !fe (cone v) g) := ⟨_, rfl⟩
  have hmem : ∀ g : Tm, g ∈ cands ↔ g ∈ primesBelow (cone v) ∧ fe g (cone v) = true ∧
      fe g v = false ∧ fe (cone v) g = false := by
    intro g
    rw [hcands]
    simp [List.mem_filter]
  -- the list of candidates is not empty
  have hne : cands ≠ [] := by
    obtain ⟨g₀, hg₀, he⟩ := primesBelow_complete (cone v) (cone xw) rfl (fe_cone_of_fe hw.h1)
    have : g₀ ∈ cands := by
      refine (hmem g₀).mpr ⟨hg₀, fe_trans he.2 (fe_cone_of_fe hw.h1), ?_, ?_⟩
      · by_contra hc
        have := fe_trans he.1 (by simpa using hc : fe g₀ v = true)
        rw [hw.h3] at this
        exact absurd this (by simp)
      · by_contra hc
        have := fe_trans (by simpa using hc : fe (cone v) g₀ = true) he.2
        rw [(hw.cone_v_not_le hv).1] at this
        exact absurd this (by simp)
    intro h
    rw [h] at this
    exact absurd this List.not_mem_nil
  obtain ⟨y, hy, hmin⟩ := exists_minimal cands hne
  obtain ⟨hyb, hyP, hyv, hcy⟩ := (hmem y).mp hy
  obtain ⟨hyp, hyn⟩ := primesBelow_prime_normal _ y hyb
  have hdy : fe (dT y) v = true := by
    refine fe_trans (eqv_sumL_pr (dT y)).1 (fe_sumL fun p hp ↦ ?_)
    have hpp := primeAtom_of_mem_pr _ p hp
    have hpy : fe p y = true := fe_trans (fe_of_mem_pr hp) (fe_dT_le y)
    obtain ⟨g', hg', he⟩ := primesBelow_complete (cone v) p hpp (fe_trans hpy hyP)
    by_contra hcon
    have hg'c : g' ∈ cands := by
      refine (hmem g').mpr ⟨hg', fe_trans he.2 (fe_trans hpy hyP), ?_, ?_⟩
      · by_contra hc
        exact hcon (fe_trans he.1 (by simpa using hc : fe g' v = true))
      · by_contra hc
        have := fe_trans (fe_trans (by simpa using hc : fe (cone v) g' = true) he.2) hpy
        rw [hcy] at this
        exact absurd this (by simp)
    have hyd : fe y (dT y) = true :=
      fe_trans (fe_trans (hmin g' hg'c (fe_trans he.2 hpy)) he.2) (fe_of_mem_pr hp)
    rw [fe_dT_self hyn hyp] at hyd
    exact absurd hyd (by simp)
  rcases primeAtom_cases hyp with rfl | rfl | ⟨x₀, rfl⟩ | ⟨b, rfl⟩
  · rw [fe_pt, hv] at hyv
    exact absurd hyv (by simp)
  · rw [hn] at hyv
    exact absurd hyv (by simp)
  · refine ⟨x₀, hyn, ⟨fe_of_cone_cone hyP hyv, ?_, hyv⟩, hdy, hcy⟩
    by_contra hc
    rw [fe_cone_of_fe (by simpa using hc : fe v x₀ = true)] at hcy
    exact absurd hcy (by simp)
  · rw [fe_om, fo_cone_cone] at hyP
    rw [fe_om, fo_of_fe_of_fo hyP hω] at hyv
    exact absurd hyv (by simp)

/-- A stage of the chain of ideals. -/
structure Stage (v : Tm) (k : ℕ) : Prop where
  nv : normal v = true
  hn : fe (om pt) v = true
  hω : fo v v = true
  wit : ∃ x, Wit v x
  hK : ∃ K : List Tm, k + 2 ≤ K.length ∧ (K.Pairwise fun a b ↦ ¬Eqv a b) ∧ ∀ g ∈ K, IsK v g

theorem Stage.lam_ge {v : Tm} {k : ℕ} (h : Stage v k) : k + 4 ≤ lam (om (cone v)) := by
  obtain ⟨K, hl, hp, hK⟩ := h.hK
  have := lam_ge_of_K (nonempty_of_normal h.nv) hp hK
  omega

/-- The first stage: `v = ω·pt`. -/
theorem stage_zero : Stage (om pt) 0 where
  nv := rfl
  hn := by decide
  hω := by decide
  wit := ⟨pt, by decide, by decide, by decide⟩
  hK := ⟨[cone pt, cone (om pt)], le_rfl,
    List.pairwise_pair.mpr fun h ↦ absurd h.2 (by decide), fun g hg ↦ by
      rcases List.mem_pair.mp hg with rfl | rfl
      · exact ⟨⟨_, rfl⟩, by decide, by decide⟩
      · exact ⟨⟨_, rfl⟩, by decide, by decide⟩⟩

/-- **One round of the chain of ideals.** -/
theorem Stage.round {v : Tm} {k : ℕ} (h : Stage v k) :
    ∃ v' : Tm, Stage v' (k + 1) ∧
      ∀ N : ℕ, lam (om (cone v)) ≤ N → N < lam (om (cone v')) → HasChain N := by
  obtain ⟨xw, hw⟩ := h.wit
  have hv := nonempty_of_normal h.nv
  obtain ⟨x₀, hx₀n, hx₀, hdy, hcy⟩ := exists_min_cone h.hn h.hω hw
  have hx₀ne := nonempty_of_normal hx₀n
  have hyv : fe (cone x₀) v = false := hx₀.h3
  -- step A: `vA ≡ v ⊔ y`, `y = C(x₀)`
  obtain ⟨vA, nA, hA1, hA2⟩ := exists_normal (t := sum v (cone x₀)) (by simp [nonempty])
  have hvA : fe v vA = true := fe_trans (fe_sum_left _ _) hA1
  have hyA : fe (cone x₀) vA = true := fe_trans (fe_sum_right _ _) hA1
  have hSA : SHyp v (cone x₀) vA x₀ :=
    ⟨h.hn, rfl, hyv, hdy, hA2, hA1, hx₀.h1, hx₀.h2, hx₀.h3, fe_dT_cone_self hx₀n⟩
  -- step B: `v' ≡ vA ⊔ ω·y`
  obtain ⟨v', n', hB1, hB2⟩ := exists_normal (t := sum vA (om (cone x₀))) (by simp [nonempty])
  have hAv' : fe vA v' = true := fe_trans (fe_sum_left _ _) hB1
  have hoy' : fe (om (cone x₀)) v' = true := fe_trans (fe_sum_right _ _) hB1
  have hoyA : fe (om (cone x₀)) vA = false := by
    by_contra hc
    have := fe_trans (by simpa using hc : fe (om (cone x₀)) vA = true) hA2
    rw [fe_prime_sum (p := om (cone x₀)) rfl, Bool.or_eq_true] at this
    rcases this with h' | h'
    · have := fe_trans (fe_self_om (cone x₀)) h'
      rw [hyv] at this
      exact absurd this (by simp)
    · rw [fe_om, fo_cone_cone, fe_cone_self hx₀ne] at h'
      exact absurd h' (by simp)
  have hAv : fe vA v = false := by
    by_contra hc
    have := fe_trans hyA (by simpa using hc : fe vA v = true)
    rw [hyv] at this
    exact absurd this (by simp)
  have hcvA : fe (cone v) vA = false := by
    by_contra hc
    have := fe_trans (by simpa using hc : fe (cone v) vA = true) hA2
    rw [fe_cone_sum, fe_cone_self hv, hcy] at this
    exact absurd this (by simp)
  have hwA : Wit vA v := ⟨hvA, hAv, hcvA⟩
  have h0 : fe (cone x₀) (dT (om (cone x₀))) = true := by
    change fe (cone x₀) (sum (sum (cone x₀) (sumL ((D (cone x₀)).map om))) zero) = true
    exact fe_trans (fe_sum_left _ _) (fe_sum_left _ _)
  have hdB : fe (dT (om (cone x₀))) vA = true := by
    change fe (sum (sum (cone x₀) (sumL ((D (cone x₀)).map om))) zero) vA = true
    rw [fe_sum, fe_sum, hyA, fe_zero, Bool.and_true, Bool.true_and]
    refine fe_sumL fun t ht ↦ ?_
    obtain ⟨d, hd, rfl⟩ := List.mem_map.mp ht
    rw [fe_om]
    exact fo_trans (fo_of_fe_of_fo (fe_trans (fe_mem_sumL hd) hdy) h.hω) hvA
  have hSB : SHyp vA (om (cone x₀)) v' v := by
    refine ⟨fe_trans h.hn hvA, rfl, hoyA, hdB, hB2, hB1, hvA, hAv, hcvA, ?_⟩
    by_contra hc
    have := fe_trans h0 (by simpa using hc : fe (dT (om (cone x₀))) v = true)
    rw [hyv] at this
    exact absurd this (by simp)
  -- the new stage
  have hv'A : fe v' vA = false := by
    by_contra hc
    have := fe_trans hoy' (by simpa using hc : fe v' vA = true)
    rw [hoyA] at this
    exact absurd this (by simp)
  have hAx₀ : fe vA x₀ = false := by
    by_contra hc
    have := fe_trans hyA (by simpa using hc : fe vA x₀ = true)
    rw [fe_cone_self hx₀ne] at this
    exact absurd this (by simp)
  have hcAv' : fe (cone vA) v' = false := by
    by_contra hc
    have := fe_trans (by simpa using hc : fe (cone vA) v' = true) hB2
    rw [fe_cone_sum, fe_cone_self (nonempty_of_normal nA), fe_cone_om,
      cone_not_le_cone hAx₀] at this
    exact absurd this (by simp)
  have hv'v : fe v' v = false := by
    by_contra hc
    have := fe_trans hAv' (by simpa using hc : fe v' v = true)
    rw [hAv] at this
    exact absurd this (by simp)
  have hω' : fo v' v' = true := by
    have hoy : fo (cone x₀) v' = true := by
      rw [← fe_om]
      exact hoy'
    refine fo_of_fe_of_fo hB2 ?_
    rw [fo_sum, fo_om, hoy, Bool.and_true]
    refine fo_of_fe_of_fo hA2 ?_
    rw [fo_sum, hoy, Bool.and_true]
    exact fo_trans h.hω (fe_trans hvA hAv')
  refine ⟨v', ⟨n', fe_trans h.hn (fe_trans hvA hAv'), hω', ⟨vA, hAv', hv'A, hcAv'⟩, ?_⟩, ?_⟩
  · -- the cones under `C(v')` which are not under `v'`
    obtain ⟨K, hlen, hp, hK⟩ := h.hK
    have hrem : (K.filter fun g ↦ fe g (cone x₀)).length ≤ [cone x₀].length :=
      length_le_of_eqv (hp.filter _) fun g hg ↦ by
        obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
        obtain ⟨⟨a, rfl⟩, -, h3⟩ := hK g hg1
        refine ⟨cone x₀, List.mem_singleton.mpr rfl, hg2, ?_⟩
        by_contra hc
        have := fe_trans (fe_dT_of_lt (a := cone a) rfl rfl hg2 (by simpa using hc)) hdy
        rw [h3] at this
        exact absurd this (by simp)
    have hsum := length_filter_add (fun g ↦ fe g (cone x₀)) K
    have hrem' : (K.filter fun g ↦ fe g (cone x₀)).length ≤ 1 := hrem
    refine ⟨cone v' :: cone vA :: K.filter fun g ↦ !fe g (cone x₀),
      by simp only [List.length_cons]; omega, ?_, fun g hg ↦ ?_⟩
    · refine List.pairwise_cons.mpr ⟨fun g hg he ↦ ?_,
        List.pairwise_cons.mpr ⟨fun g hg he ↦ ?_, hp.filter _⟩⟩
      · rcases List.mem_cons.mp hg with rfl | hg
        · have := he.1
          rw [cone_not_le_cone hv'A] at this
          exact absurd this (by simp)
        · have := fe_trans he.1 (hK g (List.mem_filter.mp hg).1).2.1
          rw [cone_not_le_cone hv'v] at this
          exact absurd this (by simp)
      · have := fe_trans he.1 (hK g (List.mem_filter.mp hg).1).2.1
        rw [cone_not_le_cone hAv] at this
        exact absurd this (by simp)
    · rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨⟨_, rfl⟩, fe_refl _, fe_cone_self (nonempty_of_normal n')⟩
      rcases List.mem_cons.mp hg with rfl | hg
      · exact ⟨⟨_, rfl⟩, fe_cone_of_fe hAv', hcAv'⟩
      · obtain ⟨hg1, hg2⟩ := List.mem_filter.mp hg
        obtain ⟨⟨a, rfl⟩, h2, h3⟩ := hK g hg1
        have hg2' : fe (cone a) (cone x₀) = false := by simpa using hg2
        refine ⟨⟨a, rfl⟩, fe_trans h2 (fe_cone_of_fe (fe_trans hvA hAv')), ?_⟩
        by_contra hc
        have := fe_trans (by simpa using hc : fe (cone a) v' = true) hB2
        rw [fe_cone_sum, fe_cone_om, hg2', Bool.or_false] at this
        have := fe_trans this hA2
        rw [fe_cone_sum, h3, hg2'] at this
        exact absurd this (by simp)
  · intro N hN1 hN2
    by_cases hN : N < lam (om (cone vA))
    · exact hasChain_step h.nv hw hSA hN1 hN
    · exact hasChain_step nA hwA hSB (by omega) hN2

/-- The shape of a prime between `ω·C(v)` and `C(ω·C(v))`. -/
theorem top_cases {v g : Tm} (hv : v.nonempty = true) (hp : primeAtom g = true)
    (h1 : fe (om (cone v)) g = true) (h2 : fe g (cone (om (cone v))) = true) :
    (∃ t, g = om (cone t) ∧ Eqv (cone t) (cone v)) ∨
      ∃ t, g = cone t ∧ fe (cone v) t = true ∧ fe t (om (cone v)) = true := by
  rcases primeAtom_cases hp with rfl | rfl | ⟨t, rfl⟩ | ⟨t, rfl⟩
  · rw [fe_om, fo_cone_pt] at h1
    exact absurd h1 (by simp)
  · rw [fe_om, fo_cone_om, fe_cone_pt, hv] at h1
    exact absurd h1 (by simp)
  · rw [fe_om, fo_cone_cone] at h1
    refine Or.inr ⟨t, rfl, h1, ?_⟩
    rw [fe_cone_cone, Bool.or_eq_true] at h2
    rcases h2 with h2 | h2
    · rw [fe_cone_om] at h2
      have := fe_trans h2 h1
      rw [fe_cone_self (nonempty_of_fe h1 rfl)] at this
      exact absurd this (by simp)
    · exact h2
  · rw [fe_om, fo_cone_om] at h1
    rw [fe_om, fo_cone_cone, fe_cone_om] at h2
    exact Or.inl ⟨t, rfl, h2, h1⟩

/-- Representatives of the primes under `ω·C(ω·pt)`. -/
def low6 : List Tm := [pt, om pt, cone pt, om (cone pt), cone (om pt), om (cone (om pt))]

/-- Representatives of the cones between `ω·C(ω·pt)` and the cone over it. -/
def top3 : List Tm :=
  [cone (cone (om pt)), cone (sum (cone (om pt)) (om (cone pt))), cone (om (cone (om pt)))]

theorem low6_complete : ((primesBelow (om (cone (om pt)))).all fun g ↦
    low6.any fun q ↦ eqvB g q) = true := by
  decide

theorem top3_complete : (low6.sublists.all fun s ↦
    !fe (cone (om pt)) (sumL s) || top3.any fun e ↦ eqvB (cone (sumL s)) e) = true := by
  decide

/-- For the first stage the number of primes between `z` and `C(z)` is at most `4`. -/
theorem lam_zero_le : lam (om (cone (om pt))) ≤ 4 := by
  refine lam_le (l := om (cone (om pt)) :: top3) fun g hg h1 h2 ↦ ?_
  rcases top_cases (v := om pt) rfl hg h1 h2 with ⟨t, rfl, he⟩ | ⟨t, rfl, hc, hz⟩
  · refine ⟨_, List.mem_cons_self, ?_, ?_⟩
    · rw [fe_om, fo_cone_om]
      exact he.1
    · rw [fe_om, fo_cone_om]
      exact he.2
  · -- `t` is equivalent to the sum of the members of `low6` under `t`
    have h3 : fe t (sumL (low6.filter fun q ↦ fe q t)) = true := by
      refine fe_trans (eqv_sumL_pr t).1 (fe_sumL fun p hp ↦ ?_)
      obtain ⟨g', hg', he⟩ := primesBelow_complete _ p (primeAtom_of_mem_pr t p hp)
        (fe_trans (fe_of_mem_pr hp) hz)
      obtain ⟨q, hq, hgq⟩ := List.any_eq_true.mp (List.all_eq_true.mp low6_complete g' hg')
      have he' := he.trans (eqvB_iff.mp hgq)
      exact fe_trans he'.1 (fe_mem_sumL
        (List.mem_filter.mpr ⟨hq, fe_trans he'.2 (fe_of_mem_pr hp)⟩))
    have h4 : fe (sumL (low6.filter fun q ↦ fe q t)) t = true :=
      fe_sumL fun q hq ↦ (List.mem_filter.mp hq).2
    have h5 := List.all_eq_true.mp top3_complete (low6.filter fun q ↦ fe q t)
      (List.mem_sublists.mpr List.filter_sublist)
    rw [fe_trans hc h3, Bool.not_true, Bool.false_or] at h5
    obtain ⟨e, he, hee⟩ := List.any_eq_true.mp h5
    exact ⟨e, List.mem_cons_of_mem _ he, (Eqv.cone ⟨h3, h4⟩).trans (eqvB_iff.mp hee)⟩

/-- **Part (a) of Problem 58 for every `N ≥ 4`.** -/
theorem hasChain_of_four_le (N : ℕ) (hN : 4 ≤ N) : HasChain N := by
  have aux : ∀ k : ℕ, ∃ v : Tm, Stage v k ∧
      ∀ N : ℕ, 4 ≤ N → N < lam (om (cone v)) → HasChain N := by
    intro k
    induction k with
    | zero =>
      refine ⟨om pt, stage_zero, fun N h4 hN ↦ ?_⟩
      have := lam_zero_le
      omega
    | succ k ih =>
      obtain ⟨v, hs, hcov⟩ := ih
      obtain ⟨v', hs', hstep⟩ := hs.round
      refine ⟨v', hs', fun N h4 hN ↦ ?_⟩
      by_cases h : N < lam (om (cone v))
      · exact hcov N h4 h
      · exact hstep N (by omega) hN
  obtain ⟨v, hs, hcov⟩ := aux N
  have := hs.lam_ge
  exact hcov N hN (by omega)

end Tm

end Funktor.Open.P58
