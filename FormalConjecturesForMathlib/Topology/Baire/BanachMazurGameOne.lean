/-
Copyright 2026 The Formal Conjectures Authors.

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
module

public import Mathlib.Analysis.SpecificLimits.Basic
public import Mathlib.Topology.MetricSpace.Bounded
public import FormalConjecturesForMathlib.Topology.Baire.BanachMazurGame

/-!
# The Banach–Mazur game: player I

In the Banach–Mazur game with target `A ⊆ X` (`BanachMazur`), player II wins if the intersection of
the moves lies inside `A`, so player I wins if it meets `Aᶜ`. We encode a strategy of player I as a
function `τ` from the list of II's moves so far to I's next move (`τ []` is the first move) and
prove the analogue of Oxtoby's theorem for player I on complete metric spaces: player I has a
winning strategy iff `A` is meagre in some nonempty open set.

Some hypothesis on `X` is needed in both directions. On a two-point space with the indiscrete
topology and `A` a point, the only move is the whole space, so player I always wins, while `A` is
not meagre in any nonempty open set. On `ℚ` with `A = univ`, `A` is meagre in every open set, while
player I never wins. The hard direction only uses a metric (II's moves can be shrunk to small balls,
so the intersection has at most one point); the easy direction uses completeness (the
intersection is nonempty).

## Main definitions

* `BanachMazur.IsStrategyOne τ`: a nonempty open first move, and answers that are nonempty open
  subsets of II's last move;
* `BanachMazur.IsPlayOne τ v`: the moves `v` of II are legal against `τ`;
* `BanachMazur.IsWinningOne τ A`: along every play against `τ` the intersection of II's moves is
  not contained in `A`.
* `BanachMazur.shrink k W`: the part of a nonempty set `W` in a ball of radius `1 / (k + 1)`
  (used to shrink II's moves, so that the intersection of a play has at most one point).
* `BanachMazur.strategyOfOne τ`: a strategy `τ` of player I read as a strategy of player II, by
  passing II's moves to `τ` shrunk with `BanachMazur.shrinkMove`.

## Main results

* `BanachMazur.isMeagre_inter_of_isWinningOne`: in a metric space, a winning strategy of I has
  `A` meagre in its first move;
* `BanachMazur.exists_isWinningOne_iff_exists_isMeagre_inter`: in a complete metric space, player
  I has a winning strategy iff `A` is meagre in some nonempty open set.

The easy direction (`BanachMazur.exists_isWinningOne_of_isMeagre_inter`) uses three auxiliary
results:

* `IsOpen.exists_closedBall_subset_sdiff`: a nonempty open set minus a closed nowhere dense set
  contains a closed ball of arbitrarily small positive radius;
* `Metric.nonempty_iInter_closedBall_of_tendsto`: in a complete space, nested closed balls with
  radii tending to zero have nonempty intersection;
* `BanachMazur.exists_isStrategyOne_forall_isPlayOne_succ_subset`: a rule choosing a nonempty open
  subset of II's last move, depending only on the round, is a strategy of player I.

## References

* J. C. Oxtoby, *The Banach–Mazur game and Banach category theorem*, Contributions to the Theory
  of Games III, Ann. of Math. Stud. 39 (1957), 159–163.
-/

@[expose] public section

open Set Metric Filter Topology

section Balls

variable {X : Type*} [PseudoMetricSpace X]

/-- A nonempty open set `V` in a pseudometric space, minus a closed nowhere dense set `F`, contains
a closed ball of positive radius at most any given `δ > 0`. -/
theorem IsOpen.exists_closedBall_subset_sdiff {V F : Set X} (hV : IsOpen V) (hVne : V.Nonempty)
    (hF : IsClosed F) (hFn : IsNowhereDense F) {δ : ℝ} (hδ : 0 < δ) :
    ∃ c ρ, 0 < ρ ∧ ρ ≤ δ ∧ closedBall c ρ ⊆ V \ F := by
  obtain ⟨c, hc⟩ : (V \ F).Nonempty := by
    by_contra h
    rw [not_nonempty_iff_eq_empty, sdiff_eq_empty] at h
    have := interior_maximal h hV
    rw [hF.isNowhereDense_iff.1 hFn] at this
    exact hVne.ne_empty (subset_empty_iff.1 this)
  obtain ⟨ε, hε, hεV⟩ := Metric.isOpen_iff.1 (hV.sdiff hF) c hc
  exact ⟨c, min (ε / 2) δ, lt_min (by positivity) hδ, min_le_right _ _,
    (closedBall_subset_ball ((min_le_left _ _).trans_lt (by linarith))).trans hεV⟩

/-- In a complete pseudometric space, a decreasing sequence of closed balls whose radii tend to
zero has nonempty intersection. -/
theorem Metric.nonempty_iInter_closedBall_of_tendsto [CompleteSpace X] {c : ℕ → X} {r : ℕ → ℝ}
    (hr : ∀ n, 0 ≤ r n) (hlim : Tendsto r atTop (𝓝 0))
    (hsub : ∀ n, closedBall (c (n + 1)) (r (n + 1)) ⊆ closedBall (c n) (r n)) :
    (⋂ n, closedBall (c n) (r n)).Nonempty := by
  have hanti : Antitone fun n ↦ closedBall (c n) (r n) := antitone_nat_of_succ_le hsub
  refine nonempty_iInter_of_nonempty_biInter (fun n ↦ isClosed_closedBall)
    (fun n ↦ isBounded_closedBall)
    (fun N ↦ ⟨c N, mem_iInter₂.2 fun n hn ↦ hanti hn (mem_closedBall_self (hr N))⟩) ?_
  refine squeeze_zero (fun n ↦ diam_nonneg) (fun n ↦ diam_closedBall (hr n)) ?_
  simpa using hlim.const_mul 2

end Balls

namespace BanachMazur

variable {X : Type*}

/-- Applying `f k` to the `k`-th move commutes with taking histories. -/
theorem history_mapIdx (f : ℕ → Set X → Set X) (u : ℕ → Set X) (n : ℕ) :
    (history u n).mapIdx f = history (fun k ↦ f k (u k)) n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [history_succ, ih]

/-- The first move of a play heads every nonempty history. -/
theorem head?_history_succ (u : ℕ → Set X) (n : ℕ) : (history u (n + 1)).head? = some (u 0) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [history_succ, List.head?_append, ih]; rfl

section Topological

variable [TopologicalSpace X]

/-- A strategy of player I: a nonempty open first move `τ []`, and to every nonempty open last
move of player II a nonempty open subset of it. -/
def IsStrategyOne (τ : List (Set X) → Set X) : Prop :=
  IsOpen (τ []) ∧ (τ []).Nonempty ∧ IsStrategy τ

/-- The moves `v` of player II are legal against the strategy `τ` of player I: each `v n` is a
nonempty open subset of the previous move `τ (history v n)` of I. -/
def IsPlayOne (τ : List (Set X) → Set X) (v : ℕ → Set X) : Prop :=
  ∀ n, IsOpen (v n) ∧ (v n).Nonempty ∧ v n ⊆ τ (history v n)

/-- The strategy `τ` of player I wins the game with target `A` (II's target): along every legal
play the intersection of II's moves is not contained in `A`. -/
def IsWinningOne (τ : List (Set X) → Set X) (A : Set X) : Prop :=
  ∀ v, IsPlayOne τ v → ¬ ⋂ n, v n ⊆ A

/-- A rule `g` sending the round `n` and a nonempty open set `V` to a nonempty open subset
`g n V ⊆ V`, together with a nonempty open first move `U`, gives a strategy `τ` of player I with
`τ [] = U` along whose plays `v` every move `v (n + 1)` of II lies in `g n (v n)`. -/
theorem exists_isStrategyOne_forall_isPlayOne_succ_subset {U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (g : ℕ → Set X → Set X)
    (hg : ∀ n V, IsOpen V → V.Nonempty → IsOpen (g n V) ∧ (g n V).Nonempty ∧ g n V ⊆ V) :
    ∃ τ, IsStrategyOne τ ∧ τ [] = U ∧ ∀ v, IsPlayOne τ v → ∀ n, v (n + 1) ⊆ g n (v n) := by
  classical
  let τ : List (Set X) → Set X := fun l ↦
    if l = [] then U else g (l.length - 1) (l.getLastD univ)
  have hτl : ∀ l V, τ (l ++ [V]) = g l.length V := fun l V ↦ by simp [τ]
  refine ⟨τ, ⟨by simpa [τ] using hU, by simpa [τ] using hUne, fun l V hV hVne ↦ ?_⟩,
    by simp [τ], fun v hv n ↦ ?_⟩
  · rw [hτl]
    exact hg _ _ hV hVne
  · have := (hv (n + 1)).2.2
    rwa [history_succ, hτl, length_history] at this

end Topological

section Metric

variable [MetricSpace X]

open scoped Classical in
/-- The part of a nonempty set `W` in the ball of radius `1 / (k + 1)` around a chosen point of
`W`; `W` itself if `W` is empty. -/
noncomputable def shrink (k : ℕ) (W : Set X) : Set X :=
  if h : W.Nonempty then W ∩ ball h.some (1 / ((k : ℝ) + 1)) else W

theorem shrink_subset (k : ℕ) (W : Set X) : shrink k W ⊆ W := by
  unfold shrink
  split_ifs
  exacts [inter_subset_left, subset_rfl]

theorem isOpen_shrink {W : Set X} (hW : IsOpen W) (k : ℕ) : IsOpen (shrink k W) := by
  unfold shrink
  split_ifs
  exacts [hW.inter isOpen_ball, hW]

theorem nonempty_shrink {W : Set X} (h : W.Nonempty) (k : ℕ) : (shrink k W).Nonempty := by
  simp only [shrink, dif_pos h]
  exact ⟨h.some, h.some_mem, mem_ball_self (by positivity)⟩

theorem dist_lt_of_mem_shrink {k : ℕ} {W : Set X} {x y : X} (hx : x ∈ shrink k W)
    (hy : y ∈ shrink k W) : dist x y < 2 / ((k : ℝ) + 1) := by
  by_cases h : W.Nonempty
  · simp only [shrink, dif_pos h] at hx hy
    have h2 : 2 / ((k : ℝ) + 1) = 1 / ((k : ℝ) + 1) + 1 / ((k : ℝ) + 1) := by ring
    linarith [mem_ball.1 hx.2, mem_ball.1 hy.2, dist_triangle_right x y h.some]
  · simp only [shrink, dif_neg h] at hx
    exact absurd ⟨x, hx⟩ h

/-- Two points lying in `shrink k (W k)` for every `k` coincide. -/
theorem eq_of_forall_mem_shrink {W : ℕ → Set X} {x y : X} (hx : ∀ k, x ∈ shrink k (W k))
    (hy : ∀ k, y ∈ shrink k (W k)) : x = y := by
  refine eq_of_forall_dist_le fun ε hε ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (2 / ε)
  have hk1 : (0 : ℝ) < (k : ℝ) + 1 := by positivity
  have : 2 / ((k : ℝ) + 1) < ε := by
    rw [div_lt_iff₀ hk1]
    rw [div_lt_iff₀ hε] at hk
    nlinarith
  linarith [dist_lt_of_mem_shrink (hx k) (hy k)]

/-- How II's `k`-th move `W` is passed to the strategy of I in `strategyOfOne`: shrunk to a small
ball, and at the first move also cut down to `U₀`. -/
noncomputable def shrinkMove (U₀ : Set X) (k : ℕ) (W : Set X) : Set X :=
  shrink k (if k = 0 then W ∩ U₀ else W)

theorem shrinkMove_zero (U₀ W : Set X) : shrinkMove U₀ 0 W = shrink 0 (W ∩ U₀) := by
  simp [shrinkMove]

theorem shrinkMove_succ (U₀ W : Set X) (k : ℕ) : shrinkMove U₀ (k + 1) W = shrink (k + 1) W := by
  simp [shrinkMove]

theorem shrinkMove_subset (U₀ W : Set X) (k : ℕ) : shrinkMove U₀ k W ⊆ W :=
  (shrink_subset _ _).trans (by split_ifs; exacts [inter_subset_left, subset_rfl])

open scoped Classical in
/-- A strategy `τ` of player I read as a strategy of player II: if I's first move meets `τ []`,
answer as `τ` does to I's moves shrunk by `shrinkMove (τ [])`; otherwise repeat I's last move. -/
noncomputable def strategyOfOne (τ : List (Set X) → Set X) (l : List (Set X)) : Set X :=
  if (l.headD ∅ ∩ τ []).Nonempty then τ (l.mapIdx (shrinkMove (τ []))) else l.getLastD univ

variable {τ : List (Set X) → Set X}

theorem isStrategy_strategyOfOne (hτ : IsStrategyOne τ) : IsStrategy (strategyOfOne τ) := by
  intro l W hW hWne
  by_cases hh : ((l ++ [W]).headD ∅ ∩ τ []).Nonempty
  · simp only [strategyOfOne, if_pos hh, List.mapIdx_concat]
    have hg : IsOpen (shrinkMove (τ []) l.length W) ∧
        (shrinkMove (τ []) l.length W).Nonempty := by
      rcases l with _ | ⟨a, l⟩
      · simp only [List.nil_append, List.headD_cons] at hh
        simp only [List.length_nil, shrinkMove_zero]
        exact ⟨isOpen_shrink (hW.inter hτ.1) _, nonempty_shrink hh _⟩
      · simp only [List.length_cons, shrinkMove_succ]
        exact ⟨isOpen_shrink hW _, nonempty_shrink hWne _⟩
    obtain ⟨h1, h2, h3⟩ := hτ.2.2 _ _ hg.1 hg.2
    exact ⟨h1, h2, h3.trans (shrinkMove_subset _ _ _)⟩
  · simp only [strategyOfOne, if_neg hh, List.getLastD_concat]
    exact ⟨hW, hWne, subset_rfl⟩

/-- Along a play whose first move meets `τ []`, `strategyOfOne τ` answers as `τ` does to the
shrunk moves. -/
theorem strategyOfOne_history_succ {u : ℕ → Set X} (hh : (u 0 ∩ τ []).Nonempty) (n : ℕ) :
    strategyOfOne τ (history u (n + 1)) =
      τ (history (fun k ↦ shrinkMove (τ []) k (u k)) (n + 1)) := by
  have : ((history u (n + 1)).headD ∅ ∩ τ []).Nonempty := by
    rw [List.headD_eq_head?_getD, head?_history_succ]
    exact hh
  simp only [strategyOfOne, if_pos this, history_mapIdx]

/-- The shrunk moves of a play against `strategyOfOne τ` whose first move meets `τ []` form a
play against `τ`. -/
theorem isPlayOne_shrinkMove (hτ : IsStrategyOne τ) {u : ℕ → Set X}
    (hu : IsPlay (strategyOfOne τ) u) (hh : (u 0 ∩ τ []).Nonempty) :
    IsPlayOne τ fun k ↦ shrinkMove (τ []) k (u k) := by
  rintro (_ | n)
  · simp only [shrinkMove_zero, history_zero]
    exact ⟨isOpen_shrink ((hu 0).1.inter hτ.1) _, nonempty_shrink hh _,
      (shrink_subset _ _).trans inter_subset_right⟩
  · simp only [shrinkMove_succ]
    refine ⟨isOpen_shrink (hu _).1 _, nonempty_shrink (hu _).2.1 _, (shrink_subset _ _).trans ?_⟩
    rw [← strategyOfOne_history_succ hh]
    exact (hu n).2.2

/-- A winning strategy `τ` of player I for II's target `A` gives the winning strategy
`strategyOfOne τ` of player II for the target `Aᶜ ∪ (τ [])ᶜ`: by the shrinking, the intersection
of the moves along a play has at most one point. -/
theorem isWinning_strategyOfOne {A : Set X} (hτ : IsStrategyOne τ) (hwin : IsWinningOne τ A) :
    IsWinning (strategyOfOne τ) (Aᶜ ∪ (τ [])ᶜ) := by
  intro u hu x hx
  have hx' := mem_iInter.1 hx
  by_cases hh : (u 0 ∩ τ []).Nonempty
  · have hplay := isPlayOne_shrinkMove hτ hu hh
    obtain ⟨y, hy⟩ := not_subset.1 (hwin _ hplay)
    have hxk (k : ℕ) : x ∈ shrinkMove (τ []) k (u k) := by
      have := hx' k
      rw [strategyOfOne_history_succ hh, history_succ] at this
      exact (hτ.2.2 _ _ (hplay k).1 (hplay k).2.1).2.2 this
    exact Or.inl (eq_of_forall_mem_shrink (mem_iInter.1 hy.1) hxk ▸ hy.2)
  · refine Or.inr fun hxU ↦ hh ⟨x, ?_, hxU⟩
    have h0 : strategyOfOne τ (history u 1) = u 0 := by
      simp only [strategyOfOne]
      split_ifs with h
      · exact absurd h hh
      · rfl
    exact h0 ▸ hx' 0

/-- The Banach–Mazur game for player I, hard direction: if player I has a winning strategy in a
metric space, then `A` is meagre in the first move of I. Player II's moves are shrunk to small
balls, so that the strategy of I becomes a strategy of player II with target `Aᶜ ∪ (τ [])ᶜ`
(`isWinning_strategyOfOne`). -/
theorem isMeagre_inter_of_isWinningOne {A : Set X} (hτ : IsStrategyOne τ)
    (hwin : IsWinningOne τ A) : IsMeagre (τ [] ∩ A) := by
  refine (isMeagre_compl_of_isWinning (isStrategy_strategyOfOne hτ)
    (isWinning_strategyOfOne hτ hwin)).mono fun x hx ↦ ?_
  simp only [compl_union, compl_compl, mem_inter_iff]
  exact ⟨hx.2, hx.1⟩

/-- In a complete metric space, if `A` is meagre in a nonempty open set `U`, player I wins: it
starts with `U` and then answers with small open balls whose closed balls lie in II's last move
minus the `n`-th closed nowhere dense set of a cover of `U ∩ A`. -/
theorem exists_isWinningOne_of_isMeagre_inter [CompleteSpace X] {A U : Set X} (hU : IsOpen U)
    (hUne : U.Nonempty) (hA : IsMeagre (U ∩ A)) : ∃ τ, IsStrategyOne τ ∧ IsWinningOne τ A := by
  have : Nonempty X := ⟨hUne.some⟩
  obtain ⟨F, hF, hAF⟩ := hA.exists_isClosed_isNowhereDense_subset_iUnion
  have key (n : ℕ) (V : Set X) (hV : IsOpen V ∧ V.Nonempty) :=
    hV.1.exists_closedBall_subset_sdiff hV.2 (hF n).1 (hF n).2 (Nat.one_div_pos_of_nat (n := n))
  choose! c ρ hρ hρle hsub using key
  -- I answers with an open ball whose closed ball lies in II's last move minus `F n`
  obtain ⟨τ, hτ, hτU, hτv⟩ := exists_isStrategyOne_forall_isPlayOne_succ_subset hU hUne
    (fun n V ↦ ball (c n V) (ρ n V)) fun n V hV hVne ↦ ⟨isOpen_ball,
      ⟨_, mem_ball_self (hρ _ _ ⟨hV, hVne⟩)⟩,
      ball_subset_closedBall.trans ((hsub _ _ ⟨hV, hVne⟩).trans sdiff_subset)⟩
  refine ⟨τ, hτ, fun v hv hvA ↦ ?_⟩
  have hvv (n : ℕ) : IsOpen (v n) ∧ (v n).Nonempty := ⟨(hv n).1, (hv n).2.1⟩
  have hsv (n : ℕ) : closedBall (c n (v n)) (ρ n (v n)) ⊆ v n \ F n := hsub _ _ (hvv n)
  -- the closed balls are nested and their radii tend to zero
  obtain ⟨y, hy⟩ := nonempty_iInter_closedBall_of_tendsto (c := fun n ↦ c n (v n))
    (fun n ↦ (hρ _ _ (hvv n)).le)
    (squeeze_zero (fun n ↦ (hρ _ _ (hvv n)).le) (fun n ↦ hρle _ _ (hvv n))
      tendsto_one_div_add_atTop_nhds_zero_nat)
    fun n ↦ ((hsv (n + 1)).trans sdiff_subset).trans ((hτv v hv n).trans ball_subset_closedBall)
  have hyv (n : ℕ) : y ∈ v n \ F n := hsv n (mem_iInter.1 hy n)
  obtain ⟨k, hk⟩ := mem_iUnion.1 (hAF ⟨hτU ▸ (hv 0).2.2 (hyv 0).1,
    hvA (mem_iInter.2 fun n ↦ (hyv n).1)⟩)
  exact (hyv k).2 hk

/-- **The Banach–Mazur game for player I** on a complete metric space (the analogue of Oxtoby's
theorem): player I has a winning strategy for II's target `A` iff `A` is meagre in some nonempty
open set. -/
theorem exists_isWinningOne_iff_exists_isMeagre_inter [CompleteSpace X] {A : Set X} :
    (∃ τ, IsStrategyOne τ ∧ IsWinningOne τ A) ↔ ∃ U, IsOpen U ∧ U.Nonempty ∧ IsMeagre (U ∩ A) :=
  ⟨fun ⟨τ, hτ, hwin⟩ ↦ ⟨τ [], hτ.1, hτ.2.1, isMeagre_inter_of_isWinningOne hτ hwin⟩,
    fun ⟨_, hU, hUne, hA⟩ ↦ exists_isWinningOne_of_isMeagre_inter hU hUne hA⟩

end Metric

end BanachMazur
