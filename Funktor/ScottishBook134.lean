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
import FormalConjectures.ScottishBook.«134»
import FormalConjecturesForMathlib.Topology.Connected.NestedCompact

/-!
# Scottish Book Problem 134: the product of two indecomposable continua

Proof of `ScottishBook134.scottish_book_134` (no: the product of two indecomposable continua need
not be indecomposable). Our own elementary argument; the 2015 commentary (W. Lewis, p. 237) uses
instead that proper subcontinua of an indecomposable continuum are nowhere dense, which is not
needed here.

* `decomposable_prod`: the product of two nondegenerate continua is decomposable. With disjoint
  nonempty open sets `U₁, W₁` in `K₁` and `U₂, W₂` in `K₂`, the complements of the boxes
  `U₁ × U₂` and `W₁ × W₂` are proper subcontinua covering the product (each is a union of
  vertical and horizontal fibres that all meet).
* The Knaster continuum `K`: the inverse limit of the tent map on `[0, 1]`, a closed subset of
  `ℕ → ℝ`. It is compact, and connected as the intersection of the decreasing compact connected
  sets `Q n` (continuous images of the cube), by `isConnected_iInter_of_antitone` from the
  library (`Topology/Connected/NestedCompact`).
* `indecomposable`: a proper closed subset `A` of `K` misses some value in every coordinate from
  some index on (`eq_univ_of_full`). If `K = A ∪ B` with `A`, `B` proper subcontinua, the
  projections of `A` and `B` to a late coordinate are intervals covering `[0, 1]`; the one
  containing `1/2` cannot contain `0` or `1`, since the tent map would send it onto `[0, 1]` in the
  previous coordinate, so the other contains `0` and `1`, hence all of `[0, 1]`.
-/

open Set Filter Topology

namespace Funktor.ScottishBook134

/-- The tent map. -/
def tent (x : ℝ) : ℝ := 1 - |2 * x - 1|

lemma continuous_tent : Continuous tent := by unfold tent; fun_prop

lemma tent_mem {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : tent x ∈ Icc (0 : ℝ) 1 := by
  unfold tent
  rcases abs_cases (2 * x - 1) with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] <;> constructor <;>
    linarith [hx.1, hx.2]

lemma tent_half {t : ℝ} (h1 : t ≤ 1 / 2) : tent t = 2 * t := by
  unfold tent
  rw [abs_of_nonpos (by linarith)]; ring

lemma tent_iterate_mem (m : ℕ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) : tent^[m] x ∈ Icc (0 : ℝ) 1 := by
  induction m with
  | zero => exact hx
  | succ m ih => rw [Function.iterate_succ_apply']; exact tent_mem ih

/-- The Knaster continuum: the inverse limit of tent maps on `[0, 1]`. -/
def KnSet : Set (ℕ → ℝ) := {x | (∀ n, x n ∈ Icc (0 : ℝ) 1) ∧ ∀ n, x n = tent (x (n + 1))}

/-- The finite stages: the first `n` relations. -/
def Q (n : ℕ) : Set (ℕ → ℝ) := {x | (∀ k, x k ∈ Icc (0 : ℝ) 1) ∧ ∀ k < n, x k = tent (x (k + 1))}

lemma Q_iterate {n : ℕ} {x : ℕ → ℝ} (hx : x ∈ Q n) : ∀ j k, k + j = n → x k = tent^[j] (x n) := by
  intro j
  induction j with
  | zero => intro k hk; simp only [add_zero] at hk; subst hk; simp
  | succ j ih =>
    intro k hk
    rw [hx.2 k (by omega), ih (k + 1) (by omega), Function.iterate_succ_apply']

lemma Q_antitone : Antitone Q := fun m n hmn x hx ↦ ⟨hx.1, fun k hk ↦ hx.2 k (by omega)⟩

lemma KnSet_eq : KnSet = ⋂ n, Q n := by
  ext x
  simp only [KnSet, Q, mem_iInter, mem_ofPred_eq]
  exact ⟨fun h n ↦ ⟨h.1, fun k _ ↦ h.2 k⟩, fun h ↦ ⟨(h 0).1, fun k ↦ (h (k + 1)).2 k (by omega)⟩⟩

lemma isClosed_Q (n : ℕ) : IsClosed (Q n) := by
  have : Q n = (⋂ k, (fun x : ℕ → ℝ ↦ x k) ⁻¹' Icc 0 1) ∩
      ⋂ k ∈ Finset.range n, {x : ℕ → ℝ | x k = tent (x (k + 1))} := by
    ext x; simp [Q]
  rw [this]
  refine (isClosed_iInter fun k ↦ isClosed_Icc.preimage (continuous_apply k)).inter
    (isClosed_biInter fun k _ ↦ isClosed_eq (continuous_apply k)
      (continuous_tent.comp (continuous_apply _)))

lemma isCompact_Q (n : ℕ) : IsCompact (Q n) :=
  (isCompact_univ_pi fun _ ↦ isCompact_Icc).of_isClosed_subset (isClosed_Q n)
    fun _ hx k _ ↦ hx.1 k

/-- `Q n` is a continuous image of the cube. -/
lemma isConnected_Q (n : ℕ) : IsConnected (Q n) := by
  set φ : (ℕ → ℝ) → (ℕ → ℝ) := fun y k ↦ if k ≤ n then tent^[n - k] (y n) else y k
  have hφ : Continuous φ := continuous_pi fun k ↦ by
    by_cases hk : k ≤ n
    · simp only [φ, hk, if_true]
      exact (continuous_tent.iterate _).comp (continuous_apply n)
    · simp only [φ, hk, if_false]; exact continuous_apply k
  have hP : IsConnected (Set.pi univ fun _ : ℕ ↦ Icc (0 : ℝ) 1) :=
    ⟨⟨fun _ ↦ 0, fun _ _ ↦ ⟨le_rfl, zero_le_one⟩⟩,
      isPreconnected_univ_pi fun _ ↦ isPreconnected_Icc⟩
  have hQ : Q n = φ '' (Set.pi univ fun _ : ℕ ↦ Icc (0 : ℝ) 1) := by
    ext x
    constructor
    · intro hx
      refine ⟨x, fun k _ ↦ hx.1 k, funext fun k ↦ ?_⟩
      by_cases hk : k ≤ n
      · simp only [φ, hk, if_true]
        exact (Q_iterate hx (n - k) k (by omega)).symm
      · simp only [φ, hk, if_false]
    · rintro ⟨y, hy, rfl⟩
      refine ⟨fun k ↦ ?_, fun k hk ↦ ?_⟩
      · by_cases hk : k ≤ n
        · simp only [φ, hk, if_true]; exact tent_iterate_mem _ (hy n (mem_univ _))
        · simp only [φ, hk, if_false]; exact hy k (mem_univ _)
      · simp only [φ, show k ≤ n by omega, show k + 1 ≤ n by omega, if_true]
        rw [show n - k = (n - (k + 1)) + 1 by omega, Function.iterate_succ_apply']
  rw [hQ]
  exact hP.image φ hφ.continuousOn

lemma isCompact_KnSet : IsCompact KnSet := by
  rw [KnSet_eq]; exact (isCompact_Q 0).of_isClosed_subset (isClosed_iInter fun n ↦ isClosed_Q n)
    (iInter_subset _ 0)

lemma isConnected_KnSet : IsConnected KnSet := by
  rw [KnSet_eq]
  exact isConnected_iInter_of_antitone Q_antitone isCompact_Q isConnected_Q

/-- The points `d m`: `0` before `m`, then `1, 1/2, 1/4, …`. -/
noncomputable def d (m : ℕ) : ℕ → ℝ := fun k ↦ if k < m then 0 else (1 / 2 : ℝ) ^ (k - m)

lemma d_mem (m : ℕ) : d m ∈ KnSet := by
  refine ⟨fun k ↦ ?_, fun k ↦ ?_⟩
  · unfold d; split_ifs
    · exact ⟨le_rfl, zero_le_one⟩
    · exact ⟨by positivity, pow_le_one₀ (by norm_num) (by norm_num)⟩
  · unfold d
    by_cases h1 : k + 1 < m
    · rw [if_pos (by omega), if_pos h1]; simp [tent]
    by_cases h2 : k + 1 = m
    · rw [if_pos (by omega), if_neg h1, show k + 1 - m = 0 by omega, pow_zero]
      simp [tent]; norm_num
    · have ht1 : (1 / 2 : ℝ) ^ (k - m) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      rw [if_neg (by omega), if_neg h1, show k + 1 - m = (k - m) + 1 by omega, pow_succ,
        tent_half (by linarith)]
      ring

lemma zero_mem : (0 : ℕ → ℝ) ∈ KnSet :=
  ⟨fun _ ↦ ⟨le_rfl, zero_le_one⟩, fun _ ↦ by simp [tent]⟩

/-- The Knaster continuum as a type. -/
abbrev K := ↥KnSet

lemma K_iterate (x : K) {k n : ℕ} (hk : k ≤ n) : x.1 k = tent^[n - k] (x.1 n) :=
  Q_iterate (n := n) ⟨x.2.1, fun j _ ↦ x.2.2 j⟩ (n - k) k (by omega)

/-- Every point of `K` is matched at coordinate `n` by a point of `A`. -/
def Full (A : Set K) (n : ℕ) : Prop := ∀ x : K, ∃ a ∈ A, a.1 n = x.1 n

lemma Full.pred {A : Set K} {n : ℕ} (h : Full A (n + 1)) : Full A n := fun x ↦ by
  obtain ⟨a, ha, hax⟩ := h x
  exact ⟨a, ha, by rw [a.2.2 n, x.2.2 n, hax]⟩

lemma eq_univ_of_full {A : Set K} (hA : IsClosed A) (h : ∀ n, Full A n) : A = univ := by
  refine eq_univ_of_forall fun x ↦ ?_
  choose a ha hax using fun n ↦ h n x
  have hlim : Tendsto a atTop (𝓝 x) := by
    rw [tendsto_subtype_rng, tendsto_pi_nhds]
    intro k
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_ge_atTop k] with n hn
    rw [K_iterate (a n) hn, K_iterate x hn, hax n]
  exact hA.mem_of_tendsto hlim (Eventually.of_forall ha)

lemma tent_surj_of {I : Set ℝ} (hI : IsPreconnected I) (hh : (1 / 2 : ℝ) ∈ I)
    (h01 : (0 : ℝ) ∈ I ∨ (1 : ℝ) ∈ I) : ∀ y ∈ Icc (0 : ℝ) 1, ∃ t ∈ I, tent t = y := by
  intro y hy
  rcases h01 with h0 | h1
  · refine ⟨y / 2, hI.Icc_subset h0 hh ⟨by linarith [hy.1], by linarith [hy.2]⟩, ?_⟩
    rw [tent_half (by linarith [hy.2])]; ring
  · refine ⟨1 - y / 2, hI.Icc_subset hh h1 ⟨by linarith [hy.2], by linarith [hy.1]⟩, ?_⟩
    unfold tent; rw [abs_of_nonneg (by linarith [hy.2])]; ring

lemma continuous_proj (n : ℕ) : Continuous fun a : K ↦ a.1 n :=
  (continuous_apply n).comp continuous_subtype_val

/-- The zero point of `K`. -/
noncomputable def z : K := ⟨0, zero_mem⟩
/-- The point of `K` that is `0` before coordinate `m`, `1` at `m` and `1/2` at `m + 1`. -/
noncomputable def pt (m : ℕ) : K := ⟨d m, d_mem m⟩

lemma pt_self (m : ℕ) : (pt m).1 m = 1 := by simp [pt, d]
lemma pt_succ (m : ℕ) : (pt m).1 (m + 1) = 1 / 2 := by simp [pt, d]

lemma aux {A B : Set K} (hAp : IsPreconnected A) (hBp : IsPreconnected B) (hAB : A ∪ B = univ)
    {n : ℕ} (hnA : ¬ Full A n) (hnB : ¬ Full B (n + 1)) (hph : pt n ∈ A) : False := by
  set f := fun a : K ↦ a.1 (n + 1)
  have hIA : IsPreconnected (f '' A) := hAp.image f (continuous_proj _).continuousOn
  have hIB : IsPreconnected (f '' B) := hBp.image f (continuous_proj _).continuousOn
  have fullA : (0 : ℝ) ∈ f '' A ∨ (1 : ℝ) ∈ f '' A → Full A n := fun h01 x ↦ by
    obtain ⟨t, ⟨a, ha, rfl⟩, hta⟩ := tent_surj_of hIA ⟨pt n, hph, pt_succ n⟩ h01 (x.1 n) (x.2.1 n)
    exact ⟨a, ha, by rw [a.2.2 n]; exact hta⟩
  have hz : z ∈ B := by
    rcases (show z ∈ A ∪ B by rw [hAB]; trivial) with h | h
    · exact absurd (fullA (Or.inl ⟨z, h, rfl⟩)) hnA
    · exact h
  have hp1 : pt (n + 1) ∈ B := by
    rcases (show pt (n + 1) ∈ A ∪ B by rw [hAB]; trivial) with h | h
    · exact absurd (fullA (Or.inr ⟨pt (n + 1), h, pt_self _⟩)) hnA
    · exact h
  apply hnB
  intro x
  obtain ⟨a, ha, hfa⟩ := hIB.Icc_subset (a := 0) (b := 1) ⟨z, hz, rfl⟩ ⟨pt (n + 1), hp1, pt_self _⟩
    (x.2.1 (n + 1))
  exact ⟨a, ha, hfa⟩

/-- **The Knaster continuum is indecomposable.** -/
lemma indecomposable {A B : Set K} (hAc : IsClosed A) (hAp : IsPreconnected A) (hBc : IsClosed B)
    (hBp : IsPreconnected B) (hAB : A ∪ B = univ) : A = univ ∨ B = univ := by
  by_contra hne
  push Not at hne
  have nf : ∀ {C : Set K}, IsClosed C → C ≠ univ → ∃ N, ∀ n ≥ N, ¬ Full C n := fun {C} hC hne ↦ by
    have : ¬ ∀ n, Full C n := fun h ↦ hne (eq_univ_of_full hC h)
    push Not at this
    obtain ⟨N, hN⟩ := this
    refine ⟨N, fun n hn hfull ↦ hN ?_⟩
    obtain ⟨j, rfl⟩ : ∃ j, n = N + j := ⟨n - N, by omega⟩
    clear hn
    induction j with
    | zero => simpa using hfull
    | succ j ih => exact ih (Full.pred (by rw [← add_assoc] at hfull; exact hfull))
  obtain ⟨NA, hNA⟩ := nf hAc hne.1
  obtain ⟨NB, hNB⟩ := nf hBc hne.2
  set n := max NA NB
  rcases (show pt n ∈ A ∪ B by rw [hAB]; trivial) with h | h
  · exact aux hAp hBp hAB (hNA n (le_max_left _ _)) (hNB (n + 1) (by omega)) h
  · exact aux hBp hAp (by rw [union_comm, hAB]) (hNB n (le_max_right _ _))
      (hNA (n + 1) (by omega)) h

/-- The complement of an open box with nonempty complementary sides is connected. -/
lemma isConnected_compl_prod {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [PreconnectedSpace X] [PreconnectedSpace Y] {U : Set X} {V : Set Y} {x₀ : X} {y₀ : Y}
    (hx₀ : x₀ ∉ U) (hy₀ : y₀ ∉ V) : IsConnected (U ×ˢ V)ᶜ := by
  refine ⟨⟨(x₀, y₀), fun h ↦ hx₀ h.1⟩, isPreconnected_of_forall (x₀, y₀) fun p hp ↦ ?_⟩
  have hp' : p.1 ∉ U ∨ p.2 ∉ V := by
    by_contra h; push Not at h; exact hp ⟨h.1, h.2⟩
  rcases hp' with h | h
  · refine ⟨({p.1} ×ˢ univ) ∪ (univ ×ˢ {y₀}), ?_, Or.inr ⟨mem_univ _, rfl⟩,
      Or.inl ⟨rfl, mem_univ _⟩, ?_⟩
    · rintro q (⟨hq, -⟩ | ⟨-, hq⟩) ⟨h1, h2⟩
      · exact h (hq ▸ h1)
      · exact hy₀ (hq ▸ h2)
    · exact (isPreconnected_singleton.prod isPreconnected_univ).union (p.1, y₀) ⟨rfl, mem_univ _⟩
        ⟨mem_univ _, rfl⟩ (isPreconnected_univ.prod isPreconnected_singleton)
  · refine ⟨(univ ×ˢ {p.2}) ∪ ({x₀} ×ˢ univ), ?_, Or.inr ⟨rfl, mem_univ _⟩,
      Or.inl ⟨mem_univ _, rfl⟩, ?_⟩
    · rintro q (⟨-, hq⟩ | ⟨hq, -⟩) ⟨h1, h2⟩
      · exact h (hq ▸ h2)
      · exact hx₀ (hq ▸ h1)
    · exact (isPreconnected_univ.prod isPreconnected_singleton).union (x₀, p.2) ⟨mem_univ _, rfl⟩
        ⟨rfl, mem_univ _⟩ (isPreconnected_singleton.prod isPreconnected_univ)

open _root_.ScottishBook134 in
/-- **The product of two nondegenerate continua is decomposable.** -/
lemma decomposable_prod {K₁ K₂ : Type} [MetricSpace K₁] [MetricSpace K₂] [CompactSpace K₁]
    [CompactSpace K₂] [ConnectedSpace K₁] [ConnectedSpace K₂] [Nontrivial K₁] [Nontrivial K₂] :
    IsDecomposable (K₁ × K₂) := by
  obtain ⟨p₁, q₁, h₁⟩ := exists_pair_ne K₁
  obtain ⟨p₂, q₂, h₂⟩ := exists_pair_ne K₂
  obtain ⟨U₁, W₁, hU₁, hW₁, hp₁, hq₁, hd₁⟩ := t2_separation h₁
  obtain ⟨U₂, W₂, hU₂, hW₂, hp₂, hq₂, hd₂⟩ := t2_separation h₂
  refine ⟨(U₁ ×ˢ U₂)ᶜ, (W₁ ×ˢ W₂)ᶜ, (hU₁.prod hU₂).isClosed_compl.isCompact,
    isConnected_compl_prod (hd₁.notMem_of_mem_right hq₁) (hd₂.notMem_of_mem_right hq₂),
    (hW₁.prod hW₂).isClosed_compl.isCompact,
    isConnected_compl_prod (hd₁.notMem_of_mem_left hp₁) (hd₂.notMem_of_mem_left hp₂),
    fun h ↦ (h ▸ mem_univ (p₁, p₂) : (p₁, p₂) ∈ (U₁ ×ˢ U₂)ᶜ) ⟨hp₁, hp₂⟩,
    fun h ↦ (h ▸ mem_univ (q₁, q₂) : (q₁, q₂) ∈ (W₁ ×ˢ W₂)ᶜ) ⟨hq₁, hq₂⟩, ?_⟩
  rw [← compl_inter, eq_univ_iff_forall]
  rintro x ⟨⟨a₁, a₂⟩, b₁, -⟩
  exact hd₁.notMem_of_mem_left a₁ b₁

open _root_.ScottishBook134 in
theorem scottish_book_134 : type_of% ScottishBook134.scottish_book_134 := by
  intro H
  have hcK : CompactSpace K := isCompact_iff_compactSpace.1 isCompact_KnSet
  have hconK : ConnectedSpace K := isConnected_iff_connectedSpace.1 isConnected_KnSet
  have hnt : Nontrivial K := ⟨⟨z, pt 0, fun h ↦ by
    have := congrArg (fun a : K ↦ a.1 0) h
    simp only [z, pt_self] at this
    norm_num at this⟩⟩
  let : MetricSpace K := TopologicalSpace.metrizableSpaceMetric K
  have hind : ¬ IsDecomposable K := by
    rintro ⟨A, B, hAc, hAconn, hBc, hBconn, hA, hB, hAB⟩
    rcases indecomposable hAc.isClosed hAconn.isPreconnected hBc.isClosed hBconn.isPreconnected
      hAB with h | h
    exacts [hA h, hB h]
  exact H K K ⟨hcK, hconK⟩ ⟨hcK, hconK⟩ hind hind decomposable_prod

end Funktor.ScottishBook134
