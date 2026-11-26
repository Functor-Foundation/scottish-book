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

public import Mathlib.Topology.ContinuousMap.Weierstrass
public import Mathlib.Topology.ContinuousMap.Bounded.ArzelaAscoli
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.Data.Nat.Pairing

/-!
# Families served by the partial sums of one power series (Mazur)

A family `Φ` of real functions on `[0, 1]` is *served* by a power series `∑ a k xᵏ` if for every
`ε > 0` there is `N` such that every `f ∈ Φ` is within `ε` of one of the partial sums
`P₀, …, P_N` uniformly on `[0, 1]`. Mazur's addendum to Problem 159 of the Scottish Book: a bounded
family of continuous functions vanishing at `0` is served by some power series exactly when it is
equicontinuous on `[0, 1]` (`exists_powerSeries_partialSums_iff_equicontinuousOn`).

* `Polynomial.coeff_comp_X_pow_of_coeff_zero_eq_zero`,
  `exists_polynomial_near_comp_pow_of_continuousOn`,
  `exists_polynomial_coeff_zero_near_sub_comp_pow`: Weierstrass approximation in the variable
  `xⁿ`, by a polynomial without constant term after subtracting `h 0`, and the vanishing of the
  low coefficients of `q.comp (X ^ n)`;
* `exists_powerSeries_block_near`: Weierstrass approximation in the variable `xᵐ`, so that a block
  of the series with exponents in `[m, m')` approximates `h - h 0`;
* `exists_powerSeries_extend_near`: coefficients from index `m` on can be changed so that a longer
  partial sum approximates `h`, up to a constant fixed by `h 0` and the old coefficients;
* `exists_powerSeries_partialSums_near`: one power series whose partial sums approximate each of
  countably many targets vanishing at `0`, each within its own tolerance;
* `equicontinuousWithinAt_of_forall_exists_fin_dist_lt`,
  `equicontinuousOn_of_forall_exists_fin_dist_lt`: a family uniformly `ε`-close, for every
  `ε > 0`, to finitely many continuous functions is equicontinuous (used for necessity, with the
  partial sums `P₀, …, P_N` as the finite family);
* `EquicontinuousOn.exists_finite_net_Icc`: Arzelà–Ascoli, a finite uniform `η`-net inside a
  bounded equicontinuous family on `[0, 1]`, from
  `BoundedContinuousFunction.totallyBounded_range_of_equicontinuous` (a uniformly bounded
  equicontinuous family on a compact space has totally bounded range) and
  `TotallyBounded.exists_fin_dist_lt` (a finite net indexed by `Fin K` inside a totally bounded
  range);
* `Nat.eq_of_le_of_stable_below`, `Nat.diag_eq_of_stable_below`: a staged construction in which
  each stage changes only entries beyond the previous length stabilises, and its diagonal agrees
  with every stage below that stage's length; `Nat.exists_stages_of_extend`,
  `Nat.exists_stages_diag_of_extend`: the stages obtained by iterating a lengthening step, and
  their diagonal (used for `exists_powerSeries_partialSums_near`).
* `Nat.exists_seq_pair_eq`, `forall_exists_le_abs_sub_lt_of_nets`: for sufficiency, the finite
  `1/(j+1)`-nets are enumerated as one sequence of targets, and a sequence of functions
  approximating every net element within `1/(j+1)` serves the whole family.
-/

@[expose] public section

open Set Filter Topology Polynomial BoundedContinuousFunction

/- ### Weierstrass approximation in the variable `xⁿ` -/

/-- If `q` has zero constant term, then `q.comp (X ^ n)` has no coefficients below `n`. -/
theorem Polynomial.coeff_comp_X_pow_of_coeff_zero_eq_zero {R : Type*} [CommSemiring R]
    {q : R[X]} (hq : q.coeff 0 = 0) (n : ℕ) {k : ℕ} (hk : k < n) :
    (q.comp (X ^ n)).coeff k = 0 := by
  obtain ⟨s, rfl⟩ := X_dvd_iff.2 hq
  rw [mul_comp, X_comp, coeff_X_pow_mul', if_neg (by omega)]

/-- Weierstrass approximation in the variable `xⁿ`: for `h` continuous on `[0, 1]` and `n ≠ 0`,
some polynomial `p` has `|p (xⁿ) - h x| < δ` on `[0, 1]`. -/
theorem exists_polynomial_near_comp_pow_of_continuousOn (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 1)) {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ p : ℝ[X], ∀ x ∈ Icc (0 : ℝ) 1, |p.eval (x ^ n) - h x| < δ := by
  let g : ℝ → ℝ := fun y ↦ h (y ^ ((n : ℝ)⁻¹))
  have hmaps : MapsTo (fun y : ℝ ↦ y ^ ((n : ℝ)⁻¹)) (Icc 0 1) (Icc 0 1) := fun y hy ↦
    ⟨Real.rpow_nonneg hy.1 _, Real.rpow_le_one hy.1 hy.2 (by positivity)⟩
  have hg : ContinuousOn g (Icc 0 1) :=
    hh.comp (Real.continuous_rpow_const (by positivity)).continuousOn hmaps
  obtain ⟨p, hp⟩ := exists_polynomial_near_of_continuousOn 0 1 g hg δ hδ
  refine ⟨p, fun x hx ↦ ?_⟩
  have hx' : h x = g (x ^ n) := by simp [g, Real.pow_rpow_inv_natCast hx.1 hn]
  rw [hx']
  exact hp _ ⟨pow_nonneg hx.1 _, pow_le_one₀ hx.1 hx.2⟩

/-- For `h` continuous on `[0, 1]` and `n ≠ 0`, some polynomial `q` with zero constant term has
`|q (xⁿ) - (h x - h 0)| < δ` on `[0, 1]`. -/
theorem exists_polynomial_coeff_zero_near_sub_comp_pow (h : ℝ → ℝ)
    (hh : ContinuousOn h (Icc 0 1)) {n : ℕ} (hn : n ≠ 0) {δ : ℝ} (hδ : 0 < δ) :
    ∃ q : ℝ[X], q.coeff 0 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, |q.eval (x ^ n) - (h x - h 0)| < δ := by
  obtain ⟨p, hp⟩ := exists_polynomial_near_comp_pow_of_continuousOn h hh hn (half_pos hδ)
  refine ⟨p - C (p.eval 0), by simp [coeff_zero_eq_eval_zero], fun x hx ↦ ?_⟩
  have h1 := hp x hx
  have h2 := hp 0 (by simp)
  rw [zero_pow hn] at h2
  simp only [eval_sub, eval_C]
  rw [abs_lt] at h1 h2 ⊢
  constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]

/-- For `h` continuous on `[0, 1]`, a block of a power series with exponents in `[m, m')`
approximates `h - h 0` on `[0, 1]`. -/
theorem exists_powerSeries_block_near (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 1)) (m : ℕ)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ m' > m, ∃ c : ℕ → ℝ, (∀ k, k < m ∨ m' ≤ k → c k = 0) ∧
      ∀ x ∈ Icc (0 : ℝ) 1, |h x - h 0 - ∑ k ∈ Finset.range m', c k * x ^ k| < δ := by
  obtain ⟨q, hq0, hq⟩ :=
    exists_polynomial_coeff_zero_near_sub_comp_pow h hh (n := max m 1) (by omega) hδ
  set r := q.comp (X ^ max m 1)
  refine ⟨max (r.natDegree + 1) (m + 1), by omega, r.coeff, fun k hk ↦ ?_, fun x hx ↦ ?_⟩
  · rcases hk with hk | hk
    · exact coeff_comp_X_pow_of_coeff_zero_eq_zero hq0 _ (by omega)
    · exact coeff_eq_zero_of_natDegree_lt (by omega)
  · rw [← eval_eq_sum_range' (by omega), eval_comp, eval_pow, eval_X, abs_sub_comm]
    exact hq x hx

/- ### Partial sums of power series -/

/-- A polynomial sum `∑_{k < m} b k * 0 ^ k` with at least one term is its constant term. -/
theorem Finset.sum_range_mul_zero_pow {R : Type*} [Semiring R] (b : ℕ → R) {m : ℕ}
    (hm : 0 < m) : ∑ k ∈ Finset.range m, b k * 0 ^ k = b 0 := by
  rw [Finset.sum_eq_single_of_mem 0 (Finset.mem_range.2 hm) fun k _ hk ↦ by simp [zero_pow hk]]
  simp

/-- Stages `b j` of a construction in which stage `j + 1` changes no entry below the length
`L j` of stage `j` agree below `L i` from stage `i` on (for monotone lengths). -/
theorem Nat.eq_of_le_of_stable_below {α : Type*} {b : ℕ → ℕ → α} {L : ℕ → ℕ} (hL : Monotone L)
    (hb : ∀ j k, k < L j → b (j + 1) k = b j k) {i j : ℕ} (hij : i ≤ j) {k : ℕ}
    (hk : k < L i) : b j k = b i k := by
  induction hij with
  | refl => rfl
  | @step j hij ih => rw [hb j k (hk.trans_le (hL hij)), ih]

/-- The diagonal `k ↦ b (k + 1) k` of stages as in `Nat.eq_of_le_of_stable_below` agrees with
every stage `b i` below its length `L i`, provided `k < L (k + 1)` for all `k`. -/
theorem Nat.diag_eq_of_stable_below {α : Type*} {b : ℕ → ℕ → α} {L : ℕ → ℕ} (hL : Monotone L)
    (hb : ∀ j k, k < L j → b (j + 1) k = b j k) (hlen : ∀ k, k < L (k + 1)) {i k : ℕ}
    (hk : k < L i) : b (k + 1) k = b i k := by
  rw [← Nat.eq_of_le_of_stable_below hL hb (le_max_left (k + 1) i) (hlen k),
    Nat.eq_of_le_of_stable_below hL hb (le_max_right (k + 1) i) hk]

/-- Iterating an extension step `ext` from `s₀`, where each step makes the length `s.1` longer
and keeps the entries `s.2 k` below it, gives stages `S` with `S 0 = s₀`,
`S (j + 1) = ext j (S j)` and lengths at least `j + s₀.1`. -/
theorem Nat.exists_stages_of_extend {α : Type*} (s₀ : ℕ × (ℕ → α))
    (ext : ℕ → ℕ × (ℕ → α) → ℕ × (ℕ → α)) (hlt : ∀ j s, s.1 < (ext j s).1) :
    ∃ S : ℕ → ℕ × (ℕ → α), S 0 = s₀ ∧ (∀ j, S (j + 1) = ext j (S j)) ∧
      ∀ j, j + s₀.1 ≤ (S j).1 := by
  refine ⟨fun i ↦ Nat.rec s₀ ext i, rfl, fun j ↦ rfl, fun j ↦ ?_⟩
  induction j with
  | zero => simp
  | succ j ih => have := hlt j (Nat.rec s₀ ext j); simp only at ih this ⊢; omega

/-- The diagonal of the stages of `Nat.exists_stages_of_extend`, started at a positive length,
when each step keeps the entries below the current length: one sequence `a` agreeing with every
stage below its (positive) length. -/
theorem Nat.exists_stages_diag_of_extend {α : Type*} (s₀ : ℕ × (ℕ → α)) (hs₀ : 0 < s₀.1)
    (ext : ℕ → ℕ × (ℕ → α) → ℕ × (ℕ → α)) (hlt : ∀ j s, s.1 < (ext j s).1)
    (hagree : ∀ j s, ∀ k < s.1, (ext j s).2 k = s.2 k) :
    ∃ S : ℕ → ℕ × (ℕ → α), S 0 = s₀ ∧ (∀ j, S (j + 1) = ext j (S j)) ∧
      ∃ a : ℕ → α, ∀ i, 0 < (S i).1 ∧ ∀ k < (S i).1, a k = (S i).2 k := by
  obtain ⟨S, h0, hS, hlen⟩ := Nat.exists_stages_of_extend s₀ ext hlt
  have hmono : Monotone fun j ↦ (S j).1 :=
    monotone_nat_of_le_succ fun j ↦ by rw [hS]; exact (hlt _ _).le
  refine ⟨S, h0, hS, fun k ↦ (S (k + 1)).2 k, fun i ↦ ⟨by have := hlen i; omega, fun k hk ↦ ?_⟩⟩
  exact Nat.diag_eq_of_stable_below (b := fun j ↦ (S j).2) hmono
    (fun j k hk ↦ by rw [hS]; exact hagree j _ k hk) (fun l ↦ by have := hlen (l + 1); omega) hk

/-- For `h` continuous on `[0, 1]`, any coefficients `b` can be changed from index `m` on so that
a longer partial sum approximates `h` on `[0, 1]`, up to the constant `h 0 - ∑_{k < m} b k 0ᵏ`. -/
theorem exists_powerSeries_extend_near (h : ℝ → ℝ) (hh : ContinuousOn h (Icc 0 1)) (m : ℕ)
    (b : ℕ → ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ m' > m, ∃ b' : ℕ → ℝ, (∀ k < m, b' k = b k) ∧ ∀ x ∈ Icc (0 : ℝ) 1,
      |h x - (h 0 - ∑ k ∈ Finset.range m, b k * 0 ^ k) -
        ∑ k ∈ Finset.range m', b' k * x ^ k| < δ := by
  obtain ⟨m', hm', c, hc, happ⟩ := exists_powerSeries_block_near
    (fun x ↦ h x - ∑ k ∈ Finset.range m, b k * x ^ k) (hh.sub (by fun_prop)) m hδ
  refine ⟨m', hm', fun k ↦ if k < m then b k else c k, fun k hk ↦ if_pos hk, fun x hx ↦ ?_⟩
  have hsplit : ∑ k ∈ Finset.range m', (if k < m then b k else c k) * x ^ k =
      ∑ k ∈ Finset.range m, b k * x ^ k + ∑ k ∈ Finset.range m', c k * x ^ k := by
    rw [← Finset.sum_range_add_sum_Ico _ hm'.le, ← Finset.sum_range_add_sum_Ico _ hm'.le,
      Finset.sum_eq_zero (s := Finset.range m) (f := fun k ↦ c k * x ^ k) fun k hk ↦ by
        rw [hc k (Or.inl (Finset.mem_range.1 hk)), zero_mul], zero_add]
    congr 1 <;> refine Finset.sum_congr rfl fun k hk ↦ ?_
    · rw [if_pos (Finset.mem_range.1 hk)]
    · rw [if_neg (Finset.mem_Ico.1 hk).1.not_gt]
  rw [hsplit]
  convert happ x hx using 2
  ring

/-- One power series whose partial sums approximate each of countably many targets vanishing at
`0` and continuous on `[0, 1]`: the `i`-th target within `δ i` by some partial sum. -/
theorem exists_powerSeries_partialSums_near (t : ℕ → ℝ → ℝ)
    (ht : ∀ i, ContinuousOn (t i) (Icc 0 1)) (ht0 : ∀ i, t i 0 = 0) (δ : ℕ → ℝ)
    (hδ : ∀ i, 0 < δ i) :
    ∃ a : ℕ → ℝ, ∃ n : ℕ → ℕ, ∀ i, ∀ x ∈ Icc (0 : ℝ) 1,
      |t i x - ∑ k ∈ Finset.range (n i), a k * x ^ k| < δ i := by
  choose m' hm' b' hb' happ using fun i (s : ℕ × (ℕ → ℝ)) ↦
    exists_powerSeries_extend_near (t i) (ht i) s.1 s.2 (hδ i)
  obtain ⟨S, hS0, hS, a, ha⟩ := Nat.exists_stages_diag_of_extend ((1, 0) : ℕ × (ℕ → ℝ))
    one_pos (fun j s ↦ (m' j s, b' j s)) hm' hb'
  refine ⟨a, fun i ↦ (S (i + 1)).1, fun i x hx ↦ ?_⟩
  rw [Finset.sum_congr rfl fun k hk ↦ by rw [(ha (i + 1)).2 k (Finset.mem_range.1 hk)], hS]
  have := happ i (S i) x hx
  rw [ht0, Finset.sum_range_mul_zero_pow _ (ha i).1, ← (ha i).2 0 (ha i).1,
    (ha 0).2 0 (ha 0).1, hS0] at this
  simpa [hS] using this

/-- A family `F : ι → α` with totally bounded range has, for every `η > 0`, a finite `η`-net of
the form `F (G k)`, `k : Fin K`. -/
theorem TotallyBounded.exists_fin_dist_lt {ι α : Type*} [PseudoMetricSpace α] {F : ι → α}
    (hF : TotallyBounded (range F)) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∃ G : Fin K → ι, ∀ i, ∃ k, dist (F i) (F (G k)) < η := by
  obtain ⟨t, hts, htfin, hcover⟩ := Metric.finite_approx_of_totallyBounded hF η hη
  have : Finite t := htfin.to_subtype
  obtain ⟨K, ⟨e⟩⟩ := Finite.exists_equiv_fin t
  refine ⟨K, fun k ↦ rangeSplitting F ⟨e.symm k, hts (e.symm k).2⟩, fun i ↦ ?_⟩
  obtain ⟨y, hyt, hy⟩ := mem_iUnion₂.1 (hcover (mem_range_self i))
  refine ⟨e ⟨y, hyt⟩, ?_⟩
  simpa only [Equiv.symm_apply_apply, apply_rangeSplitting, Metric.mem_ball] using hy

/-- Arzelà–Ascoli for an indexed family: uniformly bounded and equicontinuous bounded continuous
real functions on a compact space form a totally bounded set. -/
theorem BoundedContinuousFunction.totallyBounded_range_of_equicontinuous {X ι : Type*}
    [TopologicalSpace X] [CompactSpace X] {F : ι → X →ᵇ ℝ} {M : ℝ} (hM : ∀ i x, |F i x| ≤ M)
    (hF : Equicontinuous fun i ↦ ⇑(F i)) : TotallyBounded (range F) := by
  have hequi : Equicontinuous ((↑) : range F → X → ℝ) := by
    convert hF.comp (rangeSplitting F) using 1
    ext y x
    simp only [Function.comp_apply]
    rw [← apply_rangeSplitting F y]
  exact (arzela_ascoli (Icc (-M) M) isCompact_Icc (range F)
    (by rintro _ x ⟨i, rfl⟩; exact abs_le.1 (hM i x)) hequi).totallyBounded.subset subset_closure

/-- Arzelà–Ascoli: a bounded family equicontinuous on `[0, 1]` has, for every `η > 0`, a finite
`η`-net inside the family for the uniform distance on `[0, 1]`. -/
theorem EquicontinuousOn.exists_finite_net_Icc {Φ : Set (ℝ → ℝ)} {M : ℝ}
    (hΦ : ∀ f ∈ Φ, ContinuousOn f (Icc 0 1) ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (heq : EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1)) {η : ℝ} (hη : 0 < η) :
    ∃ K : ℕ, ∃ g : Fin K → ℝ → ℝ, (∀ k, g k ∈ Φ) ∧
      ∀ f ∈ Φ, ∃ k, ∀ x ∈ Icc (0 : ℝ) 1, |f x - g k x| < η := by
  let F : Φ → (Icc (0 : ℝ) 1 →ᵇ ℝ) := fun f ↦
    mkOfCompact ⟨(Icc (0 : ℝ) 1).domRestrict (f : ℝ → ℝ), (hΦ f f.2).1.domRestrict⟩
  obtain ⟨K, G, hG⟩ := TotallyBounded.exists_fin_dist_lt
    (totallyBounded_range_of_equicontinuous (F := F) (fun f x ↦ (hΦ f f.2).2 x x.2)
      ((equicontinuous_restrict_iff _).2 heq)) hη
  refine ⟨K, fun k ↦ (G k : ℝ → ℝ), fun k ↦ (G k).2, fun f hf ↦ ?_⟩
  obtain ⟨k, hk⟩ := hG ⟨f, hf⟩
  refine ⟨k, fun x hx ↦ ?_⟩
  have hd := (dist_coe_le_dist ⟨x, hx⟩).trans_lt hk
  rw [Real.dist_eq] at hd
  exact hd

/-- A family of functions to a metric space is equicontinuous within `S` at `x₀ ∈ S` if for every
`ε > 0` it is uniformly `ε`-close on `S` to a finite family of functions continuous within `S` at
`x₀`. -/
theorem equicontinuousWithinAt_of_forall_exists_fin_dist_lt {ι α β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] {F : ι → α → β} {S : Set α} {x₀ : α} (hx₀ : x₀ ∈ S)
    (h : ∀ ε > 0, ∃ K : ℕ, ∃ g : Fin K → α → β, (∀ k, ContinuousWithinAt (g k) S x₀) ∧
      ∀ i, ∃ k, ∀ x ∈ S, dist (F i x) (g k x) < ε) :
    EquicontinuousWithinAt F S x₀ := by
  intro U hU
  obtain ⟨ε, hε, hεU⟩ := Metric.mem_uniformity_dist.1 hU
  obtain ⟨K, g, hg, hFg⟩ := h (ε / 3) (by positivity)
  have hev : ∀ᶠ x in 𝓝[S] x₀, ∀ k, dist (g k x) (g k x₀) < ε / 3 :=
    eventually_all.2 fun k ↦ (hg k).tendsto.eventually (Metric.ball_mem_nhds _ (by positivity))
  filter_upwards [hev, self_mem_nhdsWithin] with x hx hxS i
  obtain ⟨k, hk⟩ := hFg i
  refine hεU ?_
  linarith [dist_triangle4 (F i x₀) (g k x₀) (g k x) (F i x), hk x₀ hx₀, hk x hxS, hx k,
    dist_comm (g k x₀) (g k x), dist_comm (g k x) (F i x)]

/-- A family of functions to a metric space is equicontinuous on `S` if for every `ε > 0` it is
uniformly `ε`-close on `S` to a finite family of functions continuous on `S`. -/
theorem equicontinuousOn_of_forall_exists_fin_dist_lt {ι α β : Type*} [TopologicalSpace α]
    [PseudoMetricSpace β] {F : ι → α → β} {S : Set α}
    (h : ∀ ε > 0, ∃ K : ℕ, ∃ g : Fin K → α → β, (∀ k, ContinuousOn (g k) S) ∧
      ∀ i, ∃ k, ∀ x ∈ S, dist (F i x) (g k x) < ε) :
    EquicontinuousOn F S := fun x₀ hx₀ ↦
  equicontinuousWithinAt_of_forall_exists_fin_dist_lt hx₀ fun ε hε ↦ by
    obtain ⟨K, g, hg, hFg⟩ := h ε hε
    exact ⟨K, g, fun k ↦ hg k x₀ hx₀, hFg⟩

/-- Necessity in Mazur's theorem: a family served by the partial sums of one power series is
equicontinuous on `[0, 1]`. The finitely many partial sums `P₀, …, P_N` are continuous, and every
`f ∈ Φ` is within `ε / 3` of one of them. -/
theorem equicontinuousOn_of_exists_powerSeries_partialSums {Φ : Set (ℝ → ℝ)}
    (h : ∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) :
    EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1) := by
  obtain ⟨a, ha⟩ := h
  refine equicontinuousOn_of_forall_exists_fin_dist_lt fun ε hε ↦ ?_
  obtain ⟨N, hN⟩ := ha ε hε
  refine ⟨N + 1, fun n x ↦ ∑ k ∈ Finset.range n, a k * x ^ k, fun n ↦ by fun_prop, ?_⟩
  rintro ⟨f, hf⟩
  obtain ⟨n, hn, happ⟩ := hN f hf
  exact ⟨⟨n, Nat.lt_succ_of_le hn⟩, fun x hx ↦ by simpa [Real.dist_eq] using happ x hx⟩

/-- Finitely many values `g j k`, `k : Fin (K j)`, for every `j : ℕ`, enumerated as one sequence
`t` with `t (Nat.pair j k) = g j k`; the remaining terms are a default `d`, so every term
satisfies any property `p` shared by `d` and all `g j k`. -/
theorem Nat.exists_seq_pair_eq {β : Type*} {K : ℕ → ℕ} (g : ∀ j, Fin (K j) → β) {p : β → Prop}
    (hg : ∀ j k, p (g j k)) {d : β} (hd : p d) :
    ∃ t : ℕ → β, (∀ i, p (t i)) ∧ ∀ j (k : Fin (K j)), t (Nat.pair j k) = g j k := by
  let tt : ℕ × ℕ → β := fun q ↦ if h : q.2 < K q.1 then g q.1 ⟨q.2, h⟩ else d
  refine ⟨fun i ↦ tt (Nat.unpair i), fun i ↦ ?_, fun j k ↦ ?_⟩
  · simp only [tt]; split_ifs; exacts [hg _ _, hd]
  · change tt (Nat.unpair (Nat.pair j k)) = _
    rw [Nat.unpair_pair]
    simp only [tt, dif_pos k.2]

/-- If for every `j` a family `Φ` has a finite `1/(j+1)`-net `g j` on `S`, and every element
`g j k` of the nets is within `1/(j+1)` on `S` of some term `P (n j k)` of a sequence of functions,
then for every `ε > 0` every `f ∈ Φ` is within `ε` on `S` of one of `P 0, …, P N`, for some `N`. -/
theorem forall_exists_le_abs_sub_lt_of_nets {α : Type*} {Φ : Set (α → ℝ)} {S : Set α}
    {P : ℕ → α → ℝ} {K : ℕ → ℕ} {g : ∀ j, Fin (K j) → α → ℝ}
    (hg : ∀ j, ∀ f ∈ Φ, ∃ k, ∀ x ∈ S, |f x - g j k x| < 1 / ((j : ℝ) + 1))
    {n : ∀ j, Fin (K j) → ℕ} (hn : ∀ j k, ∀ x ∈ S, |g j k x - P (n j k) x| < 1 / ((j : ℝ) + 1)) :
    ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ m ≤ N, ∀ x ∈ S, |f x - P m x| < ε := by
  intro ε hε
  obtain ⟨j, hj⟩ := exists_nat_one_div_lt (half_pos hε)
  refine ⟨Finset.univ.sup (n j), fun f hf ↦ ?_⟩
  obtain ⟨k, hk⟩ := hg j f hf
  refine ⟨n j k, Finset.le_sup (Finset.mem_univ k), fun x hx ↦ ?_⟩
  linarith [abs_sub_le (f x) (g j k x) (P (n j k) x), hk x hx, hn j k x hx]

/-- Sufficiency in Mazur's theorem: for a bounded family of continuous functions vanishing at `0`
and equicontinuous on `[0, 1]`, one power series serves the whole family. The family has a finite
`1/(j+1)`-net for every `j` (Arzelà–Ascoli); the nets are enumerated as one sequence of targets,
and `exists_powerSeries_partialSums_near` builds a single series approximating each target. -/
theorem exists_powerSeries_partialSums_of_equicontinuousOn {Φ : Set (ℝ → ℝ)} {M : ℝ}
    (hΦ : ∀ f ∈ Φ, ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M)
    (heq : EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1)) :
    ∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε := by
  choose K g hgΦ hg using fun j : ℕ ↦ heq.exists_finite_net_Icc
    (fun f hf ↦ ⟨(hΦ f hf).1, (hΦ f hf).2.2⟩) (Nat.one_div_pos_of_nat (n := j))
  obtain ⟨t, ht, htg⟩ := Nat.exists_seq_pair_eq g
    (p := fun f ↦ ContinuousOn f (Icc 0 1) ∧ f 0 = 0)
    (fun j k ↦ ⟨(hΦ _ (hgΦ j k)).1, (hΦ _ (hgΦ j k)).2.1⟩) (d := 0) ⟨continuousOn_const, rfl⟩
  obtain ⟨a, n, hn⟩ := exists_powerSeries_partialSums_near t (fun i ↦ (ht i).1)
    (fun i ↦ (ht i).2) (fun i ↦ 1 / ((Nat.unpair i).1 + 1 : ℝ)) (fun _ ↦ Nat.one_div_pos_of_nat)
  refine ⟨a, forall_exists_le_abs_sub_lt_of_nets (P := fun m x ↦ ∑ i ∈ Finset.range m, a i * x ^ i)
    hg (n := fun j k ↦ n (Nat.pair j k)) fun j k x hx ↦ ?_⟩
  have := hn (Nat.pair j k) x hx
  rwa [htg, Nat.unpair_pair] at this

/-- **Mazur's theorem** (addendum to Problem 159 of the Scottish Book): a bounded family of
continuous functions on `[0, 1]` vanishing at `0` is served by the partial sums of one power series
if and only if it is equicontinuous on `[0, 1]`. -/
theorem exists_powerSeries_partialSums_iff_equicontinuousOn {Φ : Set (ℝ → ℝ)} {M : ℝ}
    (hΦ : ∀ f ∈ Φ, ContinuousOn f (Icc 0 1) ∧ f 0 = 0 ∧ ∀ x ∈ Icc (0 : ℝ) 1, |f x| ≤ M) :
    (∃ a : ℕ → ℝ, ∀ ε > 0, ∃ N : ℕ, ∀ f ∈ Φ, ∃ n ≤ N, ∀ x ∈ Icc (0 : ℝ) 1,
      |f x - ∑ k ∈ Finset.range n, a k * x ^ k| < ε) ↔
      EquicontinuousOn (fun f : Φ ↦ (f : ℝ → ℝ)) (Icc 0 1) :=
  ⟨equicontinuousOn_of_exists_powerSeries_partialSums,
    exists_powerSeries_partialSums_of_equicontinuousOn hΦ⟩
