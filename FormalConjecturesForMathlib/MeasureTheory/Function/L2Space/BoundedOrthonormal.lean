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

public import Mathlib.MeasureTheory.Function.L2Space

/-!
# Uniformly bounded orthonormal systems: Kazarian's packets

Kazarian (Proc. Amer. Math. Soc. 110 (1990), formula (10)) turns a unit vector `e` with
`‖e‖_∞ ≤ 2^{k/2}` and `2^k - 1` orthonormal functions `ψ` bounded by `K`, all orthogonal to `e`,
into `2^k` orthonormal functions with the same span, bounded by an absolute multiple of `1 + K`, by
an orthogonal matrix of Haar type. We build that matrix recursively: at each stage every vector is
paired with a new vector of `ψ` and the pair is rotated by `45°`.

## Main definitions

* `BoundedOrthonormal.packet e ψ r i`: the `i`-th vector (`i < 2 ^ r`) after `r` doublings, using
  `ψ 0, …, ψ (2 ^ r - 2)`;
* `BoundedOrthonormal.bound A K r`: the bound after `r` doublings, `b (r + 1) = (b r + K) / √2`;
* `BoundedOrthonormal.packets k e ψ`: one packet of `2 ^ k n` vectors for every `e n`, packet `n`
  using the block `ψ (packetStart k n), …, ψ (packetStart k (n + 1) - 1)` of the pool.
* `MeasureTheory.Lp.aeBoundedSubmodule p μ`: the essentially bounded vectors of `Lp ℝ p μ`.

## Main results

* `BoundedOrthonormal.inner_packet_packet`: the packet is orthonormal, from the inner product of
  two rotated pairs (`BoundedOrthonormal.inner_smul_add_smul`) and the signs of two children
  (`BoundedOrthonormal.inv_sqrt_two_mul_inv_sqrt_two_mul_one_add_neg_one_pow`);
* `BoundedOrthonormal.packet_mem_span`, `BoundedOrthonormal.mem_span_packet`: the packet spans the
  same space as `e` and the `ψ`s it uses;
* `BoundedOrthonormal.bound_le`: `b r ≤ A / √2 ^ r + (1 + √2) K`;
* `BoundedOrthonormal.ae_abs_packet_le`: in `L²(μ)`, the packet is bounded by `b r` a.e.;
* `BoundedOrthonormal.orthonormal_packets`, `BoundedOrthonormal.span_range_packets`: all packets
  together are orthonormal and span the same space as `e` and the whole pool `ψ`; orthonormality
  combines one packet (`BoundedOrthonormal.inner_packets_mk_mk`) with the orthogonality of the
  spans of disjoint blocks (`BoundedOrthonormal.isOrtho_span_insert_image`,
  `BoundedOrthonormal.disjoint_Ico_packetStart`);
* `BoundedOrthonormal.exists_orthonormal_ae_abs_le`: an orthonormal sequence of essentially bounded
  functions in `L²(μ)` and an orthonormal pool bounded by `K` orthogonal to it span the same space
  as an orthonormal sequence bounded by `1 + (1 + √2) K`, choosing the number of doublings of
  every packet with `BoundedOrthonormal.exists_one_le_bound_le` and enumerating all packets by `ℕ`
  with `BoundedOrthonormal.infinite_sigma_fin_two_pow`;
  `BoundedOrthonormal.exists_orthonormal_ae_abs_le_of_countable` allows any countably infinite
  index type.

## References

* K. S. Kazarian, *On a problem of S. Banach from the Scottish Book*, Proc. Amer. Math. Soc. 110
  (1990), 881–887.
-/

@[expose] public section

open MeasureTheory

namespace BoundedOrthonormal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Doubling: stage `r + 1` pairs every vector of stage `r` with a new vector of `ψ`, rotating by
`45°`. Stage `r` uses `ψ 0, …, ψ (2 ^ r - 2)`. -/
noncomputable def packet (e : E) (ψ : ℕ → E) : ℕ → ℕ → E
  | 0, _ => e
  | r + 1, i =>
    (Real.sqrt 2)⁻¹ • (packet e ψ r (i / 2) + (-1 : ℝ) ^ (i % 2) • ψ (2 ^ r - 1 + i / 2))

variable {e : E} {ψ : ℕ → E}

theorem packet_zero (i : ℕ) : packet e ψ 0 i = e := rfl

theorem packet_succ (r i : ℕ) : packet e ψ (r + 1) i =
    (Real.sqrt 2)⁻¹ • (packet e ψ r (i / 2) + (-1 : ℝ) ^ (i % 2) • ψ (2 ^ r - 1 + i / 2)) := rfl

theorem inner_packet_psi (hψ : Orthonormal ℝ ψ) (heψ : ∀ m, inner ℝ e (ψ m) = 0) :
    ∀ r i, i < 2 ^ r → ∀ m, 2 ^ r - 1 ≤ m → inner ℝ (packet e ψ r i) (ψ m) = 0
  | 0, _, _, m, _ => heψ m
  | r + 1, i, hi, m, hm => by
    have hi2 : i / 2 < 2 ^ r := by rw [pow_succ] at hi; omega
    have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
    rw [packet_succ, real_inner_smul_left, inner_add_left, real_inner_smul_left,
      inner_packet_psi hψ heψ r (i / 2) hi2 m (by rw [pow_succ] at hm; omega),
      hψ.inner_eq_zero (by rw [pow_succ] at hm; omega)]
    simp

/-- The inner product of two rotated pairs: if `a ⟂ v` and `u ⟂ b`, then
`⟪c • (a + s • u), c • (b + t • v)⟫ = c * c * (⟪a, b⟫ + s * t * ⟪u, v⟫)`. -/
theorem inner_smul_add_smul {a b u v : E} (hav : inner ℝ a v = 0) (hub : inner ℝ u b = 0)
    (c s t : ℝ) :
    inner ℝ (c • (a + s • u)) (c • (b + t • v)) =
      c * c * (inner ℝ a b + s * t * inner ℝ u v) := by
  simp only [real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right, hav,
    hub]
  ring

/-- Signs of the two children of a vector: if `i / 2 = j / 2`, then
`(1 + (-1) ^ (i % 2) (-1) ^ (j % 2)) / 2` is `1` if `i = j` and `0` otherwise. -/
theorem inv_sqrt_two_mul_inv_sqrt_two_mul_one_add_neg_one_pow {i j : ℕ} (h : i / 2 = j / 2) :
    (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ * (1 + (-1 : ℝ) ^ (i % 2) * (-1) ^ (j % 2)) =
      if i = j then 1 else 0 := by
  have hs : (Real.sqrt 2)⁻¹ * (Real.sqrt 2)⁻¹ = 2⁻¹ := by
    rw [← mul_inv, Real.mul_self_sqrt (by norm_num)]
  rw [hs]
  by_cases hij : i = j
  · subst hij
    rw [if_pos rfl, ← pow_add, ← two_mul, pow_mul]
    norm_num
  · have hm : i % 2 ≠ j % 2 := by omega
    rw [if_neg hij]
    rcases Nat.mod_two_eq_zero_or_one i with h1 | h1 <;>
      rcases Nat.mod_two_eq_zero_or_one j with h2 | h2 <;> simp_all

theorem inner_packet_packet (he : ‖e‖ = 1) (hψ : Orthonormal ℝ ψ)
    (heψ : ∀ m, inner ℝ e (ψ m) = 0) :
    ∀ r i j, i < 2 ^ r → j < 2 ^ r →
      inner ℝ (packet e ψ r i) (packet e ψ r j) = if i = j then 1 else 0
  | 0, i, j, hi, hj => by
    simp only [pow_zero, Nat.lt_one_iff] at hi hj
    subst hi hj
    simp [packet_zero, he]
  | r + 1, i, j, hi, hj => by
    have hi2 : i / 2 < 2 ^ r := by rw [pow_succ] at hi; omega
    have hj2 : j / 2 < 2 ^ r := by rw [pow_succ] at hj; omega
    rw [packet_succ, packet_succ, inner_smul_add_smul
      (inner_packet_psi hψ heψ r _ hi2 _ (by omega))
      (by rw [real_inner_comm]; exact inner_packet_psi hψ heψ r _ hj2 _ (by omega)),
      inner_packet_packet he hψ heψ r _ _ hi2 hj2, orthonormal_iff_ite.1 hψ]
    by_cases hd : i / 2 = j / 2
    · rw [if_pos hd, if_pos (by rw [hd]), mul_one]
      exact inv_sqrt_two_mul_inv_sqrt_two_mul_one_add_neg_one_pow hd
    · simp [hd, show i ≠ j by omega]

theorem packet_mem_span : ∀ r i, i < 2 ^ r →
    packet e ψ r i ∈ Submodule.span ℝ (insert e (ψ '' Set.Iio (2 ^ r - 1)))
  | 0, _, _ => Submodule.subset_span (Set.mem_insert _ _)
  | r + 1, i, hi => by
    have hi2 : i / 2 < 2 ^ r := by rw [pow_succ] at hi; omega
    have hmono : Submodule.span ℝ (insert e (ψ '' Set.Iio (2 ^ r - 1))) ≤
        Submodule.span ℝ (insert e (ψ '' Set.Iio (2 ^ (r + 1) - 1))) := by
      refine Submodule.span_mono (Set.insert_subset_insert (Set.image_mono fun m hm ↦ ?_))
      simp only [Set.mem_Iio] at hm ⊢
      rw [pow_succ]; omega
    rw [packet_succ]
    refine Submodule.smul_mem _ _ (Submodule.add_mem _ (hmono (packet_mem_span r _ hi2))
      (Submodule.smul_mem _ _ (Submodule.subset_span (Set.mem_insert_of_mem _ ⟨_, ?_, rfl⟩))))
    simp only [Set.mem_Iio]; rw [pow_succ]; omega

theorem inv_sqrt_two_add_self : (Real.sqrt 2)⁻¹ + (Real.sqrt 2)⁻¹ = Real.sqrt 2 := by
  have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
  have hs0 : Real.sqrt 2 ≠ 0 := by positivity
  field_simp
  linarith

theorem packet_two_mul_add (r a : ℕ) :
    packet e ψ (r + 1) (2 * a) + packet e ψ (r + 1) (2 * a + 1) =
      Real.sqrt 2 • packet e ψ r a := by
  have h1 : 2 * a / 2 = a := by omega
  have h2 : 2 * a % 2 = 0 := by omega
  have h3 : (2 * a + 1) / 2 = a := by omega
  have h4 : (2 * a + 1) % 2 = 1 := by omega
  rw [packet_succ, packet_succ, h1, h2, h3, h4]
  conv_rhs => rw [← inv_sqrt_two_add_self, add_smul]
  simp only [pow_zero, pow_one, one_smul, neg_one_smul, smul_add, smul_neg]
  abel

theorem packet_two_mul_sub (r a : ℕ) :
    packet e ψ (r + 1) (2 * a) - packet e ψ (r + 1) (2 * a + 1) =
      Real.sqrt 2 • ψ (2 ^ r - 1 + a) := by
  have h1 : 2 * a / 2 = a := by omega
  have h2 : 2 * a % 2 = 0 := by omega
  have h3 : (2 * a + 1) / 2 = a := by omega
  have h4 : (2 * a + 1) % 2 = 1 := by omega
  rw [packet_succ, packet_succ, h1, h2, h3, h4]
  conv_rhs => rw [← inv_sqrt_two_add_self, add_smul]
  simp only [pow_zero, pow_one, one_smul, neg_one_smul, smul_add, smul_neg]
  abel

theorem mem_span_packet : ∀ r,
    e ∈ Submodule.span ℝ (packet e ψ r '' Set.Iio (2 ^ r)) ∧
      ∀ m < 2 ^ r - 1, ψ m ∈ Submodule.span ℝ (packet e ψ r '' Set.Iio (2 ^ r))
  | 0 => ⟨Submodule.subset_span ⟨0, by simp, rfl⟩, fun m hm ↦ by simp at hm⟩
  | r + 1 => by
    have hs0 : Real.sqrt 2 ≠ 0 := by positivity
    set S := Submodule.span ℝ (packet e ψ (r + 1) '' Set.Iio (2 ^ (r + 1)))
    have hP : ∀ a < 2 ^ r, packet e ψ r a ∈ S ∧ ψ (2 ^ r - 1 + a) ∈ S := by
      intro a ha
      have h1 : packet e ψ (r + 1) (2 * a) ∈ S :=
        Submodule.subset_span ⟨2 * a, by simp only [Set.mem_Iio]; rw [pow_succ]; omega, rfl⟩
      have h2 : packet e ψ (r + 1) (2 * a + 1) ∈ S :=
        Submodule.subset_span ⟨2 * a + 1, by simp only [Set.mem_Iio]; rw [pow_succ]; omega, rfl⟩
      constructor
      · have := S.smul_mem (Real.sqrt 2)⁻¹ (S.add_mem h1 h2)
        rwa [packet_two_mul_add, smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
      · have := S.smul_mem (Real.sqrt 2)⁻¹ (S.sub_mem h1 h2)
        rwa [packet_two_mul_sub, smul_smul, inv_mul_cancel₀ hs0, one_smul] at this
    have hle : Submodule.span ℝ (packet e ψ r '' Set.Iio (2 ^ r)) ≤ S :=
      Submodule.span_le.2 (by rintro _ ⟨a, ha, rfl⟩; exact (hP a ha).1)
    refine ⟨hle (mem_span_packet r).1, fun m hm ↦ ?_⟩
    by_cases hmr : m < 2 ^ r - 1
    · exact hle ((mem_span_packet r).2 m hmr)
    · have h2r : 1 ≤ 2 ^ r := Nat.one_le_two_pow
      have := (hP (m - (2 ^ r - 1)) (by rw [pow_succ] at hm; omega)).2
      rwa [show 2 ^ r - 1 + (m - (2 ^ r - 1)) = m by omega] at this

/-- The sequence of bounds of the doubling: `b (r + 1) = (b r + K) / √2`. -/
noncomputable def bound (A K : ℝ) : ℕ → ℝ
  | 0 => A
  | r + 1 => (Real.sqrt 2)⁻¹ * (bound A K r + K)

theorem bound_le (A K : ℝ) (hK : 0 ≤ K) :
    ∀ r, bound A K r ≤ A * (Real.sqrt 2)⁻¹ ^ r + (1 + Real.sqrt 2) * K
  | 0 => by simp [bound]; positivity
  | r + 1 => by
    have hs : Real.sqrt 2 * Real.sqrt 2 = 2 := Real.mul_self_sqrt (by norm_num)
    have hs1 : 1 < Real.sqrt 2 := by
      rw [show (1 : ℝ) = Real.sqrt 1 by simp]; exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
    have hq : 0 < (Real.sqrt 2)⁻¹ := by positivity
    have ih := bound_le A K hK r
    simp only [bound, pow_succ]
    have : (Real.sqrt 2)⁻¹ * (bound A K r + K) ≤
        (Real.sqrt 2)⁻¹ * (A * (Real.sqrt 2)⁻¹ ^ r + (1 + Real.sqrt 2) * K + K) :=
      mul_le_mul_of_nonneg_left (by linarith) hq.le
    refine this.trans (le_of_eq ?_)
    field_simp
    nlinarith [hs]

/-- After some number `r ≥ 1` of doublings, every starting bound `A` has decayed to at most
`1 + (1 + √2) K`. -/
theorem exists_one_le_bound_le {K : ℝ} (hK : 0 ≤ K) (A : ℝ) :
    ∃ r, 1 ≤ r ∧ bound A K r ≤ 1 + (1 + Real.sqrt 2) * K := by
  obtain ⟨r, hr⟩ := pow_unbounded_of_one_lt A Real.one_lt_sqrt_two
  refine ⟨r + 1, Nat.le_add_left _ _, (bound_le _ _ hK _).trans (add_le_add_left ?_ _)⟩
  rw [inv_pow, ← div_eq_mul_inv]
  exact div_le_one_of_le₀ (hr.le.trans (pow_le_pow_right₀ Real.one_lt_sqrt_two.le r.le_succ))
    (by positivity)

/-- Start of the `n`-th packet in the pool: `∑_{m < n} (2 ^ k m - 1)`. -/
def packetStart (k : ℕ → ℕ) (n : ℕ) : ℕ := ∑ m ∈ Finset.range n, (2 ^ k m - 1)

theorem packetStart_succ (k : ℕ → ℕ) (n : ℕ) :
    packetStart k (n + 1) = packetStart k n + (2 ^ k n - 1) := Finset.sum_range_succ _ _

theorem packetStart_mono (k : ℕ → ℕ) : Monotone (packetStart k) := fun _ _ h ↦
  Finset.sum_le_sum_of_subset (Finset.range_mono h)

theorem le_packetStart (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) : ∀ n, n ≤ packetStart k n
  | 0 => le_rfl
  | n + 1 => by
    rw [packetStart_succ]
    have := le_packetStart k hk n
    have : 2 ≤ 2 ^ k n := by
      calc 2 = 2 ^ 1 := rfl
        _ ≤ 2 ^ k n := Nat.pow_le_pow_right (by norm_num) (hk n)
    omega

theorem exists_packetStart_le (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) (m : ℕ) :
    ∃ n, packetStart k n ≤ m ∧ m < packetStart k (n + 1) := by
  have hex : ∃ n, m < packetStart k (n + 1) :=
    ⟨m, lt_of_lt_of_le (Nat.lt_succ_self m) (le_packetStart k hk _)⟩
  refine ⟨Nat.find hex, ?_, Nat.find_spec hex⟩
  rcases h : Nat.find hex with _ | n
  · simp [packetStart]
  · have := Nat.find_min hex (h ▸ Nat.lt_succ_self n : n < Nat.find hex)
    omega

/-- All packets together, indexed by `Σ n, Fin (2 ^ k n)`: packet `n` is built from `e n` and the
vectors `ψ (packetStart k n), …, ψ (packetStart k (n + 1) - 1)`. -/
noncomputable def packets (k : ℕ → ℕ) (e ψ : ℕ → E) (p : Σ n, Fin (2 ^ k n)) : E :=
  packet (e p.1) (fun m ↦ ψ (packetStart k p.1 + m)) (k p.1) p.2

theorem packets_mem_span_block (k : ℕ → ℕ) (e ψ : ℕ → E) (p : Σ n, Fin (2 ^ k n)) :
    packets k e ψ p ∈ Submodule.span ℝ (insert (e p.1)
      (ψ '' Set.Ico (packetStart k p.1) (packetStart k (p.1 + 1)))) := by
  have h := packet_mem_span (e := e p.1) (ψ := fun m ↦ ψ (packetStart k p.1 + m)) (k p.1) p.2 p.2.2
  refine Submodule.span_mono (Set.insert_subset_insert ?_) h
  rintro _ ⟨m, hm, rfl⟩
  refine ⟨packetStart k p.1 + m, ?_, rfl⟩
  simp only [Set.mem_Iio] at hm
  simp only [Set.mem_Ico, packetStart_succ]
  omega

/-- The blocks of the pool used by two different packets are disjoint. -/
theorem disjoint_Ico_packetStart (k : ℕ → ℕ) {n n' : ℕ} (hn : n ≠ n') :
    Disjoint (Set.Ico (packetStart k n) (packetStart k (n + 1)))
      (Set.Ico (packetStart k n') (packetStart k (n' + 1))) :=
  Set.disjoint_left.2 fun a ha hb ↦ by
    rcases lt_or_gt_of_ne hn with h | h
    · exact absurd (ha.2.trans_le (packetStart_mono k (Nat.succ_le_of_lt h))) (not_lt.2 hb.1)
    · exact absurd (hb.2.trans_le (packetStart_mono k (Nat.succ_le_of_lt h))) (not_lt.2 ha.1)

/-- If `e` and `ψ` are orthonormal families with `e n ⟂ ψ m` for all `n`, `m`, then for `n ≠ n'`
and disjoint `s`, `t` the span of `e n` and `ψ '' s` is orthogonal to the span of `e n'` and
`ψ '' t`. -/
theorem isOrtho_span_insert_image {ι κ : Type*} {e : ι → E} {ψ : κ → E} (he : Orthonormal ℝ e)
    (hψ : Orthonormal ℝ ψ) (heψ : ∀ n m, inner ℝ (e n) (ψ m) = 0) {n n' : ι} (hn : n ≠ n')
    {s t : Set κ} (hst : Disjoint s t) :
    Submodule.span ℝ (insert (e n) (ψ '' s)) ⟂ Submodule.span ℝ (insert (e n') (ψ '' t)) := by
  rw [Submodule.isOrtho_span]
  rintro u hu v hv
  rcases hu with rfl | ⟨a, ha, rfl⟩ <;> rcases hv with rfl | ⟨b, hb, rfl⟩
  · exact he.inner_eq_zero hn
  · exact heψ _ _
  · rw [real_inner_comm]; exact heψ _ _
  · exact hψ.inner_eq_zero (hst.ne_of_mem ha hb)

/-- The vectors of a single packet are orthonormal. -/
theorem inner_packets_mk_mk (k : ℕ → ℕ) {e ψ : ℕ → E} (he : Orthonormal ℝ e)
    (hψ : Orthonormal ℝ ψ) (heψ : ∀ n m, inner ℝ (e n) (ψ m) = 0) (n : ℕ) (i j : Fin (2 ^ k n)) :
    inner ℝ (packets k e ψ ⟨n, i⟩) (packets k e ψ ⟨n, j⟩) = if i = j then 1 else 0 := by
  have hψ' : Orthonormal ℝ (fun m ↦ ψ (packetStart k n + m)) :=
    hψ.comp _ fun a b h ↦ by simpa using h
  rw [packets, packets, inner_packet_packet (he.1 n) hψ' (fun m ↦ heψ n _) _ _ _ i.2 j.2]
  simp [Fin.ext_iff]

theorem orthonormal_packets (k : ℕ → ℕ) {e ψ : ℕ → E} (he : Orthonormal ℝ e)
    (hψ : Orthonormal ℝ ψ) (heψ : ∀ n m, inner ℝ (e n) (ψ m) = 0) :
    Orthonormal ℝ (packets k e ψ) := by
  rw [orthonormal_iff_ite]
  rintro ⟨n, i⟩ ⟨n', j⟩
  by_cases hn : n = n'
  · subst hn
    rw [inner_packets_mk_mk k he hψ heψ]
    simp
  · rw [if_neg fun h ↦ hn (congrArg Sigma.fst h)]
    exact (isOrtho_span_insert_image he hψ heψ hn (disjoint_Ico_packetStart k hn)).inner_eq
      (packets_mem_span_block k e ψ ⟨n, i⟩) (packets_mem_span_block k e ψ ⟨n', j⟩)

theorem span_range_packets (k : ℕ → ℕ) (hk : ∀ n, 1 ≤ k n) (e ψ : ℕ → E) :
    Submodule.span ℝ (Set.range (packets k e ψ)) =
      Submodule.span ℝ (Set.range e ∪ Set.range ψ) := by
  apply le_antisymm
  · rw [Submodule.span_le]
    rintro _ ⟨p, rfl⟩
    refine Submodule.span_mono ?_ (packets_mem_span_block k e ψ p)
    rintro _ (rfl | ⟨m, -, rfl⟩)
    · exact Or.inl ⟨_, rfl⟩
    · exact Or.inr ⟨_, rfl⟩
  · rw [Submodule.span_le]
    have hblock : ∀ n, Submodule.span ℝ
        (packet (e n) (fun m ↦ ψ (packetStart k n + m)) (k n) '' Set.Iio (2 ^ k n)) ≤
        Submodule.span ℝ (Set.range (packets k e ψ)) := by
      intro n
      refine Submodule.span_mono ?_
      rintro _ ⟨i, hi, rfl⟩
      exact ⟨⟨n, ⟨i, hi⟩⟩, rfl⟩
    rintro _ (⟨n, rfl⟩ | ⟨m, rfl⟩)
    · exact hblock n (mem_span_packet (k n)).1
    · obtain ⟨n, h1, h2⟩ := exists_packetStart_le k hk m
      have := hblock n ((mem_span_packet (e := e n) (ψ := fun m ↦ ψ (packetStart k n + m)) (k n)).2
        (m - packetStart k n) (by rw [packetStart_succ] at h2; omega))
      simpa [Nat.add_sub_cancel' h1] using this

/-- The index type `Σ n, Fin (2 ^ k n)` of all packets is infinite. -/
theorem infinite_sigma_fin_two_pow (k : ℕ → ℕ) : Infinite (Σ n, Fin (2 ^ k n)) :=
  Infinite.of_injective (fun n ↦ (⟨n, ⟨0, by positivity⟩⟩ : Σ n, Fin (2 ^ k n)))
    fun _ _ h ↦ congrArg Sigma.fst h

section Lp

variable {α : Type*} [MeasurableSpace α] {μ : Measure α}

theorem ae_abs_packet_le {e : Lp ℝ 2 μ} {ψ : ℕ → Lp ℝ 2 μ} {A K : ℝ}
    (he : ∀ᵐ x ∂μ, |e x| ≤ A) (hψ : ∀ m, ∀ᵐ x ∂μ, |ψ m x| ≤ K) :
    ∀ r i, ∀ᵐ x ∂μ, |packet e ψ r i x| ≤ bound A K r
  | 0, _ => he
  | r + 1, i => by
    have ih := ae_abs_packet_le he hψ r (i / 2)
    filter_upwards [ih, hψ (2 ^ r - 1 + i / 2), Lp.coeFn_smul (Real.sqrt 2)⁻¹
      (packet e ψ r (i / 2) + (-1 : ℝ) ^ (i % 2) • ψ (2 ^ r - 1 + i / 2)),
      Lp.coeFn_add (packet e ψ r (i / 2)) ((-1 : ℝ) ^ (i % 2) • ψ (2 ^ r - 1 + i / 2)),
      Lp.coeFn_smul ((-1 : ℝ) ^ (i % 2)) (ψ (2 ^ r - 1 + i / 2))] with x h1 h2 h3 h4 h5
    rw [packet_succ, h3, Pi.smul_apply, h4, Pi.add_apply, h5, Pi.smul_apply, smul_eq_mul,
      smul_eq_mul, bound, abs_mul, abs_inv, abs_of_pos (by positivity : (0 : ℝ) < Real.sqrt 2)]
    refine mul_le_mul_of_nonneg_left ((abs_add_le _ _).trans (add_le_add h1 ?_)) (by positivity)
    rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul]; exact h2

theorem ae_abs_packets_le {k : ℕ → ℕ} {e ψ : ℕ → Lp ℝ 2 μ} {A : ℕ → ℝ} {K : ℝ}
    (he : ∀ n, ∀ᵐ x ∂μ, |e n x| ≤ A n) (hψ : ∀ m, ∀ᵐ x ∂μ, |ψ m x| ≤ K)
    (p : Σ n, Fin (2 ^ k n)) :
    ∀ᵐ x ∂μ, |packets k e ψ p x| ≤ bound (A p.1) K (k p.1) :=
  ae_abs_packet_le (he p.1) (fun _ ↦ hψ _) _ _

/-- **Kazarian's packets.** An orthonormal sequence of essentially bounded vectors (with no
uniform bound) together with an orthonormal pool `ψ` bounded by `K` and orthogonal to it spans the
same space as an orthonormal sequence bounded by `1 + (1 + √2) K`. -/
theorem exists_orthonormal_ae_abs_le {e ψ : ℕ → Lp ℝ 2 μ} {K : ℝ} (hK : 0 ≤ K)
    (he : Orthonormal ℝ e) (hψ : Orthonormal ℝ ψ) (heψ : ∀ n m, inner ℝ (e n) (ψ m) = 0)
    (heb : ∀ n, ∃ A, ∀ᵐ x ∂μ, |e n x| ≤ A) (hψb : ∀ m, ∀ᵐ x ∂μ, |ψ m x| ≤ K) :
    ∃ Φ : ℕ → Lp ℝ 2 μ, Orthonormal ℝ Φ ∧
      (∀ i, ∀ᵐ x ∂μ, |Φ i x| ≤ 1 + (1 + Real.sqrt 2) * K) ∧
      Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range e ∪ Set.range ψ) := by
  choose A hA using heb
  choose k hk hb using fun n ↦ exists_one_le_bound_le hK (A n)
  have := infinite_sigma_fin_two_pow k
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ Σ n, Fin (2 ^ k n)) := nonempty_equiv_of_countable
  refine ⟨packets k e ψ ∘ σ, (orthonormal_packets k he hψ heψ).comp _ σ.injective,
    fun i ↦ ?_, ?_⟩
  · filter_upwards [ae_abs_packets_le hA hψb (σ i)] with x hx
    exact hx.trans (hb _)
  · rw [σ.surjective.range_comp, span_range_packets k hk]

/-- `exists_orthonormal_ae_abs_le` for an orthonormal family indexed by any countably infinite
type. -/
theorem exists_orthonormal_ae_abs_le_of_countable {ι : Type*} [Countable ι] [Infinite ι]
    {e : ι → Lp ℝ 2 μ} {ψ : ℕ → Lp ℝ 2 μ} {K : ℝ} (hK : 0 ≤ K)
    (he : Orthonormal ℝ e) (hψ : Orthonormal ℝ ψ) (heψ : ∀ n m, inner ℝ (e n) (ψ m) = 0)
    (heb : ∀ n, ∃ A, ∀ᵐ x ∂μ, |e n x| ≤ A) (hψb : ∀ m, ∀ᵐ x ∂μ, |ψ m x| ≤ K) :
    ∃ Φ : ℕ → Lp ℝ 2 μ, Orthonormal ℝ Φ ∧
      (∀ i, ∀ᵐ x ∂μ, |Φ i x| ≤ 1 + (1 + Real.sqrt 2) * K) ∧
      Submodule.span ℝ (Set.range Φ) = Submodule.span ℝ (Set.range e ∪ Set.range ψ) := by
  obtain ⟨σ⟩ : Nonempty (ℕ ≃ ι) := nonempty_equiv_of_countable
  obtain ⟨Φ, h1, h2, h3⟩ := exists_orthonormal_ae_abs_le hK (he.comp _ σ.injective) hψ
    (fun n m ↦ heψ _ m) (fun n ↦ heb _) hψb
  exact ⟨Φ, h1, h2, by rw [h3, σ.surjective.range_comp]⟩

end Lp

end BoundedOrthonormal

namespace MeasureTheory.Lp

variable {α : Type*} [MeasurableSpace α] (p : ENNReal) (μ : Measure α)

/-- The essentially bounded vectors of `Lp ℝ p μ`, as a submodule. -/
def aeBoundedSubmodule : Submodule ℝ (Lp ℝ p μ) where
  carrier := {g | ∃ A, ∀ᵐ x ∂μ, |g x| ≤ A}
  zero_mem' := ⟨0, by
    filter_upwards [Lp.coeFn_zero ℝ p μ] with x hx
    rw [hx, Pi.zero_apply, abs_zero]⟩
  add_mem' := by
    rintro f g ⟨A, hA⟩ ⟨B, hB⟩
    refine ⟨A + B, ?_⟩
    filter_upwards [hA, hB, Lp.coeFn_add f g] with x h1 h2 h3
    rw [h3, Pi.add_apply]; exact (abs_add_le _ _).trans (add_le_add h1 h2)
  smul_mem' := by
    rintro c f ⟨A, hA⟩
    refine ⟨|c| * A, ?_⟩
    filter_upwards [hA, Lp.coeFn_smul c f] with x h1 h2
    rw [h2, Pi.smul_apply, smul_eq_mul, abs_mul]
    exact mul_le_mul_of_nonneg_left h1 (abs_nonneg c)

variable {p μ} in
theorem mem_aeBoundedSubmodule {g : Lp ℝ p μ} :
    g ∈ aeBoundedSubmodule p μ ↔ ∃ A, ∀ᵐ x ∂μ, |g x| ≤ A :=
  Iff.rfl

end MeasureTheory.Lp
