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

public import FormalConjecturesForMathlib.GroupTheory.ThreeHomomorphisms
public import FormalConjecturesForMathlib.Topology.Algebra.Group.BaireProduct

/-!
# Continuity of a product of three homomorphisms

Let `P` be a Baire topological group in which every neighbourhood of `1` contains an open normal
subgroup, and let `a b c : P →* K` be arbitrary homomorphisms.

* `MonoidHom.eventually_mul_mul_eq_of_residual`: if `K` is any group (no topology) and the
  pointwise product `a * b * c` is locally constant relative to a comeagre set, then it is locally
  constant.
* `MonoidHom.continuous_mul_mul_of_continuousOn_residual`: if `K` is a topological group in which
  every neighbourhood of `1` contains an open normal subgroup and `a * b * c` is continuous on a
  comeagre set, then it is continuous. It reduces to the previous item modulo open normal
  subgroups of `K` through `ContinuousWithinAt.eventually_mk_eq` and
  `continuous_of_forall_eventually_mk_eq`.
* `MonoidHom.continuous_mul_mul_of_baireMeasurable`: for a complete metric group `G` (not assumed
  separable) with small open normal subgroups, a product of three homomorphisms `G →* K` whose
  restriction to every closed separable subgroup has the Baire property is continuous.

The proof has two steps. First, at a point `r` of the comeagre set the product is constant on
`r * Q ∩ R` for an open normal subgroup `Q`; the algebraic theorem
`MonoidHom.isNilpotent_and_mul_mul_eq_one_of_eventually`, applied on `Q` to the triple twisted at
`r` and to the filter of comeagre subsets of `Q`, shows that the product is constant on `r * Q` and
that the images of `Q` generate a nilpotent group. Second, for a fixed such `Q` and a point `g` of
local constancy, the set of `q ∈ Q` such that the product is locally constant at `g * q` is the
zero set of a polynomial map from `Q` to a nilpotent group of germs
(`MonoidHom.eventually_mul_eq_of_eventually`); it is comeagre, hence everything. The translation
between local constancy at `g * q` and this zero set is `MonoidHom.eventually_mul_mul_eq_iff`
(through `MonoidHom.apply_eq_of_mul_mul_eq`); `Subgroup.exists_mem_mul_eq_of_dense` and
`Subgroup.eventually_nhds_one_iff` handle the passage between `P` and an open subgroup. The two
steps are combined at a point `x₀` of the comeagre set: the first step gives `Q` and a nilpotent
subgroup containing the twisted images of `Q`
(`MonoidHom.exists_subgroup_isNilpotent_of_residual`) and local constancy at every point of the
comeagre set (`MonoidHom.eventually_nhds_one_mul_mul_eq_of_residual`), and
`MonoidHom.eventually_twist_mul_mul_eq_iff` transfers local constancy between the triple and the
triple twisted at `x₀`.
-/

@[expose] public section

open Filter Topology Set TopologicalSpace

/-- The filter of comeagre sets of a nonempty Baire space is nontrivial. -/
theorem residual_neBot (X : Type*) [TopologicalSpace X] [BaireSpace X] [Nonempty X] :
    (residual X).NeBot :=
  ⟨fun h => by
    have h0 : (∅ : Set X) ∈ residual X := by rw [h]; exact mem_bot
    exact (dense_of_mem_residual h0).nonempty.ne_empty rfl⟩

section Translations

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

theorem tendsto_mul_right_residual (g : G) : Tendsto (· * g) (residual G) (residual G) :=
  (Homeomorph.mulRight g).residual_map_eq.le

theorem tendsto_mul_left_residual (g : G) : Tendsto (g * ·) (residual G) (residual G) :=
  (Homeomorph.mulLeft g).residual_map_eq.le

/-- Left translation of an open subgroup into the group maps comeagre sets to comeagre sets (in
terms of preimages). -/
theorem Subgroup.tendsto_mul_coe_residual {Q : Subgroup G} (hQ : IsOpen (Q : Set G)) (g : G) :
    Tendsto (fun q : Q => g * (q : G)) (residual Q) (residual G) :=
  (tendsto_mul_left_residual g).comp
    (tendsto_residual_of_isOpenMap continuous_subtype_val hQ.isOpenMap_subtype_val)

end Translations

section Quotients

variable {X K : Type*} [TopologicalSpace X] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- A map into a topological group that is continuous within `s` at `x₀` is, modulo an open
subgroup `N`, eventually constant near `x₀` within `s`. -/
theorem ContinuousWithinAt.eventually_mk_eq {f : X → K} {s : Set X} {x₀ : X}
    (hf : ContinuousWithinAt f s x₀) {N : Subgroup K} (hN : IsOpen (N : Set K)) :
    ∀ᶠ x in 𝓝[s] x₀, (f x : K ⧸ N) = f x₀ := by
  have hN' : (fun k => (f x₀)⁻¹ * k) ⁻¹' (N : Set K) ∈ 𝓝 (f x₀) := by
    apply (continuous_const_mul _).continuousAt.preimage_mem_nhds
    show (N : Set K) ∈ 𝓝 ((f x₀)⁻¹ * f x₀)
    rw [inv_mul_cancel]
    exact hN.mem_nhds N.one_mem
  filter_upwards [hf hN'] with x hx
  exact (QuotientGroup.eq.2 hx).symm

/-- Let `K` be a topological group in which every neighbourhood of `1` contains an open normal
subgroup. A map into `K` which, modulo every open normal subgroup, is locally constant is
continuous. -/
theorem continuous_of_forall_eventually_mk_eq {f : X → K}
    (hK : ∀ O ∈ 𝓝 (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (hf : ∀ N : Subgroup K, N.Normal → IsOpen (N : Set K) →
      ∀ x₀, ∀ᶠ x in 𝓝 x₀, (f x : K ⧸ N) = f x₀) :
    Continuous f := by
  refine continuous_iff_continuousAt.2 fun x₀ => tendsto_def.2 fun O hO => ?_
  have hO' : (fun k => f x₀ * k) ⁻¹' O ∈ 𝓝 (1 : K) := by
    apply (continuous_const_mul (f x₀)).continuousAt.preimage_mem_nhds
    simpa using hO
  obtain ⟨N, hNn, hNo, hNs⟩ := hK _ hO'
  filter_upwards [hf N hNn hNo x₀] with x hx
  have h3 : f x₀ * ((f x₀)⁻¹ * f x) ∈ O := hNs (QuotientGroup.eq.1 hx.symm)
  rwa [mul_inv_cancel_left] at h3

end Quotients

namespace MonoidHom

section Twist

variable {P K : Type*} [Group P] [Group K]

/-- The first member of a triple of homomorphisms twisted at `x₀`. -/
def twistFst (a b c : P →* K) (x₀ : P) : P →* K :=
  (MulAut.conj (b x₀ * c x₀)⁻¹).toMonoidHom.comp a

/-- The second member of a triple of homomorphisms twisted at `x₀`. -/
def twistSnd (b c : P →* K) (x₀ : P) : P →* K :=
  (MulAut.conj (c x₀)⁻¹).toMonoidHom.comp b

/-- The pointwise product of a triple at `x₀ * x` is its value at `x₀` times the pointwise product
of the triple twisted at `x₀`. -/
theorem mul_mul_twist (a b c : P →* K) (x₀ x : P) :
    a (x₀ * x) * b (x₀ * x) * c (x₀ * x) =
      a x₀ * b x₀ * c x₀ * (twistFst a b c x₀ x * twistSnd b c x₀ x * c x) := by
  simp only [twistFst, twistSnd, coe_comp, MulEquiv.coe_toMonoidHom, Function.comp_apply,
    MulAut.conj_apply, map_mul, inv_inv]
  group

/-- The product of the triple twisted at `x₀` is eventually constant along `r * y` if and only if
the product of the triple is eventually constant along `x₀ * r * y`. -/
theorem eventually_twist_mul_mul_eq_iff (a b c : P →* K) (x₀ r : P) {l : Filter P} :
    (∀ᶠ y in l, twistFst a b c x₀ (r * y) * twistSnd b c x₀ (r * y) * c (r * y) =
        twistFst a b c x₀ r * twistSnd b c x₀ r * c r) ↔
      ∀ᶠ y in l, a (x₀ * r * y) * b (x₀ * r * y) * c (x₀ * r * y) =
        a (x₀ * r) * b (x₀ * r) * c (x₀ * r) :=
  eventually_congr (Eventually.of_forall fun y => by
    rw [mul_assoc x₀ r y, mul_mul_twist a b c x₀ (r * y), mul_mul_twist a b c x₀ r,
      mul_right_inj])

end Twist

section Discrete

universe v

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] {K : Type v} [Group K]

/-- If the product of three homomorphisms is `1` on a comeagre subset of an open subgroup `Q` of a
Baire group, then it is `1` on `Q` and the images of `Q` generate a nilpotent group. -/
theorem isNilpotent_and_mul_mul_eq_one_of_residual [BaireSpace P] {Q : Subgroup P}
    (hQ : IsOpen (Q : Set P)) (a b c : P →* K)
    (h : ∀ᶠ q : Q in residual Q, a q * b q * c q = 1) :
    Group.IsNilpotent ↥((a.comp Q.subtype).range ⊔ (b.comp Q.subtype).range ⊔
      (c.comp Q.subtype).range) ∧ ∀ q ∈ Q, a q * b q * c q = 1 := by
  have : BaireSpace Q := hQ.baireSpace
  have : (residual Q).NeBot := residual_neBot Q
  obtain ⟨h1, h2⟩ := isNilpotent_and_mul_mul_eq_one_of_eventually (a := a.comp Q.subtype)
    (b := b.comp Q.subtype) (c := c.comp Q.subtype) (l := residual Q) tendsto_mul_right_residual h
  exact ⟨h1, fun q hq => h2 ⟨q, hq⟩⟩

variable [BaireSpace P]
  (hP : ∀ O ∈ 𝓝 (1 : P), ∃ Q : Subgroup P, Q.Normal ∧ IsOpen (Q : Set P) ∧ (Q : Set P) ⊆ O)

include hP in
/-- At a point `r` of a comeagre set relative to which the product of three homomorphisms is
locally constant, the product is constant on `r * Q` for an open normal subgroup `Q`, and the
images of `Q` under the triple twisted at `r` generate a nilpotent group. -/
theorem exists_subgroup_of_residual (a b c : P →* K) {R : Set P} (hR : R ∈ residual P)
    (hloc : ∀ x₀ ∈ R, ∀ᶠ x in 𝓝[R] x₀, a x * b x * c x = a x₀ * b x₀ * c x₀) {r : P}
    (hr : r ∈ R) :
    ∃ Q : Subgroup P, Q.Normal ∧ IsOpen (Q : Set P) ∧
      (∀ q ∈ Q, a (r * q) * b (r * q) * c (r * q) = a r * b r * c r) ∧
      Group.IsNilpotent ↥(((twistFst a b c r).comp Q.subtype).range ⊔
        ((twistSnd b c r).comp Q.subtype).range ⊔ (c.comp Q.subtype).range) := by
  have h1 : ∀ᶠ y in 𝓝 (1 : P), r * y ∈ R → a (r * y) * b (r * y) * c (r * y) = a r * b r * c r := by
    have h0 := eventually_nhdsWithin_iff.1 (hloc r hr)
    have ht : Tendsto (fun y => r * y) (𝓝 1) (𝓝 r) := by
      simpa using (continuous_const_mul r).tendsto 1
    exact ht.eventually h0
  obtain ⟨Q, hQn, hQo, hQs⟩ := hP _ h1
  refine ⟨Q, hQn, hQo, ?_⟩
  have hres : ∀ᶠ q : Q in residual Q,
      twistFst a b c r q * twistSnd b c r q * c q = 1 := by
    filter_upwards [(Subgroup.tendsto_mul_coe_residual hQo r).eventually
      (show ∀ᶠ x in residual P, x ∈ R from hR)] with q hq
    have h2 := hQs q.2 hq
    rw [mul_mul_twist] at h2
    exact mul_left_cancel (h2.trans (mul_one _).symm)
  obtain ⟨hnil, h1'⟩ := isNilpotent_and_mul_mul_eq_one_of_residual hQo _ _ c hres
  exact ⟨fun q hq => by rw [mul_mul_twist, h1' q hq, mul_one], hnil⟩

include hP in
/-- A product of three homomorphisms which is locally constant relative to a comeagre set `R` is
locally constant (in the whole group) at every point of `R`. -/
theorem eventually_nhds_one_mul_mul_eq_of_residual (a b c : P →* K) {R : Set P}
    (hR : R ∈ residual P)
    (hloc : ∀ x₀ ∈ R, ∀ᶠ x in 𝓝[R] x₀, a x * b x * c x = a x₀ * b x₀ * c x₀) {r : P}
    (hr : r ∈ R) :
    ∀ᶠ y in 𝓝 (1 : P), a (r * y) * b (r * y) * c (r * y) = a r * b r * c r := by
  obtain ⟨Q, -, hQo, hQ, -⟩ := exists_subgroup_of_residual hP a b c hR hloc hr
  filter_upwards [hQo.mem_nhds Q.one_mem] with y hy using hQ y hy

include hP in
/-- At a point `r` of a comeagre set relative to which the product of three homomorphisms is
locally constant, there are an open normal subgroup `Q` and a nilpotent subgroup `E` containing
the images of `Q` under the second and third members of the triple twisted at `r`. -/
theorem exists_subgroup_isNilpotent_of_residual (a b c : P →* K) {R : Set P}
    (hR : R ∈ residual P)
    (hloc : ∀ x₀ ∈ R, ∀ᶠ x in 𝓝[R] x₀, a x * b x * c x = a x₀ * b x₀ * c x₀) {r : P}
    (hr : r ∈ R) :
    ∃ Q : Subgroup P, Q.Normal ∧ IsOpen (Q : Set P) ∧ ∃ E : Subgroup K, Group.IsNilpotent E ∧
      (∀ q ∈ Q, twistSnd b c r q ∈ E) ∧ ∀ q ∈ Q, c q ∈ E := by
  obtain ⟨Q, hQn, hQo, -, hnil⟩ := exists_subgroup_of_residual hP a b c hR hloc hr
  exact ⟨Q, hQn, hQo, _, hnil,
    fun q hq => (le_sup_right.trans le_sup_left : ((twistSnd b c r).comp Q.subtype).range ≤ _)
      (mem_range.2 ⟨⟨q, hq⟩, rfl⟩),
    fun q hq => (le_sup_right : (c.comp Q.subtype).range ≤ _) (mem_range.2 ⟨⟨q, hq⟩, rfl⟩)⟩

omit [TopologicalSpace P] [IsTopologicalGroup P] [BaireSpace P] in
/-- The algebraic identity behind `eventually_mul_mul_eq_of_isNilpotent`. -/
private theorem key_iff (a b c : P →* K) (g q y : P)
    (hy : a y = b g * (b y * (c g * c y * (c g)⁻¹))⁻¹ * (b g)⁻¹) :
    a (g * q * y) * b (g * q * y) * c (g * q * y) = a (g * q) * b (g * q) * c (g * q) ↔
      b (q * y) * c (g * (q * y) * g⁻¹) = b y * c (g * y * g⁻¹) * (b q * c (g * q * g⁻¹)) := by
  have eX : b (q * y) * c (g * (q * y) * g⁻¹) =
      b y * (c g * c y * (c g)⁻¹) * (a g * a q * b g)⁻¹ *
        (a (g * q * y) * b (g * q * y) * c (g * q * y)) * (c g)⁻¹ := by
    simp only [map_mul, map_inv]
    rw [hy]
    group
  have eY : b y * c (g * y * g⁻¹) * (b q * c (g * q * g⁻¹)) =
      b y * (c g * c y * (c g)⁻¹) * (a g * a q * b g)⁻¹ *
        (a (g * q) * b (g * q) * c (g * q)) * (c g)⁻¹ := by
    simp only [map_mul, map_inv]
    group
  rw [eX, eY, mul_left_inj, mul_right_inj]

omit [BaireSpace P] in
/-- If `R` is dense in a topological group and `Q` is an open subgroup, every element is `g * q`
with `g ∈ R` and `q ∈ Q`. -/
theorem _root_.Subgroup.exists_mem_mul_eq_of_dense {Q : Subgroup P} (hQ : IsOpen (Q : Set P))
    {R : Set P} (hR : Dense R) (h : P) : ∃ g ∈ R, ∃ q ∈ Q, g * q = h := by
  obtain ⟨g, hg, hgR⟩ := hR.inter_open_nonempty _
    (hQ.preimage (continuous_const_mul h⁻¹)) ⟨h, by simp [one_mem]⟩
  refine ⟨g, hgR, g⁻¹ * h, ?_, by group⟩
  simpa [mul_inv_rev] using Q.inv_mem hg

omit [IsTopologicalGroup P] [BaireSpace P] in
/-- For an open subgroup `Q`, a property holds near `1` in `Q` if and only if it holds near `1` in
the ambient group. -/
theorem _root_.Subgroup.eventually_nhds_one_iff {Q : Subgroup P} (hQ : IsOpen (Q : Set P))
    {p : P → Prop} : (∀ᶠ y : Q in 𝓝 1, p y) ↔ ∀ᶠ y in 𝓝 (1 : P), p y := by
  rw [← map_nhds_subtype_coe_eq_nhds Q.one_mem (hQ.mem_nhds Q.one_mem), eventually_map]
  rfl

omit [TopologicalSpace P] [IsTopologicalGroup P] [BaireSpace P] in
/-- If the product of three homomorphisms takes the same value at `g * y` and at `g`, then `a y`
is determined by `b` and `c` at `g` and `y`. -/
theorem apply_eq_of_mul_mul_eq (a b c : P →* K) {g y : P}
    (hy : a (g * y) * b (g * y) * c (g * y) = a g * b g * c g) :
    a y = b g * (b y * (c g * c y * (c g)⁻¹))⁻¹ * (b g)⁻¹ := by
  simp only [map_mul] at hy
  calc a y = (a g)⁻¹ * (a g * a y * (b g * b y) * (c g * c y)) *
        (b g * b y * (c g * c y))⁻¹ := by group
    _ = b g * (b y * (c g * c y * (c g)⁻¹))⁻¹ * (b g)⁻¹ := by rw [hy]; group

omit [TopologicalSpace P] [IsTopologicalGroup P] [BaireSpace P] in
/-- If the product of three homomorphisms is eventually constant along `g * y` (for `y` along a
filter `l`), then for every `q` it is eventually constant along `g * q * y` if and only if
`b (q * y) * c (g * (q * y) * g⁻¹)` eventually splits as a product of the values at `y` and `q`. -/
theorem eventually_mul_mul_eq_iff (a b c : P →* K) {l : Filter P} {g : P}
    (hg : ∀ᶠ y in l, a (g * y) * b (g * y) * c (g * y) = a g * b g * c g) (q : P) :
    (∀ᶠ y in l, a (g * q * y) * b (g * q * y) * c (g * q * y) = a (g * q) * b (g * q) * c (g * q)) ↔
      ∀ᶠ y in l, b (q * y) * c (g * (q * y) * g⁻¹) =
        b y * c (g * y * g⁻¹) * (b q * c (g * q * g⁻¹)) :=
  eventually_congr (hg.mono fun y hy => key_iff a b c g q y (apply_eq_of_mul_mul_eq a b c hy))

/-- Let `Q` be an open normal subgroup of a Baire group `P` and `a b c : P →* K` homomorphisms such
that `b` and `c` map `Q` into a nilpotent subgroup `E` of `K`. If the pointwise product
`a * b * c` is locally constant at every point of a comeagre set, it is locally constant
everywhere. -/
theorem eventually_mul_mul_eq_of_isNilpotent {Q : Subgroup P} (hQn : Q.Normal)
    (hQo : IsOpen (Q : Set P)) (a b c : P →* K) (E : Subgroup K) [Group.IsNilpotent E]
    (hb : ∀ q ∈ Q, b q ∈ E) (hc : ∀ q ∈ Q, c q ∈ E) {R : Set P} (hR : R ∈ residual P)
    (hloc : ∀ r ∈ R, ∀ᶠ y in 𝓝 (1 : P), a (r * y) * b (r * y) * c (r * y) = a r * b r * c r)
    (h : P) : ∀ᶠ y in 𝓝 (1 : P), a (h * y) * b (h * y) * c (h * y) = a h * b h * c h := by
  obtain ⟨g, hgR, q₁, hq₁, rfl⟩ := Q.exists_mem_mul_eq_of_dense hQo (dense_of_mem_residual hR) h
  have : BaireSpace Q := hQo.baireSpace
  have : (residual Q).NeBot := residual_neBot Q
  let β : Q →* E := (b.comp Q.subtype).codRestrict E fun q => hb q q.2
  let γ : Q →* E := ((c.comp (MulAut.conj g).toMonoidHom).comp Q.subtype).codRestrict E
    fun q => hc _ (hQn.conj_mem q q.2 g)
  -- for comeagrely many `q` the identity of the germ lemma holds near `1`
  have hlarge : ∀ᶠ q : Q in residual Q, ∀ᶠ y : Q in 𝓝 (1 : Q),
      β (q * y) * γ (q * y) = β y * γ y * (β q * γ q) := by
    filter_upwards [(Subgroup.tendsto_mul_coe_residual hQo g).eventually
      (show ∀ᶠ x in residual P, x ∈ R from hR)] with q hq
    exact ((Q.eventually_nhds_one_iff hQo).2 ((eventually_mul_mul_eq_iff a b c (hloc g hgR) q).1
      (hloc _ hq))).mono fun y hy => Subtype.ext hy
  have hall := eventually_mul_eq_of_eventually (β := β) (γ := γ) (n := 𝓝 (1 : Q))
    (l := residual Q) tendsto_mul_right_residual hlarge ⟨q₁, hq₁⟩
  exact (eventually_mul_mul_eq_iff a b c (hloc g hgR) q₁).2
    ((Q.eventually_nhds_one_iff hQo).1 (hall.mono fun y hy => congrArg Subtype.val hy))

include hP in
/-- **Three homomorphisms into a discrete group.** Let `P` be a Baire topological group in which
every neighbourhood of `1` contains an open normal subgroup, and let `a b c : P →* K` be
homomorphisms into an arbitrary group. If the pointwise product `a * b * c` is locally constant
relative to a comeagre set `R`, then it is locally constant. -/
theorem eventually_mul_mul_eq_of_residual (a b c : P →* K) {R : Set P} (hR : R ∈ residual P)
    (hloc : ∀ x₀ ∈ R, ∀ᶠ x in 𝓝[R] x₀, a x * b x * c x = a x₀ * b x₀ * c x₀) (h : P) :
    ∀ᶠ y in 𝓝 (1 : P), a (h * y) * b (h * y) * c (h * y) = a h * b h * c h := by
  have : Nonempty P := ⟨1⟩
  obtain ⟨x₀, hx₀⟩ : R.Nonempty := (dense_of_mem_residual hR).nonempty
  obtain ⟨Q, hQn, hQo, E, hE, hb, hc⟩ :=
    exists_subgroup_isNilpotent_of_residual hP a b c hR hloc hx₀
  have hfin := eventually_mul_mul_eq_of_isNilpotent hQn hQo (twistFst a b c x₀)
    (twistSnd b c x₀) c E hb hc (R := (x₀ * ·) ⁻¹' R) (tendsto_mul_left_residual x₀ hR)
    (fun r hr => (eventually_twist_mul_mul_eq_iff a b c x₀ r).2
      (eventually_nhds_one_mul_mul_eq_of_residual hP a b c hR hloc hr)) (x₀⁻¹ * h)
  simpa only [eventually_twist_mul_mul_eq_iff, mul_inv_cancel_left] using hfin

end Discrete

section Continuous

variable {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P] [BaireSpace P]
  {K : Type*} [Group K] [TopologicalSpace K] [IsTopologicalGroup K]

/-- **Three homomorphisms, small open normal subgroups.** Let `P` be a Baire topological group and
`K` a topological group, in both of which every neighbourhood of `1` contains an open normal
subgroup, and let `a b c : P →* K` be arbitrary homomorphisms. If the pointwise product
`a * b * c` is continuous on a comeagre set, it is continuous. -/
theorem continuous_mul_mul_of_continuousOn_residual
    (hP : ∀ O ∈ 𝓝 (1 : P), ∃ Q : Subgroup P, Q.Normal ∧ IsOpen (Q : Set P) ∧ (Q : Set P) ⊆ O)
    (hK : ∀ O ∈ 𝓝 (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (a b c : P →* K) {C : Set P} (hC : C ∈ residual P)
    (hcont : ContinuousOn (fun x => a x * b x * c x) C) :
    Continuous fun x => a x * b x * c x := by
  refine continuous_of_forall_eventually_mk_eq hK fun N hNn hNo h => ?_
  have hloc : ∀ x₀ ∈ C, ∀ᶠ x in 𝓝[C] x₀,
      ((QuotientGroup.mk' N).comp a) x * ((QuotientGroup.mk' N).comp b) x *
        ((QuotientGroup.mk' N).comp c) x =
      ((QuotientGroup.mk' N).comp a) x₀ * ((QuotientGroup.mk' N).comp b) x₀ *
        ((QuotientGroup.mk' N).comp c) x₀ := fun x₀ hx₀ =>
    ((hcont x₀ hx₀).eventually_mk_eq hNo).mono fun x hx => by simpa using hx
  rw [← map_mul_left_nhds_one h, eventually_map]
  filter_upwards [eventually_mul_mul_eq_of_residual hP _ _ _ hC hloc h] with y hy
  simpa using hy

end Continuous

end MonoidHom

section Reduction

variable {G : Type*} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]
  {K : Type*} [Group K] [PseudoMetricSpace K] [IsTopologicalGroup K]

/-- **Three homomorphisms, complete metric groups with small open normal subgroups.** Let `G` be a
complete metric group, not assumed separable, in which every neighbourhood of `1` contains an open
normal subgroup, and let `K` be a group with a pseudometric group topology with the same property.
A pointwise product of three homomorphisms `G →* K` is continuous if its restriction to every
closed separable subgroup has the Baire property. Nothing is assumed about the homomorphisms
themselves. -/
theorem MonoidHom.continuous_mul_mul_of_baireMeasurable
    (hG : ∀ O ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ O)
    (hK : ∀ O ∈ 𝓝 (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (a b c : G →* K)
    (hU : ∀ S : Subgroup G, IsClosed (S : Set G) → IsSeparable (S : Set G) →
      ∀ O : Set K, IsOpen O → BaireMeasurableSet ((fun x : S => a x * b x * c x) ⁻¹' O)) :
    Continuous fun x => a x * b x * c x :=
  continuous_of_baireMeasurable_of_forall_separable_subgroup hU fun S hSc _ C hC hCc => by
    have : CompleteSpace S := hSc.completeSpace_coe
    refine MonoidHom.continuous_mul_mul_of_continuousOn_residual ?_ hK (a.comp S.subtype)
      (b.comp S.subtype) (c.comp S.subtype) hC hCc
    intro O hO
    obtain ⟨O', hO', hOO'⟩ := mem_nhds_subtype _ _ _ |>.1 hO
    obtain ⟨N, hNn, hNo, hNs⟩ := hG O' hO'
    exact ⟨N.subgroupOf S, inferInstance, hNo.preimage continuous_subtype_val,
      fun x hx => hOO' (hNs hx)⟩

end Reduction

section Continuum

open Cardinal

universe u

variable {G : Type u} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]
  {K : Type*} [Group K] [PseudoMetricSpace K] [IsTopologicalGroup K]

/-- A pointwise product of three homomorphisms from a complete metric group with at most continuum
many elements and with small open normal subgroups to a group with a pseudometric topology and
small open normal subgroups is continuous if it has the Baire property. Neither group is assumed
separable, and nothing is assumed about the homomorphisms themselves. -/
theorem MonoidHom.continuous_mul_mul_of_baireMeasurable_of_mk_le_continuum (hG : #G ≤ 𝔠)
    (hG' : ∀ O ∈ 𝓝 (1 : G), ∃ N : Subgroup G, N.Normal ∧ IsOpen (N : Set G) ∧ (N : Set G) ⊆ O)
    (hK : ∀ O ∈ 𝓝 (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (a b c : G →* K)
    (hU : ∀ O : Set K, IsOpen O → BaireMeasurableSet ((fun x => a x * b x * c x) ⁻¹' O)) :
    Continuous fun x => a x * b x * c x := by
  obtain ⟨C, hC, hCc⟩ := exists_mem_residual_continuousOn_of_mk_le_continuum hG hU
  exact MonoidHom.continuous_mul_mul_of_continuousOn_residual hG' hK a b c hC hCc

end Continuum
