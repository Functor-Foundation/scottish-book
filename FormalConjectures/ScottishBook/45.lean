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

public import FormalConjecturesUtil

/-!
# Scottish Book Problem 45 (Banach)

*References:*
- R. D. Mauldin (ed.), *The Scottish Book*, Birkhäuser (1981; 2nd ed. 2015), Problem 45 and its
  commentary.
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 45.
-/

@[expose] public section

namespace ScottishBook45

variable {G : Type} [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompleteSpace G]
  [TopologicalSpace.SeparableSpace G] [MeasurableSpace G] [BorelSpace G]

/-- The pointwise product `x ↦ U₁(x) U₂(x) ⋯ Uₙ(x)` of maps `G → G`. -/
def prodMap {n : ℕ} (U : Fin n → G →* G) (x : G) : G := (List.ofFn fun i ↦ U i x).prod

/--
Let `G` be a complete metric non-abelian group and `U₁, …, Uₙ` homomorphisms of `G` into itself.
If `U(x) = U₁(x) U₂(x) ⋯ Uₙ(x)` is of a Baire class, must it be continuous? (The original adds:
"This statement is true for `n = 2`.")

Mauldin's 1981 commentary: true for `n = 1` (a homomorphism with the Baire property is
continuous; `variants.n_eq_one`), "I have been unable to locate a proof for `n = 2`". We assume
`G` separable (Polish), so that "of a Baire class" can be read as Borel measurable; the
homomorphisms `Uᵢ` themselves are not assumed measurable. For abelian `G` the product is a
homomorphism and the case `n = 1` applies.

Under this reading the answer is "yes" for every `n`: `T = (U₁, …, Uₙ)` is a homomorphism into
`Gⁿ`, the product is `μ ∘ T` with `μ` the (continuous) multiplication map on the closure `H` of the
range of `T`, the relation "`μ (a h b) = μ (a h' b)` for all `a, b ∈ H`" is a closed congruence on
`H`, and Lusin's separation theorem together with Pettis' lemma give continuity of `T` modulo this
congruence. A formal proof is in `Funktor/Open/P45`. We have not found this argument in the
literature; the non-separable case is not covered.
-/
@[category research solved, AMS 22 54]
theorem scottish_book_45 (n : ℕ) (U : Fin n → G →* G) (hU : Measurable (prodMap U)) :
    Continuous (prodMap U) := by
  sorry

/-- The case `n = 1`: a Borel measurable homomorphism of a Polish group into itself is continuous
(Banach, Pettis). -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.n_eq_one (U : G →* G) (hU : Measurable U) : Continuous U := by
  sorry

/-- Variant with the Baire property in place of Borel measurability (Banach's "condition de
Baire"): if the preimage of every open set under the pointwise product has the Baire property, the
product is continuous. This implies the Borel version. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.baire_property (n : ℕ) (U : Fin n → G →* G)
    (hU : ∀ V : Set G, IsOpen V → BaireMeasurableSet (prodMap U ⁻¹' V)) :
    Continuous (prodMap U) := by
  sorry

/-- The case `n = 2` (Banach's remark "This statement is true for `n = 2`") in a complete metric
group that need not be separable. "Of a Baire class" is used only through its consequence that the
map is continuous on a comeagre set. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.n_eq_two {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] (U₁ U₂ : K →* K) (C : Set K) (hC : C ∈ residual K)
    (hU : ContinuousOn (fun x ↦ U₁ x * U₂ x) C) : Continuous fun x ↦ U₁ x * U₂ x := by
  sorry

/-- The case of a nilpotent group, for every `n`, in a complete metric group that need not be
separable. As in `variants.n_eq_two`, "of a Baire class" is used only through its consequence that
the map is continuous on a comeagre set. The pointwise product of homomorphisms into a nilpotent
group is a polynomial map in the sense of Leibman (Israel J. Math. 129 (2002)), and a polynomial map
that is continuous on a comeagre set is continuous. For Polish groups the continuity of Baire
measurable polynomial maps is due to Rosendal (arXiv:2502.01581); the proof in
`Funktor/Open/P45/Nilpotent.lean` needs no separability and also covers homomorphisms into an
arbitrary topological group whose values lie in a nilpotent subgroup. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] [Group.IsNilpotent K] (n : ℕ) (U : Fin n → K →* K)
    (C : Set K) (hC : C ∈ residual K)
    (hU : ContinuousOn (fun x ↦ (List.ofFn fun i ↦ U i x).prod) C) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case `n = 2` in the wording of the entry, in a complete metric group that need not be
separable: if the pointwise product of two homomorphisms is Borel measurable (in particular, if it
is of some Baire class), it is continuous. Compared with `variants.n_eq_two`, the hypothesis is
Borel measurability on the whole group instead of continuity on a comeagre set. The proof
restricts the product to the closed subgroup generated by a convergent sequence and its limit,
which is a Polish group; a Borel map from a Polish space to a metric space has separable range,
hence is continuous on a comeagre set, and `variants.n_eq_two` (for homomorphisms from the
subgroup) applies. A formal proof is in `Funktor/Open/P45/Borel.lean`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.n_eq_two_borel {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K] (U₁ U₂ : K →* K)
    (hU : Measurable fun x ↦ U₁ x * U₂ x) : Continuous fun x ↦ U₁ x * U₂ x := by
  sorry

/-- The case of a nilpotent group in the wording of the entry, for every `n`, in a complete metric
group that need not be separable: if the pointwise product of `n` homomorphisms is Borel
measurable, it is continuous. Compared with `variants.nilpotent`, the hypothesis is Borel
measurability on the whole group instead of continuity on a comeagre set; the reduction is the
same as in `variants.n_eq_two_borel`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_borel {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K]
    [Group.IsNilpotent K] (n : ℕ) (U : Fin n → K →* K)
    (hU : Measurable fun x ↦ (List.ofFn fun i ↦ U i x).prod) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case `n = 2` in a complete metric group that need not be separable, for a product with the
Baire property in a restricted sense: for every closed separable subgroup `S` of `K`, the
restriction of the product to `S` has the Baire property in `S`. This holds when the product is
Borel (`variants.n_eq_two_borel` is a special case) and, more generally, when it has the Baire
property in the restricted sense of Kuratowski, for instance when it is measurable with respect to
the Souslin sets. It does not follow from the Baire property on `K` alone, since a closed separable
subgroup of a non-separable group may be meagre; for the unrestricted Baire property the question
is tied to Kuratowski's problem on maps into non-separable metric spaces. The proof is that of
`variants.n_eq_two_borel`, with the following theorem of ZFC in place of the separability of the
range of a Borel map: a map with the Baire property from a Polish space to a metric space is
continuous on a comeagre set (a Polish space has no Kuratowski partition; this is a special case
of a theorem of Emeryk, Frankiewicz and Kulpa, Bull. Acad. Polon. Sci. 27 (1979), as quoted by
Grzegorek and Labuda, Colloq. Math. 155 (2019), Theorem 1.2). A formal proof is in
`Funktor/Open/P45/Baire.lean`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.n_eq_two_baire_restricted {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] (U₁ U₂ : K →* K)
    (hU : ∀ S : Subgroup K, IsClosed (S : Set K) → TopologicalSpace.IsSeparable (S : Set K) →
      ∀ O : Set K, IsOpen O → BaireMeasurableSet ((fun x : S ↦ U₁ x * U₂ x) ⁻¹' O)) :
    Continuous fun x ↦ U₁ x * U₂ x := by
  sorry

/-- The case of a nilpotent group, for every `n`, in a complete metric group that need not be
separable, for a product with the Baire property in the restricted sense of
`variants.n_eq_two_baire_restricted`: for every closed separable subgroup `S` of `K`, the
restriction of the product to `S` has the Baire property in `S`. `variants.nilpotent_borel` is a
special case. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_baire_restricted {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] [Group.IsNilpotent K] (n : ℕ) (U : Fin n → K →* K)
    (hU : ∀ S : Subgroup K, IsClosed (S : Set K) → TopologicalSpace.IsSeparable (S : Set K) →
      ∀ O : Set K, IsOpen O →
        BaireMeasurableSet ((fun x : S ↦ (List.ofFn fun i ↦ U i x).prod) ⁻¹' O)) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case `n = 2` in a complete metric group with at most continuum many elements
(equivalently, of density at most the continuum), not assumed separable, for a product with the
Baire property on the whole group: if the preimage of every open set under `x ↦ U₁(x) U₂(x)` has
the Baire property in `K`, the product is continuous. Compared with
`variants.n_eq_two_baire_restricted`, the Baire property is assumed on `K` only, at the price of
the bound on the cardinality. The proof: a complete metric space with at most continuum many
points has no Kuratowski partition (the theorem of Emeryk, Frankiewicz and Kulpa, Bull. Acad.
Polon. Sci. 27 (1979), in the metric case; we know its statement from Grzegorek and Labuda,
Colloq. Math. 155 (2019), Theorem 1.2, and prove it by the argument used for Polish spaces), so
a map with the Baire property from such a space to a metric space is continuous on a comeagre set,
and `variants.n_eq_two` applies. A formal proof is in `Funktor/Open/P45/Baire.lean`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.n_eq_two_baire_continuum {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] (hK : Cardinal.mk K ≤ Cardinal.continuum)
    (U₁ U₂ : K →* K)
    (hU : ∀ O : Set K, IsOpen O → BaireMeasurableSet ((fun x ↦ U₁ x * U₂ x) ⁻¹' O)) :
    Continuous fun x ↦ U₁ x * U₂ x := by
  sorry

/-- The case of a nilpotent group, for every `n`, in a complete metric group with at most
continuum many elements that need not be separable, for a product with the Baire property on the
whole group, as in `variants.n_eq_two_baire_continuum`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_baire_continuum {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] [Group.IsNilpotent K]
    (hK : Cardinal.mk K ≤ Cardinal.continuum) (n : ℕ) (U : Fin n → K →* K)
    (hU : ∀ O : Set K, IsOpen O →
      BaireMeasurableSet ((fun x ↦ (List.ofFn fun i ↦ U i x).prod) ⁻¹' O)) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case `n = 3` in a complete metric group, not assumed separable and not assumed nilpotent,
in which every neighbourhood of the identity contains an open normal subgroup (for instance a
closed subgroup of a countable product of discrete groups, with a complete compatible metric), for
a product with the Baire property in the restricted sense of `variants.n_eq_two_baire_restricted`:
for every closed separable subgroup `S` of `K`, the restriction of the product to `S` has the
Baire property in `S`. Nothing is assumed about the three homomorphisms. The proof: modulo an open
normal subgroup the product is a product of three homomorphisms into a discrete group; on a closed
separable subgroup it is locally constant at the points of a comeagre set; an algebraic lemma (if
a product of three homomorphisms is trivial on a comeagre subset of an open subgroup `Q`, it is
trivial on `Q` and the three images of `Q` generate a nilpotent group) and the fact that a
polynomial map into a nilpotent group of germs which vanishes on a comeagre set vanishes
identically then give local constancy everywhere. A formal proof is in
`Funktor/Open/P45/Three.lean`. For `n ≥ 4` the algebraic lemma has no analogue (groups of
exponent `4` need not be nilpotent). -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.three_baire_restricted {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K]
    (hK : ∀ O ∈ nhds (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (U₁ U₂ U₃ : K →* K)
    (hU : ∀ S : Subgroup K, IsClosed (S : Set K) → TopologicalSpace.IsSeparable (S : Set K) →
      ∀ O : Set K, IsOpen O → BaireMeasurableSet ((fun x : S ↦ U₁ x * U₂ x * U₃ x) ⁻¹' O)) :
    Continuous fun x ↦ U₁ x * U₂ x * U₃ x := by
  sorry

/-- The case `n = 3` in the wording of the entry, in a complete metric group, not assumed
separable and not assumed nilpotent, in which every neighbourhood of the identity contains an open
normal subgroup: if the pointwise product of three homomorphisms is Borel measurable, it is
continuous. A special case of `variants.three_baire_restricted`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.three_borel {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K]
    (hK : ∀ O ∈ nhds (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (U₁ U₂ U₃ : K →* K) (hU : Measurable fun x ↦ U₁ x * U₂ x * U₃ x) :
    Continuous fun x ↦ U₁ x * U₂ x * U₃ x := by
  sorry

/-- The case `n = 3` in a complete metric group with at most continuum many elements, not assumed
separable or nilpotent, in which every neighbourhood of the identity contains an open normal
subgroup, for a product with the Baire property on the whole group, as in
`variants.n_eq_two_baire_continuum`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.three_baire_continuum {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] (hcard : Cardinal.mk K ≤ Cardinal.continuum)
    (hK : ∀ O ∈ nhds (1 : K), ∃ N : Subgroup K, N.Normal ∧ IsOpen (N : Set K) ∧ (N : Set K) ⊆ O)
    (U₁ U₂ U₃ : K →* K)
    (hU : ∀ O : Set K, IsOpen O → BaireMeasurableSet ((fun x ↦ U₁ x * U₂ x * U₃ x) ⁻¹' O)) :
    Continuous fun x ↦ U₁ x * U₂ x * U₃ x := by
  sorry

/-- The case of a complete metric group, not assumed separable and not assumed nilpotent, with a
nilpotent normal subgroup `N` of countable index (for instance the product of a nilpotent
complete metric group with a countable discrete group, or the group of the maps `x ↦ ±x + a` of a
Banach space), for every `n`. As in `variants.nilpotent`, which is the case `N = K`, "of a Baire
class" is used only through its consequence that the map is continuous on a comeagre set. The
subgroup `N` need not be closed. The proof: the homomorphisms map a subgroup `S` of countable
index into `N`; `S` is not meagre; on every coset of `S` the product is a pointwise product of
constants and of homomorphisms `S → N`, hence a polynomial map in the sense of Leibman, of degree
at most the nilpotency class of `N`; and the proof that a polynomial map which is continuous on a
comeagre set is continuous still works when differences and translations are taken in a non-meagre
subgroup only. A formal proof is in `Funktor/Open/P45/NilpotentByCountable.lean`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_by_countable {K : Type} [Group K] [MetricSpace K]
    [IsTopologicalGroup K] [CompleteSpace K] (N : Subgroup K) [N.Normal] [Group.IsNilpotent N]
    [Countable (K ⧸ N)] (n : ℕ) (U : Fin n → K →* K) (C : Set K) (hC : C ∈ residual K)
    (hU : ContinuousOn (fun x ↦ (List.ofFn fun i ↦ U i x).prod) C) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case of a complete metric group with a nilpotent normal subgroup of countable index in the
wording of the entry, for every `n`, in a group that need not be separable or nilpotent: if the
pointwise product of `n` homomorphisms is Borel measurable, it is continuous. Compared with
`variants.nilpotent_by_countable`, the hypothesis is Borel measurability on the whole group instead
of continuity on a comeagre set; the reduction is the same as in `variants.n_eq_two_borel`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_by_countable_borel {K : Type} [Group K]
    [MetricSpace K] [IsTopologicalGroup K] [CompleteSpace K] [MeasurableSpace K] [BorelSpace K]
    (N : Subgroup K) [N.Normal] [Group.IsNilpotent N] [Countable (K ⧸ N)] (n : ℕ)
    (U : Fin n → K →* K) (hU : Measurable fun x ↦ (List.ofFn fun i ↦ U i x).prod) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case of a complete metric group with a nilpotent normal subgroup of countable index, for
every `n`, in a group that need not be separable or nilpotent, for a product with the Baire
property in the restricted sense of `variants.n_eq_two_baire_restricted`: for every closed
separable subgroup `S` of `K`, the restriction of the product to `S` has the Baire property in
`S`. `variants.nilpotent_by_countable_borel` is a special case. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_by_countable_baire_restricted {K : Type} [Group K]
    [MetricSpace K] [IsTopologicalGroup K] [CompleteSpace K] (N : Subgroup K) [N.Normal]
    [Group.IsNilpotent N] [Countable (K ⧸ N)] (n : ℕ) (U : Fin n → K →* K)
    (hU : ∀ S : Subgroup K, IsClosed (S : Set K) → TopologicalSpace.IsSeparable (S : Set K) →
      ∀ O : Set K, IsOpen O →
        BaireMeasurableSet ((fun x : S ↦ (List.ofFn fun i ↦ U i x).prod) ⁻¹' O)) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

/-- The case of a complete metric group with at most continuum many elements and a nilpotent
normal subgroup of countable index, for every `n`, in a group that need not be separable or
nilpotent, for a product with the Baire property on the whole group, as in
`variants.n_eq_two_baire_continuum`. -/
@[category research solved, AMS 22 54]
theorem scottish_book_45.variants.nilpotent_by_countable_baire_continuum {K : Type} [Group K]
    [MetricSpace K] [IsTopologicalGroup K] [CompleteSpace K]
    (hK : Cardinal.mk K ≤ Cardinal.continuum) (N : Subgroup K) [N.Normal] [Group.IsNilpotent N]
    [Countable (K ⧸ N)] (n : ℕ) (U : Fin n → K →* K)
    (hU : ∀ O : Set K, IsOpen O →
      BaireMeasurableSet ((fun x ↦ (List.ofFn fun i ↦ U i x).prod) ⁻¹' O)) :
    Continuous fun x ↦ (List.ofFn fun i ↦ U i x).prod := by
  sorry

end ScottishBook45
