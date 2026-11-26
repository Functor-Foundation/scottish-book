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

public import FormalConjecturesForMathlib.GroupTheory.Nilpotent.LowerCentralSeries
public import Mathlib.Tactic.Group

/-!
# Polynomial maps between groups

A map `φ : G → H` between groups is *polynomial of degree at most `d`* (Leibman) if it becomes
trivial after `d + 1` applications of the difference operators
`D_h φ = fun x ↦ (φ x)⁻¹ * φ (x * h)`.
Maps of degree at most `0` are the constant maps, and every homomorphism has degree at most `1`.

For a filtration `F : ℕ → Subgroup H` (antitone, with `⁅F i, F j⁆ ≤ F (i + j)`), a map `φ` is
*polynomial with respect to `F` shifted by `m`* if every iterated difference of `φ` of order `l`
takes values in `F (m + l)`. We prove the Lazard–Leibman theorem for filtrations of finite length:
these maps are closed under pointwise products and inverses. Applied to the lower central series of
a nilpotent group of class `c`, this shows that a pointwise product of finitely many homomorphisms
into such a group is a polynomial map of degree at most `c`.

## Main definitions and statements

* `Group.IsPolynomialMapOfDegreeLE d φ`: `φ` is polynomial of degree at most `d`.
* `Group.IsFilteredPolynomialMap F m φ`: all iterated differences of order `l` of `φ` take values
  in `F (m + l)`.
* `Group.IsFilteredPolynomialMap.mul`, `Group.IsFilteredPolynomialMap.inv`: the Lazard–Leibman
  theorem.
* `Group.IsFilteredPolynomialMap.mul_of_closed`, `Group.IsFilteredPolynomialMap.inv_of_closed`,
  `Group.IsFilteredPolynomialMap.commutator_of_closed`,
  `Group.IsFilteredPolynomialMap.conj_of_closed`,
  `Group.IsFilteredPolynomialMap.conj_inv_of_closed`: the inductive steps of its proof, used in
  `Group.IsFilteredPolynomialMap.closed_of_forall_gt`.
* `MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn`: a pointwise product of homomorphisms into a
  nilpotent group `H` is polynomial of degree at most `Group.nilpotencyClass H`.
* `MonoidHom.isPolynomialMapOfDegreeLE_prod_ofFn_of_mem`: the same when the homomorphisms take
  values in a nilpotent subgroup of the target.

## References

* A. Leibman, *Polynomial mappings of groups*, Israel J. Math. 129 (2002), 29–60.
* B. Green, T. Tao, *The quantitative behaviour of polynomial orbits on nilmanifolds*,
  Ann. of Math. 175 (2012), Section 6 (the Lazard–Leibman theorem for filtered groups).
-/

@[expose] public section

open scoped commutatorElement

namespace Group

variable {G H : Type*} [Group G] [Group H]

/-- `φ : G → H` is a polynomial map of degree at most `d` in the sense of Leibman: degree at
most `0` means constant, and degree at most `d + 1` means that every difference
`fun x ↦ (φ x)⁻¹ * φ (x * h)` has degree at most `d`. -/
def IsPolynomialMapOfDegreeLE : ℕ → (G → H) → Prop
  | 0, φ => ∀ x y, φ x = φ y
  | d + 1, φ => ∀ h, IsPolynomialMapOfDegreeLE d fun x => (φ x)⁻¹ * φ (x * h)

@[simp]
theorem isPolynomialMapOfDegreeLE_zero {φ : G → H} :
    IsPolynomialMapOfDegreeLE 0 φ ↔ ∀ x y, φ x = φ y := Iff.rfl

theorem isPolynomialMapOfDegreeLE_succ {d : ℕ} {φ : G → H} :
    IsPolynomialMapOfDegreeLE (d + 1) φ ↔
      ∀ h, IsPolynomialMapOfDegreeLE d fun x => (φ x)⁻¹ * φ (x * h) := Iff.rfl

/-- Composing a polynomial map with a homomorphism on the left gives a polynomial map. -/
theorem IsPolynomialMapOfDegreeLE.monoidHom_comp {K : Type*} [Group K] (g : H →* K) {d : ℕ}
    {φ : G → H} (hφ : IsPolynomialMapOfDegreeLE d φ) :
    IsPolynomialMapOfDegreeLE d fun x => g (φ x) := by
  induction d generalizing φ with
  | zero => exact fun x y => congrArg g (hφ x y)
  | succ d ih =>
    intro h
    simpa using ih (hφ h)

/-! ### Difference operators -/

/-- The difference operator `D_h φ = fun x ↦ (φ x)⁻¹ * φ (x * h)`. -/
def diff (h : G) (φ : G → H) : G → H := fun x => (φ x)⁻¹ * φ (x * h)

/-- Iterated differences: `iterDiff [h₁, …, hₗ] φ = D_{hₗ} (⋯ (D_{h₁} φ))`. -/
def iterDiff : List G → (G → H) → G → H
  | [], φ => φ
  | h :: l, φ => iterDiff l (diff h φ)

theorem diff_one (h : G) : diff h (1 : G → H) = 1 := by
  funext x; simp [diff]

theorem iterDiff_one (l : List G) : iterDiff l (1 : G → H) = 1 := by
  induction l with
  | nil => rfl
  | cons h l ih => change iterDiff l (diff h 1) = 1; rw [diff_one, ih]

theorem diff_mul (h : G) (φ ψ : G → H) :
    diff h (φ * ψ) = ψ⁻¹ * diff h φ * ψ * diff h ψ := by
  funext x; simp only [diff, Pi.mul_apply, Pi.inv_apply]; group

theorem diff_inv (h : G) (φ : G → H) : diff h φ⁻¹ = φ * (diff h φ)⁻¹ * φ⁻¹ := by
  funext x; simp only [diff, Pi.mul_apply, Pi.inv_apply]; group

theorem diff_commutator (h : G) (φ ψ : G → H) :
    diff h (fun x => ⁅φ x, ψ x⁆) =
      ψ * (φ * (ψ⁻¹ * (fun x => ⁅diff h φ x, ψ (x * h)⁆) * ψ) * φ⁻¹) * ψ⁻¹ *
        (ψ * (fun x => ⁅φ x, diff h ψ x⁆) * ψ⁻¹) := by
  funext x; simp only [diff, commutatorElement_def, Pi.mul_apply, Pi.inv_apply]; group

theorem diff_shift (h k : G) (φ : G → H) :
    diff k (fun x => φ (x * h)) = fun x => diff (h⁻¹ * k * h) φ (x * h) := by
  funext x
  have : x * k * h = x * h * (h⁻¹ * k * h) := by group
  simp [diff, this]

theorem iterDiff_shift (l : List G) (h : G) (φ : G → H) :
    iterDiff l (fun x => φ (x * h)) =
      fun x => iterDiff (l.map fun k => h⁻¹ * k * h) φ (x * h) := by
  induction l generalizing φ with
  | nil => rfl
  | cons k l ih =>
    change iterDiff l (diff k fun x => φ (x * h)) = _
    rw [diff_shift]
    exact ih _

/-! ### Polynomial maps with respect to a filtration -/

/-- `φ : G → H` is polynomial with respect to the filtration `F` of `H` shifted by `m`: every
iterated difference of `φ` of order `l` takes values in `F (m + l)`. -/
def IsFilteredPolynomialMap (F : ℕ → Subgroup H) (m : ℕ) (φ : G → H) : Prop :=
  ∀ (l : List G) (x : G), iterDiff l φ x ∈ F (m + l.length)

namespace IsFilteredPolynomialMap

variable {F : ℕ → Subgroup H} {m : ℕ} {φ ψ : G → H}

theorem iff_diff : IsFilteredPolynomialMap F m φ ↔
    (∀ x, φ x ∈ F m) ∧ ∀ h, IsFilteredPolynomialMap F (m + 1) (diff h φ) := by
  constructor
  · intro hφ
    refine ⟨fun x => hφ [] x, fun h l x => ?_⟩
    have := hφ (h :: l) x
    rw [show m + 1 + l.length = m + (h :: l).length by simp; omega]
    exact this
  · rintro ⟨h0, h1⟩ l x
    cases l with
    | nil => exact h0 x
    | cons h l =>
      have := h1 h l x
      rw [show m + 1 + l.length = m + (h :: l).length by simp; omega] at this
      exact this

theorem apply_mem (hφ : IsFilteredPolynomialMap F m φ) (x : G) : φ x ∈ F m := (iff_diff.1 hφ).1 x

theorem diff (hφ : IsFilteredPolynomialMap F m φ) (h : G) :
    IsFilteredPolynomialMap F (m + 1) (diff h φ) := (iff_diff.1 hφ).2 h

theorem one : IsFilteredPolynomialMap F m (1 : G → H) := fun l x => by
  rw [iterDiff_one]; exact one_mem _

theorem mono (hF : Antitone F) {m' : ℕ} (hφ : IsFilteredPolynomialMap F m' φ) (h : m ≤ m') :
    IsFilteredPolynomialMap F m φ := fun l x => hF (by omega) (hφ l x)

theorem shift (hφ : IsFilteredPolynomialMap F m φ) (h : G) :
    IsFilteredPolynomialMap F m fun x => φ (x * h) := fun l x => by
  rw [iterDiff_shift]
  simpa using hφ (l.map fun k => h⁻¹ * k * h) (x * h)

theorem eq_one (hφ : IsFilteredPolynomialMap F m φ) (hm : F m = ⊥) : φ = 1 := by
  funext x
  have := hφ.apply_mem x
  rwa [hm, Subgroup.mem_bot] at this

/-- The closure properties at level `m` that are proved by downward induction on `m`. -/
structure Closed (G : Type*) [Group G] (F : ℕ → Subgroup H) (m : ℕ) : Prop where
  mul : ∀ {φ ψ : G → H}, IsFilteredPolynomialMap F m φ → IsFilteredPolynomialMap F m ψ →
    IsFilteredPolynomialMap F m (φ * ψ)
  inv : ∀ {φ : G → H}, IsFilteredPolynomialMap F m φ → IsFilteredPolynomialMap F m φ⁻¹
  comm : ∀ {i j : ℕ}, i + j = m → 1 ≤ j → ∀ {φ ψ : G → H}, IsFilteredPolynomialMap F i φ →
    IsFilteredPolynomialMap F j ψ → IsFilteredPolynomialMap F m fun x => ⁅φ x, ψ x⁆
  conj : ∀ {i : ℕ} {u X : G → H}, IsFilteredPolynomialMap F i u →
    IsFilteredPolynomialMap F m X → IsFilteredPolynomialMap F m (u * X * u⁻¹)
  conjInv : ∀ {i : ℕ}, 1 ≤ i → ∀ {u X : G → H}, IsFilteredPolynomialMap F i u →
    IsFilteredPolynomialMap F m X → IsFilteredPolynomialMap F m (u⁻¹ * X * u)

theorem closed_of_eq_bot (hc : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)) (hm : F m = ⊥) :
    Closed G F m where
  mul := by
    intro φ ψ hφ hψ
    rw [hφ.eq_one hm, hψ.eq_one hm, mul_one]; exact one
  inv := by
    intro φ hφ
    rw [hφ.eq_one hm, inv_one]; exact one
  comm := by
    intro i j hij _ φ ψ hφ hψ
    have : (fun x => ⁅φ x, ψ x⁆) = 1 := by
      funext x
      have h := hc i j (Subgroup.commutator_mem_commutator (hφ.apply_mem x) (hψ.apply_mem x))
      rwa [hij, hm, Subgroup.mem_bot] at h
    rw [this]; exact one
  conj := by
    intro i u X _ hX
    rw [hX.eq_one hm]; simpa using one
  conjInv := by
    intro i _ u X _ hX
    rw [hX.eq_one hm]; simpa using one

/-- Inductive step for commutators: if `Closed G F (m + 1)`, then the pointwise commutator of a map
polynomial with respect to `F` shifted by `i` and a map polynomial shifted by `j ≥ 1` is polynomial
shifted by `m = i + j`. -/
theorem commutator_of_closed (hc : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)) (hG : Closed G F (m + 1))
    {i j : ℕ} (hij : i + j = m) (hj : 1 ≤ j) (hφ : IsFilteredPolynomialMap F i φ)
    (hψ : IsFilteredPolynomialMap F j ψ) : IsFilteredPolynomialMap F m fun x => ⁅φ x, ψ x⁆ := by
  refine iff_diff.2 ⟨fun x => hij ▸ hc i j
    (Subgroup.commutator_mem_commutator (hφ.apply_mem x) (hψ.apply_mem x)), fun h => ?_⟩
  rw [diff_commutator]
  have c1 : IsFilteredPolynomialMap F (m + 1) fun x => ⁅Group.diff h φ x, ψ (x * h)⁆ :=
    hG.comm (by omega) hj (hφ.diff h) (hψ.shift h)
  have c2 : IsFilteredPolynomialMap F (m + 1) fun x => ⁅φ x, Group.diff h ψ x⁆ :=
    hG.comm (by omega) (by omega) hφ (hψ.diff h)
  exact hG.mul (hG.conj hψ (hG.conj hφ (hG.conjInv hj hψ c1))) (hG.conj hψ c2)

/-- Inductive step for inverses: if `Closed G F (m + 1)`, then the pointwise inverse of a map
polynomial with respect to `F` shifted by `m` is polynomial shifted by `m`. -/
theorem inv_of_closed (hG : Closed G F (m + 1)) (hφ : IsFilteredPolynomialMap F m φ) :
    IsFilteredPolynomialMap F m φ⁻¹ := by
  refine iff_diff.2 ⟨fun x => inv_mem (hφ.apply_mem x), fun h => ?_⟩
  rw [diff_inv]
  exact hG.conj hφ (hG.inv (hφ.diff h))

/-- Inductive step for products: if `m ≥ 1` and `Closed G F (m + 1)`, then the pointwise product of
two maps polynomial with respect to `F` shifted by `m` is polynomial shifted by `m`. -/
theorem mul_of_closed (hm : 1 ≤ m) (hG : Closed G F (m + 1))
    (hφ : IsFilteredPolynomialMap F m φ) (hψ : IsFilteredPolynomialMap F m ψ) :
    IsFilteredPolynomialMap F m (φ * ψ) := by
  refine iff_diff.2 ⟨fun x => mul_mem (hφ.apply_mem x) (hψ.apply_mem x), fun h => ?_⟩
  rw [diff_mul]
  exact hG.mul (hG.conjInv hm hψ (hφ.diff h)) (hψ.diff h)

/-- Inductive step for conjugation: if `m ≥ 1` and `Closed G F m'` for all `m' > m`, then
conjugating a map polynomial shifted by `m` by a map polynomial shifted by any `i` gives a map
polynomial shifted by `m`. -/
theorem conj_of_closed (hF : Antitone F) (hc : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)) (hm : 1 ≤ m)
    (hA : ∀ m', m < m' → Closed G F m') {i : ℕ} {u X : G → H}
    (hu : IsFilteredPolynomialMap F i u) (hX : IsFilteredPolynomialMap F m X) :
    IsFilteredPolynomialMap F m (u * X * u⁻¹) := by
  have e : u * X * u⁻¹ = (fun x => ⁅u x, X x⁆) * X := by
    funext x; simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply]; group
  have hcX : IsFilteredPolynomialMap F (i + m) fun x => ⁅u x, X x⁆ := by
    rcases Nat.eq_zero_or_pos i with rfl | hi
    · exact (Nat.zero_add m).symm ▸
        commutator_of_closed hc (hA _ m.lt_succ_self) (Nat.zero_add m) hm hu hX
    · exact (hA (i + m) (by omega)).comm rfl hm hu hX
  exact e ▸ mul_of_closed hm (hA _ m.lt_succ_self) (hcX.mono hF (by omega)) hX

/-- Inductive step for inverse conjugation: if `m ≥ 1` and `Closed G F m'` for all `m' > m`, then
conjugating a map polynomial shifted by `m` by the inverse of a map polynomial shifted by `i ≥ 1`
gives a map polynomial shifted by `m`. -/
theorem conj_inv_of_closed (hF : Antitone F) (hm : 1 ≤ m) (hA : ∀ m', m < m' → Closed G F m')
    {i : ℕ} (hi : 1 ≤ i) {u X : G → H} (hu : IsFilteredPolynomialMap F i u)
    (hX : IsFilteredPolynomialMap F m X) : IsFilteredPolynomialMap F m (u⁻¹ * X * u) := by
  have e : u⁻¹ * X * u = u⁻¹ * (fun x => ⁅X x, u x⁆) * u * X := by
    funext x; simp only [commutatorElement_def, Pi.mul_apply, Pi.inv_apply]; group
  have hG' := hA (m + i) (by omega)
  exact e ▸ mul_of_closed hm (hA _ m.lt_succ_self)
    ((hG'.conjInv hi hu (hG'.comm rfl hi hX hu)).mono hF (by omega)) hX

theorem closed_of_forall_gt (hF : Antitone F) (hc : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)) (hm : 1 ≤ m)
    (hA : ∀ m', m < m' → Closed G F m') : Closed G F m :=
  have hG := hA (m + 1) (Nat.lt_succ_self m)
  ⟨mul_of_closed hm hG, inv_of_closed hG, fun hij hj _ _ => commutator_of_closed hc hG hij hj,
    conj_of_closed hF hc hm hA, conj_inv_of_closed hF hm hA⟩

theorem closed (hF : Antitone F) (hc : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)) {s : ℕ}
    (hs : ∀ k, s < k → F k = ⊥) (hm : 1 ≤ m) : Closed G F m := by
  suffices ∀ d m, 1 ≤ m → s + 1 ≤ m + d → Closed G F m from this (s + 1) m hm (by omega)
  intro d
  induction d with
  | zero => exact fun m _ h => closed_of_eq_bot hc (hs m (by omega))
  | succ d ih =>
    intro m hm h
    by_cases hsm : s < m
    · exact closed_of_eq_bot hc (hs m hsm)
    · exact closed_of_forall_gt hF hc hm fun m' hm' => ih m' (by omega) (by omega)

variable (hF : Antitone F) (hc : ∀ i j, ⁅F i, F j⁆ ≤ F (i + j)) {s : ℕ}
  (hs : ∀ k, s < k → F k = ⊥)

include hF hc hs

/-- **Lazard–Leibman theorem**, inverses: the pointwise inverse of a map that is polynomial with
respect to a filtration of finite length is polynomial. -/
theorem inv (hφ : IsFilteredPolynomialMap F m φ) : IsFilteredPolynomialMap F m φ⁻¹ := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : Closed G F 1 := closed hF hc hs le_rfl
    rw [iff_diff]
    refine ⟨fun x => inv_mem (hφ.apply_mem x), fun h => ?_⟩
    rw [diff_inv]
    exact h1.conj hφ (h1.inv (hφ.diff h))
  · exact (closed hF hc hs hm).inv hφ

/-- **Lazard–Leibman theorem**, products: the pointwise product of two maps that are polynomial
with respect to a filtration of finite length is polynomial. -/
theorem mul (hφ : IsFilteredPolynomialMap F m φ) (hψ : IsFilteredPolynomialMap F m ψ) :
    IsFilteredPolynomialMap F m (φ * ψ) := by
  rcases Nat.eq_zero_or_pos m with rfl | hm
  · have h1 : Closed G F 1 := closed hF hc hs le_rfl
    rw [iff_diff]
    refine ⟨fun x => mul_mem (hφ.apply_mem x) (hψ.apply_mem x), fun h => ?_⟩
    rw [diff_mul]
    have := h1.conj (hψ.inv hF hc hs) (hφ.diff h)
    rw [inv_inv] at this
    exact h1.mul this (hψ.diff h)
  · exact (closed hF hc hs hm).mul hφ hψ

/-- The pointwise product of a list of maps that are polynomial with respect to a filtration of
finite length is polynomial. -/
theorem list_prod (L : List (G → H)) (hL : ∀ φ ∈ L, IsFilteredPolynomialMap F m φ) :
    IsFilteredPolynomialMap F m L.prod := by
  induction L with
  | nil => exact one
  | cons φ L ih =>
    rw [List.prod_cons]
    exact mul hF hc hs (hL φ (by simp)) (ih fun ψ hψ => hL ψ (by simp [hψ]))

omit hF hc hs

/-- A map that is polynomial with respect to `F` shifted by `m`, where `F (m + d + 1) = ⊥`, is a
polynomial map of degree at most `d`. -/
theorem isPolynomialMapOfDegreeLE {d : ℕ} (hφ : IsFilteredPolynomialMap F m φ)
    (hbot : F (m + d + 1) = ⊥) : IsPolynomialMapOfDegreeLE d φ := by
  induction d generalizing m φ with
  | zero =>
    intro x y
    have h1 := (hφ.diff (x⁻¹ * y)).apply_mem x
    rw [Nat.add_zero] at hbot
    rw [hbot, Subgroup.mem_bot] at h1
    simpa [Group.diff, inv_mul_eq_one] using h1
  | succ d ih =>
    intro h
    exact ih (hφ.diff h) (by rwa [show m + 1 + d + 1 = m + (d + 1) + 1 by omega])

end IsFilteredPolynomialMap

/-! ### The lower central series as a filtration -/

/-- The lower central series as a filtration indexed from `0`: `F 0 = F 1 = ⊤` and
`F (n + 1) = γₙ`. -/
def lowerCentralFiltration (H : Type*) [Group H] : ℕ → Subgroup H
  | 0 => ⊤
  | n + 1 => (⊤ : Subgroup H).lowerCentralSeries n

theorem lowerCentralFiltration_antitone : Antitone (lowerCentralFiltration H) := by
  refine antitone_nat_of_succ_le fun n => ?_
  cases n with
  | zero => exact le_top
  | succ n => exact Subgroup.lowerCentralSeries_antitone _ (Nat.le_succ n)

theorem lowerCentralFiltration_commutator_le (i j : ℕ) :
    ⁅lowerCentralFiltration H i, lowerCentralFiltration H j⁆ ≤
      lowerCentralFiltration H (i + j) := by
  cases i with
  | zero =>
    rw [Nat.zero_add]
    cases j with
    | zero => exact le_top
    | succ j => exact Subgroup.commutator_le_right ⊤ ((⊤ : Subgroup H).lowerCentralSeries j)
  | succ i =>
    cases j with
    | zero => exact Subgroup.commutator_le_left ((⊤ : Subgroup H).lowerCentralSeries i) ⊤
    | succ j =>
      rw [show i + 1 + (j + 1) = i + j + 1 + 1 by omega]
      exact Subgroup.lowerCentralSeries_commutator_le i j

theorem lowerCentralFiltration_eq_bot [IsNilpotent H] {k : ℕ} (hk : nilpotencyClass H < k) :
    lowerCentralFiltration H k = ⊥ := by
  cases k with
  | zero => omega
  | succ k => exact Subgroup.lowerCentralSeries_eq_bot_iff_nilpotencyClass_le.2 (by omega)

end Group

namespace MonoidHom

open Group

variable {G H : Type*} [Group G] [Group H]

/-- A homomorphism is polynomial with respect to the lower central filtration. -/
theorem isFilteredPolynomialMap (f : G →* H) :
    IsFilteredPolynomialMap (lowerCentralFiltration H) 0 f := by
  rw [IsFilteredPolynomialMap.iff_diff]
  refine ⟨fun x => Subgroup.mem_top _, fun h => ?_⟩
  rw [IsFilteredPolynomialMap.iff_diff]
  refine ⟨fun x => Subgroup.mem_top _, fun k => ?_⟩
  have : Group.diff k (Group.diff h (f : G → H)) = 1 := by
    funext x; simp only [Group.diff, map_mul, Pi.one_apply]; group
  rw [this]
  exact IsFilteredPolynomialMap.one

/-- **Leibman's theorem for products of homomorphisms**: the pointwise product of finitely many
homomorphisms into a nilpotent group `H` is a polynomial map of degree at most the nilpotency
class of `H`. -/
theorem isPolynomialMapOfDegreeLE_prod_ofFn [IsNilpotent H] {n : ℕ} (U : Fin n → G →* H) :
    IsPolynomialMapOfDegreeLE (nilpotencyClass H) fun x => (List.ofFn fun i => U i x).prod := by
  have hs : ∀ k, nilpotencyClass H < k → lowerCentralFiltration H k = ⊥ :=
    fun k hk => lowerCentralFiltration_eq_bot hk
  have h := IsFilteredPolynomialMap.list_prod lowerCentralFiltration_antitone
    lowerCentralFiltration_commutator_le hs (List.ofFn fun i => (U i : G → H))
    (fun φ hφ => by
      obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hφ
      exact (U i).isFilteredPolynomialMap)
  have e : (fun x => (List.ofFn fun i => U i x).prod) =
      (List.ofFn fun i => (U i : G → H)).prod := by
    funext x
    rw [Pi.list_prod_apply, List.map_ofFn]
    rfl
  rw [e]
  exact h.isPolynomialMapOfDegreeLE (hs _ (by omega))

/-- The pointwise product of finitely many homomorphisms `G →* K` with values in a nilpotent
subgroup `Γ` of `K` is a polynomial map of degree at most the nilpotency class of `Γ`. -/
theorem isPolynomialMapOfDegreeLE_prod_ofFn_of_mem {K : Type*} [Group K] (Γ : Subgroup K)
    [IsNilpotent Γ] {n : ℕ} (U : Fin n → G →* K) (hU : ∀ i x, U i x ∈ Γ) :
    IsPolynomialMapOfDegreeLE (nilpotencyClass Γ) fun x => (List.ofFn fun i => U i x).prod := by
  have h := (isPolynomialMapOfDegreeLE_prod_ofFn
    fun i => (U i).codRestrict Γ (hU i)).monoidHom_comp Γ.subtype
  have e : (fun x => (List.ofFn fun i => U i x).prod) =
      fun x => Γ.subtype (List.ofFn fun i => (U i).codRestrict Γ (hU i) x).prod := by
    funext x
    rw [map_list_prod, List.map_ofFn]
    rfl
  rw [e]
  exact h

end MonoidHom
