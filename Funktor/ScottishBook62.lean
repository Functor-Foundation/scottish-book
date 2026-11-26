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
import FormalConjectures.ScottishBook.«62»

/-!
# Scottish Book Problem 62: Baer's example

Proof of `ScottishBook62.scottish_book_62`. In `G = ℚ` (written multiplicatively) take
`Hₙ = ⟨1/(n+1)!⟩`: the subgroups increase, their union is `ℚ`, each is infinite cyclic
(`Hₙ ≅ H₀` by scaling with `(n+1)!`), but `ℚ` is not cyclic.
-/

namespace Funktor.ScottishBook62

open Multiplicative

/-- The generator `1/(n+1)!` of `Hₙ`. -/
noncomputable def gen (n : ℕ) : Multiplicative ℚ := ofAdd ((1 : ℚ) / (n + 1).factorial)

/-- `Hₙ = ⟨1/(n+1)!⟩`. -/
noncomputable def H (n : ℕ) : Subgroup (Multiplicative ℚ) := Subgroup.zpowers (gen n)

lemma mem_H {n : ℕ} {q : ℚ} : ofAdd q ∈ H n ↔ ∃ k : ℤ, q = k * (1 / (n + 1).factorial) := by
  rw [H, Subgroup.mem_zpowers_iff]
  constructor
  · rintro ⟨k, hk⟩
    refine ⟨k, ?_⟩
    have := congrArg toAdd hk
    simpa [gen, zsmul_eq_mul] using this.symm
  · rintro ⟨k, rfl⟩
    exact ⟨k, by apply toAdd.injective; simp [gen, zsmul_eq_mul]⟩

lemma H_mono : Monotone H := by
  intro n m hnm
  rw [H, Subgroup.zpowers_le]
  obtain ⟨d, hd⟩ := Nat.factorial_dvd_factorial (Nat.succ_le_succ hnm)
  refine mem_H.2 ⟨d, ?_⟩
  have h1 : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : ((m + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  rw [show m.succ = m + 1 from rfl, show n.succ = n + 1 from rfl] at hd
  have hd0 : (d : ℚ) ≠ 0 := by
    intro h0
    have : d = 0 := by exact_mod_cast h0
    rw [this, mul_zero] at hd
    exact (Nat.factorial_pos _).ne' hd
  rw [hd]; push_cast; field_simp

lemma iSup_H : (⨆ n, H n) = ⊤ := by
  rw [eq_top_iff]
  intro x _
  obtain ⟨q, rfl⟩ : ∃ q : ℚ, ofAdd q = x := ⟨toAdd x, rfl⟩
  have hden : q.den ≠ 0 := q.den_nz
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hden
  refine Subgroup.mem_iSup_of_mem m (mem_H.2 ⟨q.num * m.factorial, ?_⟩)
  have hq : q = q.num / (q.den : ℚ) := (Rat.num_div_den q).symm
  have hden' : (q.den : ℚ) = m + 1 := by exact_mod_cast hm
  have hm' : ((m.factorial : ℕ) : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have hm1 : ((m : ℚ) + 1) ≠ 0 := by positivity
  rw [Nat.factorial_succ]
  push_cast
  conv_lhs => rw [hq, hden']
  field_simp

/-- Multiplication by a nonzero rational, as an automorphism of `Multiplicative ℚ`. -/
def scale (c : ℚ) (hc : c ≠ 0) : Multiplicative ℚ ≃* Multiplicative ℚ :=
  AddEquiv.toMultiplicative
    { toFun := fun x ↦ c * x
      invFun := fun x ↦ c⁻¹ * x
      left_inv := fun x ↦ by field_simp
      right_inv := fun x ↦ by field_simp
      map_add' := fun x y ↦ mul_add c x y }

lemma H_iso (n : ℕ) : Nonempty (H n ≃* H 0) := by
  have hc : ((n + 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  set e := scale _ hc
  have hmap : (H n).map (e : Multiplicative ℚ →* Multiplicative ℚ) = H 0 := by
    rw [H, MonoidHom.map_zpowers, H]
    congr 1
    apply toAdd.injective
    simp [e, scale, gen, hc]
  exact ⟨(e.subgroupMap (H n)).trans (MulEquiv.subgroupCongr hmap)⟩

/-- `ℚ` is not cyclic: half of a generator is not an integer multiple of it. -/
lemma not_isCyclic_rat : ¬ IsCyclic (Multiplicative ℚ) := by
  rintro ⟨g, hg⟩
  have hg0 : toAdd g ≠ 0 := fun h0 ↦ by
    obtain ⟨m, hm⟩ := hg (ofAdd 1)
    simpa [h0] using congrArg toAdd hm
  obtain ⟨k, hk⟩ := hg (ofAdd (toAdd g / 2))
  have h : (2 * k : ℚ) = 1 := by
    have := congrArg toAdd hk
    simp only [toAdd_zpow, toAdd_ofAdd, zsmul_eq_mul] at this
    field_simp at this
    linarith
  have : 2 * k = 1 := by exact_mod_cast h
  omega

lemma not_iso : IsEmpty (Multiplicative ℚ ≃* H 0) := by
  have : IsCyclic (H 0) := Subgroup.isCyclic_zpowers _
  exact ⟨fun e ↦ not_isCyclic_rat (isCyclic_of_surjective e.symm e.symm.surjective)⟩

theorem scottish_book_62 :
    ¬ ∀ (G : Type) [Group G] (H : ℕ → Subgroup G), Monotone H → (⨆ n, H n) = ⊤ →
      (∀ n, Nonempty (H n ≃* H 0)) → Nonempty (G ≃* H 0) := by
  intro h
  obtain ⟨e⟩ := h (Multiplicative ℚ) Funktor.ScottishBook62.H H_mono iSup_H H_iso
  exact not_iso.false e

/-- If `G` is finitely generated, an increasing chain of subgroups exhausting `G` reaches `G`
at a finite stage. -/
lemma exists_eq_top_of_fg {G : Type*} [Group G] [Group.FG G] (H : ℕ → Subgroup G)
    (hH : Monotone H) (hsup : (⨆ n, H n) = ⊤) : ∃ N, H N = ⊤ := by
  obtain ⟨S, hS⟩ := (Group.fg_def.1 inferInstance : (⊤ : Subgroup G).FG)
  have hmem : ∀ s ∈ S, ∃ n, s ∈ H n := fun s _ ↦
    (Subgroup.mem_iSup_of_directed hH.directed_le).1 (hsup ▸ Subgroup.mem_top s)
  choose! f hf using hmem
  refine ⟨S.sup f, eq_top_iff.2 ?_⟩
  rw [← hS, Subgroup.closure_le]
  exact fun s hs ↦ hH (Finset.le_sup hs) (hf s hs)

/-- For finitely generated `G` the answer to Problem 62 is positive. -/
theorem scottish_book_62_fg :
    ∀ (G : Type*) [Group G] [Group.FG G] (H : ℕ → Subgroup G), Monotone H → (⨆ n, H n) = ⊤ →
      (∀ n, Nonempty (H n ≃* H 0)) → Nonempty (G ≃* H 0) := by
  intro G _ _ H hH hsup hiso
  obtain ⟨N, hN⟩ := exists_eq_top_of_fg H hH hsup
  obtain ⟨e⟩ := hiso N
  exact ⟨Subgroup.topEquiv.symm.trans ((MulEquiv.subgroupCongr hN.symm).trans e)⟩

/-- If `H₀` is co-Hopfian, the answer to Problem 62 is positive: the chain is constant. -/
theorem scottish_book_62_coHopfian :
    ∀ (G : Type*) [Group G] (H : ℕ → Subgroup G),
      (∀ f : H 0 →* H 0, Function.Injective f → Function.Surjective f) →
      Monotone H → (⨆ n, H n) = ⊤ → (∀ n, Nonempty (H n ≃* H 0)) → Nonempty (G ≃* H 0) := by
  intro G _ H hcoH hH hsup hiso
  have hconst : ∀ n, H n ≤ H 0 := by
    intro n x hx
    obtain ⟨e⟩ := hiso n
    let ι : H 0 →* H n := Subgroup.inclusion (hH (Nat.zero_le n))
    obtain ⟨y, hy⟩ := hcoH ((e : H n →* H 0).comp ι)
      (e.injective.comp (Subgroup.inclusion_injective _)) (e ⟨x, hx⟩)
    have : (ι y : G) = x := congrArg Subtype.val (e.injective hy)
    exact this ▸ y.2
  have h0 : H 0 = ⊤ := by
    rw [← hsup]; exact le_antisymm (le_iSup H 0) (iSup_le hconst)
  exact ⟨Subgroup.topEquiv.symm.trans (MulEquiv.subgroupCongr h0.symm)⟩

end Funktor.ScottishBook62
