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
import Funktor.Open.P58.Inject

/-!
# The proper part of a cone is not contained in its base

For a normal term `x`, the proper part of the cone `C(x)` does not embed in finitely many copies
of `x` (`Tm.fe_dT_cone_self`). In the language of ideals: `∂C(x) ⊄ ↓x`.

Proof. Otherwise `ω·x ≼ x` and `C(x') ≼ x` for every proper part `x'` of `x`. From `ω·x ≼ x` and
the incomparability of the primes of `x`, every prime `μ` of `x` satisfies `ω·μ ≼ μ`, so it is
`ω·pt` or `ω·C(b)`. Take a proper part `x'` of `x` and a prime `μ₁` of `x` with `C(x') ≼ μ₁`.
If `μ₁ = ω·pt` then `x'` is empty, which is false. If `μ₁ = ω·C(b)` then `C(x') ≼ C(b)`, while
`C(b) ≼ x'` (a proper part of `x` contains `μ₁` or the proper part of `μ₁`), so `C(x') ≼ x'`,
which is false.
-/

namespace Funktor.Open.P58

namespace Tm

theorem fe_atom {a p : Tm} (h : p ∈ atoms a) : fe p a = true :=
  (fe_iff _ _).mpr (FinEmb.of_emb (atom_emb h))

/-- A proper part of a term contains every atom of the term or its proper part. -/
theorem atom_or_dT_le : ∀ (x : Tm), ∀ x' ∈ D x, ∀ μ ∈ atoms x,
    fe μ x' = true ∨ fe (dT μ) x' = true
  | zero, x', h, _, _ => by simp [D] at h
  | pt, x', h, μ, hμ => by
    obtain rfl := List.mem_singleton.mp h
    obtain rfl := List.mem_singleton.mp hμ
    exact Or.inr rfl
  | cone a, x', h, μ, hμ => by
    obtain rfl := List.mem_singleton.mp h
    obtain rfl := List.mem_singleton.mp hμ
    right
    change fe (sum (sum (om a) (sumL ((D a).map cone))) zero)
      (sum (om a) (sumL ((D a).map cone))) = true
    rw [fe_sum, fe_refl, fe_zero]
    rfl
  | om a, x', h, μ, hμ => by
    obtain rfl := List.mem_singleton.mp h
    obtain rfl := List.mem_singleton.mp hμ
    right
    change fe (sum (sum a (sumL ((D a).map om))) zero) (sum a (sumL ((D a).map om))) = true
    rw [fe_sum, fe_refl, fe_zero]
    rfl
  | sum a b, x', h, μ, hμ => by
    change x' ∈ (D a).map (fun a' ↦ sum a' b) ++ (D b).map (fun b' ↦ sum a b') at h
    rcases List.mem_append.mp h with h | h
    · obtain ⟨a', ha', rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hμ with hμ | hμ
      · rcases atom_or_dT_le a a' ha' μ hμ with h' | h'
        · exact Or.inl (fe_mono_left b h')
        · exact Or.inr (fe_mono_left b h')
      · exact Or.inl (fe_trans (fe_atom hμ) (fe_sum_right a' b))
    · obtain ⟨b', hb', rfl⟩ := List.mem_map.mp h
      rcases List.mem_append.mp hμ with hμ | hμ
      · exact Or.inl (fe_trans (fe_atom hμ) (fe_sum_left a b'))
      · rcases atom_or_dT_le b b' hb' μ hμ with h' | h'
        · exact Or.inl (fe_trans h' (fe_sum_right a b'))
        · exact Or.inr (fe_trans h' (fe_sum_right a b'))

/-- Distinct members of a list of pairwise incomparable terms are incomparable. -/
theorem inc_of_mem_pairwise : ∀ {l : List Tm}, l.Pairwise Inc → ∀ {a b : Tm}, a ∈ l → b ∈ l →
    a ≠ b → Inc a b
  | x :: l, h, a, b, ha, hb, hne => by
    obtain ⟨hx, hl⟩ := List.pairwise_cons.mp h
    rcases List.mem_cons.mp ha with rfl | ha' <;> rcases List.mem_cons.mp hb with rfl | hb'
    · exact absurd rfl hne
    · exact hx b hb'
    · exact ⟨(hx a ha').2, (hx a ha').1⟩
    · exact inc_of_mem_pairwise hl ha' hb' hne

theorem exists_mem_D_of_nonempty : ∀ {x : Tm}, x.nonempty = true → ∃ x', x' ∈ D x
  | pt, _ => ⟨zero, List.mem_singleton.mpr rfl⟩
  | cone _, _ => ⟨_, List.mem_singleton.mpr rfl⟩
  | om _, _ => ⟨_, List.mem_singleton.mpr rfl⟩
  | sum a b, h => by
    change (a.nonempty || b.nonempty) = true at h
    rw [Bool.or_eq_true] at h
    rcases h with h | h
    · obtain ⟨a', ha'⟩ := exists_mem_D_of_nonempty h
      exact ⟨sum a' b, List.mem_append_left _ (List.mem_map_of_mem ha')⟩
    · obtain ⟨b', hb'⟩ := exists_mem_D_of_nonempty h
      exact ⟨sum a b', List.mem_append_right _ (List.mem_map_of_mem hb')⟩

/-- **The proper part of the cone over a normal term does not embed in finitely many copies of
the term.** -/
theorem fe_dT_cone_self {x : Tm} (hx : normal x = true) : fe (dT (cone x)) x = false := by
  by_contra hc
  have hc0 : fe (dT (cone x)) x = true := by simpa using hc
  have hc' : fe (sum (sum (om x) (sumL ((D x).map cone))) zero) x = true := hc0
  have h1 : fo x x = true := by
    have := fe_trans (fe_trans (fe_sum_left (om x) _) (fe_sum_left _ zero)) hc'
    rwa [fe_om] at this
  have h2 : ∀ x' ∈ D x, fe (cone x') x = true := fun x' hx' ↦
    fe_trans (fe_trans (fe_mem_sumL (List.mem_map_of_mem hx'))
      (fe_trans (fe_sum_right (om x) _) (fe_sum_left _ zero))) hc'
  have hpw := pairwise_atoms_of_normal hx
  have hatoms : ∀ μ ∈ atoms x, fo μ μ = true := by
    intro μ hμ
    have hμp := primeAtom_of_normal hx μ hμ
    have h3 : fe (omP μ) x = true := by
      rw [fe_omP hμp]
      exact fo_of_fe_of_fo (fe_atom hμ) h1
    obtain ⟨μ', hμ', h'⟩ := exists_atom_of_fe (primeAtom_omP hμp) x h3
    rw [fe_omP hμp] at h'
    by_cases hμμ : μ = μ'
    · rw [← hμμ] at h'
      exact h'
    · have := (inc_of_mem_pairwise hpw hμ hμ' hμμ).1
      rw [fe_of_fo h'] at this
      exact absurd this (by simp)
  obtain ⟨x', hx'⟩ := exists_mem_D_of_nonempty (nonempty_of_normal hx)
  obtain ⟨μ₁, hμ₁, hle⟩ := exists_atom_of_fe (p := cone x') rfl x (h2 x' hx')
  have hμ₁p := primeAtom_of_normal hx μ₁ hμ₁
  have hfo := hatoms μ₁ hμ₁
  have hin := atom_or_dT_le x x' hx' μ₁ hμ₁
  have hμ₁n := normal_of_mem_atoms hx μ₁ hμ₁
  rcases primeAtom_cases hμ₁p with rfl | rfl | ⟨b, rfl⟩ | ⟨b, rfl⟩
  · exact absurd hfo (by decide)
  · rw [fe_cone_om, fe_cone_pt] at hle
    have hx'ne : x'.nonempty = true := by
      rcases hin with h | h
      · exact nonempty_of_fe h rfl
      · exact nonempty_of_fe h rfl
    rw [hx'ne] at hle
    exact absurd hle (by simp)
  · rw [fo_cone_cone, fe_cone_self (nonempty_of_normal (a := b) hμ₁n)] at hfo
    exact absurd hfo (by simp)
  · rw [fe_cone_om] at hle
    have hbx : fe (cone b) x' = true := by
      rcases hin with h | h
      · exact fe_trans (fe_self_om (cone b)) h
      · refine fe_trans ?_ h
        change fe (cone b) (sum (sum (cone b) (sumL ((D (cone b)).map om))) zero) = true
        exact fe_trans (fe_sum_left _ _) (fe_sum_left _ _)
    have := fe_trans hle hbx
    rw [fe_cone_self (nonempty_of_fe hbx rfl)] at this
    exact absurd this (by simp)

end Tm

end Funktor.Open.P58
