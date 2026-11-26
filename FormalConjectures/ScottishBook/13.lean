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
# Scottish Book Problem 13 (S. Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 13.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 13, commentary
  by R. Laver (negative answer by ultrafilters and counting).
- [FS14] I. Farah, S. Shelah, Israel J. Math. 201 (2014), arXiv:1112.3571
  (under CH there are nontrivial automorphisms of `P(ℕ)/fin` (W. Rudin, 1956); it is consistent that
  all automorphisms are trivial (Shelah)).
-/

@[expose] public section

namespace ScottishBook13

/-- `A ≡ B`: the symmetric difference is finite. -/
def AEq (A B : Set ℕ) : Prop := (symmDiff A B).Finite

/-- `F` induces an endomorphism of the Boolean algebra `P(ℕ)/fin`: it respects `≡`, and
`F(K₁ ∪ K₂) ≡ F(K₁) ∪ F(K₂)`, `F(Kᶜ) ≡ F(K)ᶜ`. -/
def IsHomMod (F : Set ℕ → Set ℕ) : Prop :=
  (∀ A B, AEq A B → AEq (F A) (F B)) ∧ (∀ A B, AEq (F (A ∪ B)) (F A ∪ F B)) ∧
    ∀ A, AEq (F Aᶜ) (F A)ᶜ

/-- `F` induces an automorphism of `P(ℕ)/fin`: an endomorphism, injective and surjective modulo
finite sets. -/
def IsAutMod (F : Set ℕ → Set ℕ) : Prop :=
  IsHomMod F ∧ (∀ A, AEq (F A) ∅ → AEq A ∅) ∧ ∀ B, ∃ A, AEq (F A) B

/-- `F` is trivial: induced, modulo finite sets, by a map of the integers. -/
def IsTrivial (F : Set ℕ → Set ℕ) : Prop := ∃ f : ℕ → ℕ, ∀ K, AEq (f '' K) (F K)

/--
Let `E` be the class of all subsets of the integers, `K₁ ≡ K₂` if `K₁ - K₂` and `K₂ - K₁` are
finite, and `F : E → E` with `F(K₁ + K₂) ≡ F(K₁) + F(K₂)` and `F(compl K) ≡ compl F(K)`. Does
there exist a function `f(x)` of the integers with `f(K) ≡ F(K)`?

Read literally (`f(K)` the image of `K`, `F` any endomorphism of `P(ℕ)/fin`), the answer is
negative in ZFC by an elementary example: `F(K) = {n : ⌊n/2⌋ ∈ K}` is induced by a preimage, and no
image map matches it (the parity of `f` gives a contradiction). This example only uses the gap
between images and preimages; Laver's ultrafilter example (commentary, 2015 edition) is induced by
no map in either sense (`variants.preimage` records the preimage half; the image half is not
formalized). For automorphisms of `P(ℕ)/fin`,
where images and preimages agree, the question (`variants.automorphisms`) is independent of ZFC
[FS14].
-/
@[category research solved, question, AMS 3 6]
theorem scottish_book_13 : ¬ ∀ F : Set ℕ → Set ℕ, IsHomMod F → IsTrivial F := by
  sorry

/-- Not every endomorphism of `P(ℕ)/fin` is induced by a preimage map either: there is `F` with
`IsHomMod F` and no `f : ℕ → ℕ` with `f⁻¹(K) ≡ F(K)` for all `K` (for endomorphisms, preimage
maps are the usual meaning of a trivial homomorphism). The commentary of R. Laver in the 2015
edition answers the question with ultrafilters: for a nonprincipal ultrafilter `U`,
`F(K) = ℕ` for `K ∈ U` and `F(K) = ∅` otherwise is a homomorphism, there are `2 ^ 𝔠` of them and
only `𝔠` maps `f`. This variant uses the same `F` with a direct argument instead of counting. -/
@[category research solved, AMS 3 6]
theorem scottish_book_13.variants.preimage :
    ¬ ∀ F : Set ℕ → Set ℕ, IsHomMod F → ∃ f : ℕ → ℕ, ∀ K, AEq (f ⁻¹' K) (F K) := by
  sorry

/-- Every automorphism of `P(ℕ)/fin` is trivial?

This statement is **independent of ZFC**: it fails under the continuum hypothesis (W. Rudin, see
`variants.automorphisms_CH`) and it is consistent that all automorphisms are trivial (Shelah; a map
induced by an almost permutation of `ℕ` is trivial in the sense of `IsTrivial`) [FS14], so its
`sorry` cannot be filled either way. The category records that the problem is settled (by the
independence result), not that this statement is decided in ZFC; the repository has no separate
category for independent statements. -/
@[category research solved, question, AMS 3 6]
theorem scottish_book_13.variants.automorphisms :
    ∀ F : Set ℕ → Set ℕ, IsAutMod F → IsTrivial F := by
  sorry

/-- Under the continuum hypothesis there is a nontrivial automorphism (W. Rudin, 1956). A proof by a
back-and-forth of length `ω₁` (countable partial isomorphisms given by matched generators: a finite
Boolean combination is finite on the left iff it is finite on the right; extended by an explicit
block construction, with a diagonal step against each map `ℕ → ℕ`) is in
`Funktor/ScottishBook13CH.lean`. -/
@[category research solved, AMS 3 6]
theorem scottish_book_13.variants.automorphisms_CH :
    Cardinal.aleph.{0} 1 = Cardinal.continuum.{0} →
      ¬ ∀ F : Set ℕ → Set ℕ, IsAutMod F → IsTrivial F := by
  sorry

end ScottishBook13
