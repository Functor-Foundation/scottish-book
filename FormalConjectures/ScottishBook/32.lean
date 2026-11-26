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
# Scottish Book Problem 32 (Ulam)

*References:*
- S. Ulam (ed.), *The Scottish Book*, Los Alamos report LA-6832 (1977), Problem 32.
- R. D. Mauldin (ed.), *The Scottish Book*, 2nd ed., Birkhäuser (2015), Problem 32 and the Remark
  on it, p. 101.
- [Tu38] A. M. Turing, *Finite approximations to Lie groups*, Ann. of Math. (2) 39 (1938),
  105–111.
- [Ge12] T. Gelander, *Limits of finite homogeneous metric spaces*,
  [arXiv:1205.6553](https://arxiv.org/abs/1205.6553).
-/

@[expose] public section

namespace ScottishBook32

/-- A finite group `F` with an injective map into `G` whose multiplication and inversion are
`ε`-close to those of `G`. -/
def IsApproxSubgroup {G : Type} [Group G] [MetricSpace G] (ε : ℝ) (F : Type) [Fintype F]
    [Group F] (φ : F → G) : Prop :=
  Function.Injective φ ∧ (∀ a b, dist (φ a * φ b) (φ (a * b)) < ε) ∧
    ∀ a, dist (φ a)⁻¹ (φ a⁻¹) < ε

/--
Let `G` be a compact metric group. Is there, for every `ε > 0`, a finite set of elements of `G`
with a group operation `∘` such that `aᵢ aⱼ` and `aᵢ ∘ aⱼ` are `ε`-close, and so are the two
inverses of each `aᵢ`?

As stated, the answer is trivially positive: the identity alone forms such a group. The intended
question asks for an `ε`-dense finite system (`variants.dense`), and then the answer is negative:
a connected compact Lie group is approximable in this sense only if it is abelian [Tu38], see
[Ge12].
-/
@[category research solved, question, AMS 22]
theorem scottish_book_32 (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G]
    [CompactSpace G] (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Type) (_ : Fintype F) (_ : Group F) (φ : F → G), IsApproxSubgroup ε F φ := by
  sorry

/-- With `ε`-dense finite systems the answer is negative (Turing [Tu38]): a connected compact Lie
group is approximable in this sense only if it is abelian. The Remark on p. 101 cites Turing and
names `SU(3)` as a counterexample; `SU(2)` already is one (`variants.unit_quaternions`). The
Remark's summary that the approximable Lie groups are exactly the compact abelian ones is too
strong as worded: finite groups (`variants.finite`) and `O(2)` (dihedral groups) are approximable
too. -/
@[category research solved, AMS 22]
theorem scottish_book_32.variants.dense :
    ¬ ∀ (G : Type) [Group G] [MetricSpace G] [IsTopologicalGroup G] [CompactSpace G] (ε : ℝ),
      0 < ε → ∃ (F : Type) (_ : Fintype F) (_ : Group F) (φ : F → G),
        IsApproxSubgroup ε F φ ∧ ∀ g : G, ∃ a, dist g (φ a) < ε := by
  sorry

/-- For the circle group the intended question has a positive answer: the `N`-th roots of unity
form a finite subgroup of the circle (so both operations agree exactly) which is `ε`-dense once
`2π / N < ε`. This is the simplest case of the positive half of Turing's theorem (compact abelian
Lie groups are approximable). -/
@[category textbook, AMS 22]
theorem scottish_book_32.variants.circle (ε : ℝ) (hε : 0 < ε) :
    ∃ (F : Type) (_ : Fintype F) (_ : Group F) (φ : F → Circle),
      IsApproxSubgroup ε F φ ∧ ∀ g : Circle, ∃ a, dist g (φ a) < ε := by
  sorry

/-- For a finite group the intended question has an exact positive answer: the group itself. -/
@[category textbook, AMS 22]
theorem scottish_book_32.variants.finite (G : Type) [Group G] [MetricSpace G] [Finite G] (ε : ℝ)
    (hε : 0 < ε) :
    ∃ (F : Type) (_ : Fintype F) (_ : Group F) (φ : F → G),
      IsApproxSubgroup ε F φ ∧ ∀ g : G, ∃ a, dist g (φ a) < ε := by
  sorry

/-- Turing's negative answer for a concrete group: the unit quaternions (`SU(2)`, a connected
compact non-abelian Lie group) admit no `ε`-dense finite systems for small `ε` [Tu38]. This
implies `variants.dense`. -/
@[category research solved, AMS 22]
theorem scottish_book_32.variants.unit_quaternions :
    ¬ ∀ ε : ℝ, 0 < ε → ∃ (F : Type) (_ : Fintype F) (_ : Group F)
      (φ : F → Metric.sphere (0 : Quaternion ℝ) 1),
      IsApproxSubgroup ε F φ ∧ ∀ g, ∃ a, dist g (φ a) < ε := by
  sorry

end ScottishBook32
