/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/GeneratorAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Preadditive.Biproducts
public import Mathlib.CategoryTheory.Retract
public import Preliminaries.DerivedCategories.BrownRepresentability
public import Preliminaries.DerivedCategories.Generators
public import Preliminaries.DerivedCategories.BrownRepresentability

/-!
# Gluing a weak generator across an adjunction

Let `L ⊣ R` be an adjunction between categories with a shift by `ℤ`, with `L` commuting with the
shift. Think of `L` as restriction `j^*` to an open subspace and of `R` as derived direct image
`Rj_*`. This file proves the one abstract statement that the generation arguments of
[Stacks, Tag 09IS] and [Stacks, Tag 0A9A] end with:

> Let `Q`, `K` be objects of the source and `P` a direct summand of `L Q`. Suppose `P` is a weak
> generator of the target, and suppose that an object killed by all maps out of the shifts of `K`
> has invertible unit. Then `Q ⊕ K` is a weak generator of the source.

In the source `Q` is a perfect object of `D(𝒪_X)` whose restriction to the quasi-compact open `U`
has the generator of `D_{QCoh}(𝒪_U)` as a direct summand, `K` is the pushforward of a Koszul
complex on the affine `V = X \ U`, and the hypothesis about the unit is [Stacks, Tag 09IR]
combined with the identification `R(V → X)_* = R(V → X)_!` of [Stacks, Tag 08DF]. Those two are
geometric and are not proved here; everything that is not is.

The argument has three steps and each is a declaration below. First, right orthogonality to the
shifts of an object passes to a direct summand of it, so orthogonality to `Q ⊕ K` gives
orthogonality to `Q` and to `K` separately. Second, orthogonality to the shifts of `Q` transports
along `L` to orthogonality of `L E` to the shifts of `L Q`, provided the unit at `E` is
invertible: a map `(L Q)⟦a⟧ ⟶ L E` is the image under the hom-set bijection of a map
`Q⟦a⟧ ⟶ R (L E) ≅ E`, which vanishes. Third, `P` is a summand of `L Q`, so `L E` is orthogonal to
the shifts of `P` and hence zero; and `E ≅ R (L E) ≅ R 0 = 0`.

## Main results

* `CategoryTheory.ObjectProperty.rightOrthogonal_shiftClosure_singleton_of_retract` — right
  orthogonality to the shifts of an object passes to a retract of that object.
* `CategoryTheory.ObjectProperty.isWeakTriangulatedGenerator_of_retract` — an object with a weak
  generator as a direct summand is a weak generator.

## Implementation notes

Nothing here is triangulated: the statements need only zero morphisms, a shift by `ℤ` and — for
the two biproduct statements — preadditivity and additivity of the shift functors. In particular
there is no `HasDerivedCategory` instance anywhere, so no choice of model of the derived category
is made and the results apply to the locally small model of
`library/Preliminaries/MoreOnAlgebra/DerivedCategory/LocallySmall.lean`, which is the only one at
which
[Stacks, Tag 09IS] and [Stacks, Tag 0A9A] have content.

The hypothesis on the unit is phrased as `IsIso (adj.unit.app E)` rather than as an isomorphism
`E ≅ R.obj (L.obj E)`, because the source's conclusion `E = R(U → X)_* E|_U` is about the
canonical map and the argument uses it: `adj.unit.app E` is what the hom-set bijection is built
from.

`Retract` is Mathlib's `CategoryTheory.Retract`, so "direct summand" is read as "retract"
throughout; that is what the source's "`P` is a direct summand of `R|_U`" is used for, and it
needs no additive structure.

No `@[stacks]` attribute is attached. Neither tag is proved here: what is proved is the last
paragraph of each of the two source proofs, with the geometric input isolated as the hypothesis
`hunit`.

## References

* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 0A9A](https://stacks.math.columbia.edu/tag/0A9A)
* [Stacks Project, Tag 09IR](https://stacks.math.columbia.edu/tag/09IR)
* [Stacks Project, Tag 09SJ](https://stacks.math.columbia.edu/tag/09SJ)
-/

public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.ObjectProperty

/-! ### Direct summands -/

section Retracts

variable {C : Type u₁} [Category.{v₁} C] [Preadditive C] [HasShift C ℤ]

/-- **Right orthogonality to the shifts of an object passes to a retract of it.** If `P` is a
retract of `Q` and every morphism from a shift of `Q` to `K` vanishes, then so does every
morphism from a shift of `P`: the shift functor carries the retract `P ⟶ Q ⟶ P` to a retract
`P⟦a⟧ ⟶ Q⟦a⟧ ⟶ P⟦a⟧`, so a morphism `P⟦a⟧ ⟶ K` factors through `Q⟦a⟧`. -/
theorem rightOrthogonal_shiftClosure_singleton_of_retract {P Q : C} (h : Retract P Q) {K : C}
    (hK : ((singleton Q).shiftClosure ℤ).rightOrthogonal K) :
    ((singleton P).shiftClosure ℤ).rightOrthogonal K := by
  rw [rightOrthogonal_shiftClosure_ofObj_iff] at hK ⊢
  intro _ a f
  rw [show f = (shiftFunctor C a).map h.i ≫ ((shiftFunctor C a).map h.r ≫ f) by
        rw [← Category.assoc, ← Functor.map_comp, h.retract, Functor.map_id, Category.id_comp],
    hK () a ((shiftFunctor C a).map h.r ≫ f), comp_zero]

/-- **An object with a weak generator as a direct summand is a weak generator.** An object right
orthogonal to the shifts of `Q` is right orthogonal to the shifts of its retract `P`, hence
zero. -/
theorem isWeakTriangulatedGenerator_of_retract {P Q : C} (h : Retract P Q)
    (hP : (singleton P).IsWeakTriangulatedGenerator) :
    (singleton Q).IsWeakTriangulatedGenerator :=
  fun _ hK => hP _ (rightOrthogonal_shiftClosure_singleton_of_retract h hK)

end Retracts

end CategoryTheory.ObjectProperty

end
