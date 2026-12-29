/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/RelativeDescentMayerVietoris.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentAffineBase
public import Mathlib.Algebra.Exact.Basic
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Triangulated

/-!
# The Mayer--Vietoris union step of Tag 0DI7

The reduction of Stacks 0DI7 in
`Scheme/DerivedCategoriesOfSchemes/RelativeDescentAffineBase.lean` leaves two hypotheses.
This file supplies the second one, the union step: if Tag 0DI7 holds for the restriction of a
relative descent situation to a quasi-compact open `U₀`, to an affine open `V₀` lying over an
affine open of the base, and to `U₀ ∩ V₀`, then it holds for the restriction to `U₀ ∪ V₀`.

The Stacks proof is one sentence: apply Mayer--Vietoris for `Hom` in the derived category,
Stacks 08BW, at the stages and at the limit, and compare the two long exact sequences by the
five lemma. The five lemma in degree `n` consumes degrees `n - 1` and `n + 1`, so the inducted
property is Tag 0DI7 for a whole family `L : ℤ → D(𝒪_{X₀})` of second arguments rather than for
a single one, and the statement keeps that quantifier.

The five lemma is carried out here in the language `AlgebraicGeometry.
RelativeDescentSituation.HomDescent` is stated in — surjectivity of the comparison maps together
with eventual injectivity of the transition maps — so no colimit of abelian groups is formed and
no size hypothesis on the index is needed. What remains is the identification of the four
systems of derived morphism sets with the terms of the Mayer--Vietoris sequence of Stacks 08BW,
which is the content of `AlgebraicGeometry.RelativeDescentSituation.MayerVietorisHomSequence`.

## Implementation notes

The five lemma is a direct chase rather than an application of
`DCAG.MayerVietoris.bijective_of_ladder`. That lemma asks for bijectivity of the vertical maps
of a ladder of long exact sequences, and reaching it from `HomDescent` would mean building the
colimit of the system in `AddCommGrpCat`, together with the preservation and reflection of
filtered colimits by the forgetful functor, only to take it apart again; the chase uses the same
six exactness hypotheses and the same three commuting squares, with no colimit object and no
`UnivLE` hypothesis.

`restrictHomStage` and `restrictHomLimit` are defined through
`AlgebraicGeometry.RelativeDescentSituation.homFunctor` and `homCocone` rather than by writing
out the derived morphism sets, so that the long types are elaborated once, in the two instances
below, instead of once per field of `MayerVietorisHomSequence`. Both are definitionally the
spelled-out morphism sets, which is why the predicate `DCAG.MayerVietoris.Descends` of the
first section is `Iff.rfl`-equal to `RestrictHomDescent`.

The transition and comparison maps are additive because derived pullback is a triangulated
functor, hence additive, and the maps attached to a factorisation are `Iso.homCongr` of its
action on morphisms. This is the only use of
`library/Preliminaries/CohomologyOfSheaves/DerivedPullback/Triangulated.lean` here.

`MayerVietorisHomSequence` states the Mayer--Vietoris sequence of Stacks 08BW on the morphism
sets of the restricted situations themselves rather than on the extension-by-zero morphism sets
the triangle of Stacks 08BU produces them in. The translation between the two is the adjunction
of Stacks 08BT, derived base change for extension by zero of a restriction, derived pullback
along an open immersion, and, since the sequence of Stacks 08BW moves a shift while the
predicate moves the family, the comparison of `(L n)|_W` with `(L 0)|_W⟦n⟧`. No affineness or
flatness beyond the data of Stacks 0DI6 enters.

## References

* [Stacks Project, Tag 0DI7](https://stacks.math.columbia.edu/tag/0DI7)
* [Stacks Project, Tag 0DI6](https://stacks.math.columbia.edu/tag/0DI6)
* [Stacks Project, Tag 08BW](https://stacks.math.columbia.edu/tag/08BW)
* [Stacks Project, Tag 08BU](https://stacks.math.columbia.edu/tag/08BU)
* [Stacks Project, Tag 08BT](https://stacks.math.columbia.edu/tag/08BT)
* [Stacks Project, Tag 08DR](https://stacks.math.columbia.edu/tag/08DR)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)

attribute [local instance 10000] HasDerivedCategory.standard

universe w u

namespace DCAG.DerivedPullback

/-! ### Additivity of the maps attached to a factorisation -/

variable {X Y Z : Scheme.{u}}

/-- **The map on derived morphism sets attached to a factorisation is additive.** It is
`Iso.homCongr` of the action of the derived pullback on morphisms, and derived pullback is a
triangulated functor, hence additive. -/
theorem schemeFactorHom_add (f : X ⟶ Y) (g : Y ⟶ Z) (k : X ⟶ Z) (h : f ≫ g = k)
    (K L : DerivedCategory (SheafOfModules.{u} (structureSheafRing Z.toRingedSpace)))
    (φ φ' : (derivedPullback g.toLRSHom.toShHom).obj K ⟶
      (derivedPullback g.toLRSHom.toShHom).obj L) :
    schemeFactorHom f g k h K L (φ + φ') =
      schemeFactorHom f g k h K L φ + schemeFactorHom f g k h K L φ' := by
  simp only [schemeFactorHom, Iso.homCongr_apply, Functor.map_add, Preadditive.comp_add,
    Preadditive.add_comp]

end DCAG.DerivedPullback

end
