/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPullbackCompEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraCounitEssentiallySmall
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# The composition comparison for pullbacks of sheaves of graded algebras, at unrelated universes

This is `DCAG.Sheaves.GradedAlgebraPullbackComp` with the objects, the morphisms and the
sections of the structure sheaf of the ringed topos in three unrelated universes, so that it
applies to `AlgebraicGeometry.Space.smallEtaleRingedTopos`, a
`AlgebraicGeometry.RingedTopos.{u, u + 1, u}`. The hypotheses are the original ones together
with `CategoryTheory.EssentiallySmall.{w} Y.C` and `CategoryTheory.EssentiallySmall.{w} Z.C` on
the two sites the direct images are taken to.

## Main definitions

* `gradedPull`, `gradedPush` and `gradedAdj` name the two functors of sheaves of graded algebras
  attached to a morphism of ringed topoi and the adjunction between them.

## Implementation notes

The construction is the original one with the graded adjunction replaced by
`DCAG.Sheaves.GradedAlgebraEssentiallySmall.gradedAlgebraPullbackPushforwardAdjunction`;
nothing about the universes enters the argument, which is uniqueness of left adjoints.

## References

* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
* [Stacks Project, Tag 03D7](https://stacks.math.columbia.edu/tag/03D7)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 09RS](https://stacks.math.columbia.edu/tag/09RS)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf
open DCAG.Sheaves.RingedToposModules
open DCAG.Sheaves.GradedAlgebraPullback
open DCAG.Sites.SheafSection
open scoped DCAG.Sites.SheafSection.OfEssentiallySmall

namespace DCAG.Sheaves.GradedAlgebraEssentiallySmall

universe v u₁ w

variable {X Y Z : AlgebraicGeometry.RingedTopos.{v, u₁, w}}
  [X.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Y.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [Z.J.HasSheafCompose (forget₂ CommRingCat.{w} RingCat.{w})]
  [X.J.HasSheafCompose (forget RingCat.{w})] [Y.J.HasSheafCompose (forget RingCat.{w})]
  [Z.J.HasSheafCompose (forget RingCat.{w})]
  [X.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Y.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [Z.J.HasSheafCompose (forget AddCommGrpCat.{w})]
  [HasWeakSheafify X.J AddCommGrpCat.{w}] [X.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [HasWeakSheafify Y.J AddCommGrpCat.{w}] [Y.J.WEqualsLocallyBijective AddCommGrpCat.{w}]
  [EssentiallySmall.{w} Y.C] [EssentiallySmall.{w} Z.C]

/-- The pullback of sheaves of graded algebras along a morphism of ringed topoi, as the left
adjoint it is: part (2) of Stacks 0FQX. -/
public noncomputable abbrev gradedPull (f : AlgebraicGeometry.RingedToposHom X Y) :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (gradedAlgebraPullbackSpecification f.toRingedToposModulesHom).1

/-- The direct image of sheaves of graded algebras along a morphism of ringed topoi, as the
right adjoint produced by part (3) of Stacks 0FQX. Its values on objects are the direct-image
graded algebras of `DCAG.Sheaves.GradedAlgebraPushforward.pushforwardGradedAlgebra`. -/
public noncomputable abbrev gradedPush (f : AlgebraicGeometry.RingedToposHom X Y) :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) :=
  (gradedAlgebraPullbackPushforwardAdjunction f).1

/-- Part (3) of Stacks 0FQX: the pullback of sheaves of graded algebras is left adjoint to the
direct image. -/
public noncomputable abbrev gradedAdj (f : AlgebraicGeometry.RingedToposHom X Y) :
    gradedPull f ⊣ gradedPush f :=
  (gradedAlgebraPullbackPushforwardAdjunction f).2.1

end DCAG.Sheaves.GradedAlgebraEssentiallySmall

end
