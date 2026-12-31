/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraPullbackCompEssentiallySmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraCounitEssentiallySmall
public import Preliminaries.ModulesOnSites.RingedSite

/-!
# Inverse and direct images of sheaves of graded algebras

## References

* [Stacks Project, Tag 0FQX](https://stacks.math.columbia.edu/tag/0FQX)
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

/-- The inverse image of sheaves of graded algebras along a morphism of ringed topoi. -/
noncomputable abbrev gradedPull (f : AlgebraicGeometry.RingedToposHom X Y) :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) :=
  (gradedAlgebraPullbackSpecification f.toRingedToposModulesHom).1

/-- The direct image of sheaves of graded algebras along a morphism of ringed topoi. -/
noncomputable abbrev gradedPush (f : AlgebraicGeometry.RingedToposHom X Y) :
    SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf X.O) ⥤
      SheafOfModules.GradedAlgebra.{w, w} (DCAG.SheafOfModules.Tensor.ringSheaf Y.O) :=
  (gradedAlgebraPullbackPushforwardAdjunction f).1

/-- The inverse image of sheaves of graded algebras is left adjoint to the direct image. -/
noncomputable abbrev gradedAdj (f : AlgebraicGeometry.RingedToposHom X Y) :
    gradedPull f ⊣ gradedPush f :=
  (gradedAlgebraPullbackPushforwardAdjunction f).2.1

end DCAG.Sheaves.GradedAlgebraEssentiallySmall
