/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalGeometry/DerivedCompletionRinged/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Preliminaries.ModulesOnSites.RingedSite
public import Mathlib.Algebra.Category.Grp.Basic
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Mathlib.Algebra.Homology.DerivedCategory.Basic
import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Preliminaries.SitesAndSheaves.AbelianSheafificationExistence

/-!
# Sheafification of abelian presheaves in a larger universe
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped IsMulCommutative

attribute [local instance] HasDerivedCategory.standard

universe u v w

namespace AlgebraicGeometry.RingedSite

/-- Presheaves of abelian groups on a site have a sheafification, for groups in a universe that
contains that of the site. -/
instance moduleHasSheafify
    {C : Type u} [Category.{v} C] [Small.{w} C] [LocallySmall.{w} C]
    (J : GrothendieckTopology C) :
    HasSheafify J AddCommGrpCat.{w} :=
  GrothendieckTopology.hasSheafify_addCommGrpCat_of_essentiallySmall J

/-- Sheafification of abelian presheaves inverts the locally bijective morphisms and no other, in
this universe. -/
instance moduleWEqualsLocallyBijective
    {C : Type u} [Category.{v} C] [Small.{w} C] [LocallySmall.{w} C]
    (J : GrothendieckTopology C) :
    J.WEqualsLocallyBijective AddCommGrpCat.{w} := by
  let C' := SmallModel.{w} C
  let e : C ≌ C' := equivSmallModel.{w} C
  let J' : GrothendieckTopology C' := e.inverse.inducedTopology J
  let : SmallCategory C' := inferInstance
  have : J'.WEqualsLocallyBijective AddCommGrpCat.{w} := inferInstance
  exact GrothendieckTopology.WEqualsLocallyBijective.transport J J' e.inverse
    (Functor.IsDenseSubsite.coverPreserving _ _ _)

end AlgebraicGeometry.RingedSite
