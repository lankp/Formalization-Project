/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedSheafHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: split in two; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelDerivedEquivalence
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Mathlib.CategoryTheory.Whiskering
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedInternalHom

/-!
# The derived sheaf of homomorphisms on the small étale site
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] hasMapBifunctor_sheafTensor_smallEtaleModel

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) (X : AlgebraicSpaces B S hS)

/-- **The derived internal Hom** `R𝓗om(-, -)` on `D(𝒪_X)` for an algebraic space `X`,
contravariant in its first variable: the derived internal Hom of the equi-universe model of the
small étale ringed site, read through the derived equivalence with the model. -/
def smallEtaleDerivedSheafHom :
    (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))ᵒᵖ ⥤
      DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
        DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  (smallEtaleModelDerivedEquivalence B S hS X).functor.op ⋙
    RingedSite.derivedSheafHomBifunctor (smallEtaleModelRingedSite B S hS X.1 X.2) ⋙
      (Functor.whiskeringLeft _ _ _).obj (smallEtaleModelDerivedEquivalence B S hS X).functor ⋙
        (Functor.whiskeringRight _ _ _).obj (smallEtaleModelDerivedEquivalence B S hS X).inverse

end AlgebraicGeometry.Space

end
