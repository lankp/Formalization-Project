/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/SheafHomPushforwardAmplitude.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackTriangulated
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PushforwardSheafHomHomotopyColimit
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedModulePushforwardLeftTExact
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.InternalHomPullbackAmplitude
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedHomBoundedBelow
public import Preliminaries.CohomologyOnSites.KFlat.ChosenResolution
public import Preliminaries.DerivedCategories.DerivedCategory.LeftDerivedOfExactFunctor
public import Preliminaries.DerivedCategories.DerivedCategory.SerreNatTransDevissage
public import Preliminaries.ModulesOnSites.DerivedCountableCoproducts
public import Preliminaries.ModulesOnSites.Sites.OverMapComp
public import SchemeTheory.Descent.AssociatedModule.GlobalGenerators
public import SchemeTheory.LimitsOfSchemes.DerivedPullbackTopDegree

/-!
# A lower bound for the derived internal Hom

## Main results

* `AlgebraicGeometry.Space.isGE_smallEtaleDerivedSheafHom`: if `K` is in degrees `≤ d` and `E` in
  degrees `≥ b`, then `RHom(K, E)` is in degrees `≥ b - d`.
* `AlgebraicGeometry.Space.hasCoproducts_derivedCategory_ringedToposStructureRingSheaf`: the derived
  category of modules on an algebraic space has countable direct sums.

## References

* [Stacks Project, Tag 0DKY](https://stacks.math.columbia.edu/tag/0DKY)
* [Stacks Project, Tag 07D9](https://stacks.math.columbia.edu/tag/07D9)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated Opposite

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local instance 2000] abelianSmallEtaleModules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The derived category of modules on the small étale topos of an algebraic space has countable
direct sums. -/
instance hasCoproducts_derivedCategory_ringedToposStructureRingSheaf
    (X : AlgebraicSpaces B S hS) :
    HasCoproducts.{0}
      (DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  hasCoproducts_derivedModules B S hS X

variable {X Y : AlgebraicSpaces B S hS}

/-- If `K` is in degrees `≤ d` and `E` in degrees `≥ b`, then `RHom(K, E)` is in degrees `≥ b - d`.
-/
theorem isGE_smallEtaleDerivedSheafHom (K E : derivedModules B S hS X) (d b : ℤ)
    (hK : K.IsLE d) (hE : E.IsGE b) :
    (((smallEtaleDerivedSheafHom B S hS X).obj (op K)).obj E).IsGE (b - d) := by
  let := HasDerivedCategory.standard (SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS X.1 X.2).O))
  have : (modulesEquivModelModules B S hS X.1 X.2).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  have := hK
  have hK' := DCAG.Homology.isLE_mapDerivedCategory_obj
    (modulesEquivModelModules B S hS X.1 X.2).functor K d
  have hE' := DCAG.Cohomology.DerivedInternalHomPullback.isGE_mapDerivedCategory_obj
    (modulesEquivModelModules B S hS X.1 X.2).functor E b hE
  exact DCAG.Cohomology.DerivedInternalHomPullback.isGE_mapDerivedCategory_obj
    (modulesEquivModelModules B S hS X.1 X.2).inverse _ (b - d)
    (RingedSite.isGE_derivedSheafHom (smallEtaleModelRingedSite B S hS X.1 X.2) _ _ d b hK' hE')

end AlgebraicGeometry.Space

end
