/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperSupportHomFinite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ObjectRingHom
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentSchemeTheoreticSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ModuleSupportProperDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardBaseScalars
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentModulePullback
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.ModulesOnSites.GlobalSmulFunctoriality
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperExtFinite
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ProperModuleCohomologyFiniteAffine
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.AnnihilatedByIdealPower
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CokernelCartesian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelLinear
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModelSlices
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ApproximationQcqs
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PseudoCoherent.Noetherian.CoherentHomology
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomAdjunction
public import Preliminaries.DerivedCategories.DerivedCategory.LinearStructures
public import Preliminaries.ModulesOnSites.Sheaf.InternalHomSiteEquivalence
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjMapDomain.EventualBijective

/-!
# The pullback of modules and multiplication by functions

## Main results

* `AlgebraicGeometry.Space.modulePullback_map_globalSmul_pullbackToGlobalFunctions`: the pullback of
  modules commutes with the multiplication by functions pulled back from a scheme.

## References

* [Stacks Project, Tag 0D0T](https://stacks.math.columbia.edu/tag/0D0T)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite DCAG.Cohomology.SiteModules

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Let `f : X ⟶ Y` and `h : Y ⟶ T` be morphisms with `T` a scheme, `M` a module on `Y` and `x` a
function on `T`. The pullback along `f` of the multiplication by `x` on `M` is the multiplication by
`x` on `f^* M`. -/
theorem modulePullback_map_globalSmul_pullbackToGlobalFunctions {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) {T : BigFppfOver B S hS} (h : Y ⟶ schemeSpace T)
    (M : Modules.{u, u} B S hS Y.1 Y.2) (x : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)) :
    (modulePullback B S hS f).map
        (globalSmul
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))
          (pullbackToGlobalFunctions B S hS Y T h x) M) =
      globalSmul ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))
        (pullbackToGlobalFunctions B S hS X T (f ≫ h) x) ((modulePullback B S hS f).obj M) :=
  DCAG.SheafOfModules.map_globalSmul_of_adjunction (modulePullbackAdjunction B S hS f) _ _
    (fun N => modulePushforward_map_globalSmul_pullbackToGlobalFunctions B S hS f h N x) M

end AlgebraicGeometry.Space

end
