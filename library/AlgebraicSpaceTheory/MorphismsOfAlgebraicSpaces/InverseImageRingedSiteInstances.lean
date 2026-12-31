/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/ComplexesStack.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfectCanonical
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.DerivedPullbackData
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AtlasCovering
public import Preliminaries.CohomologyOnSites.Modules.CohomologyOfModules
public import Preliminaries.CohomologyOnSites.PseudoCoherent.BoundedAboveApproximations
public import Preliminaries.CohomologyOnSites.PseudoCoherent.LocalNature
public import Preliminaries.CohomologyOnSites.PseudoCoherent.PseudoCoherenceAlongAnExactFunctor
public import Preliminaries.CohomologyOnSites.PseudoCoherent.TriangulatedSubcategory
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.FiniteFreeSummands
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.TorAmplitude.Basic
public import Preliminaries.ModulesOnSites.ExtensionByZeroTensorEssentiallySmall
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Locality

/-!
# Instances for relatively perfect complexes

The derived categories, the sheafification and the derived tensor product on the inverse image
ringed site $(X_{\mathrm{étale}}, f^{-1}\mathcal{O}_Y)$ of a morphism $f \colon X \to Y$ of
algebraic spaces and on its slices.  They enter in the definition of a complex that is perfect
relative to `Y`.  They are local instances, and a module that uses them declares them again.

## References

* [Stacks Project, Tag 0DKN](https://stacks.math.columbia.edu/tag/0DKN)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- Abelian presheaves on the slices of the inverse image ringed site can be sheafified. -/
local instance (priority := 2000) inverseImageRingedSite_hasWeakSheafify_over
    {Z W : AlgebraicSpaces B S hS} (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    HasWeakSheafify ((inverseImageRingedSite B S hS f).over U).J AddCommGrpCat.{u} :=
  smallEtaleRingedSite_hasWeakSheafify_over B S hS Z.1 Z.2 U

/-- On the slices of the inverse image ringed site a map of abelian presheaves is an isomorphism
after sheafification if and only if it is locally bijective. -/
local instance (priority := 2000) inverseImageRingedSite_wEqualsLocallyBijective_over
    {Z W : AlgebraicSpaces B S hS} (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    ((inverseImageRingedSite B S hS f).over U).J.WEqualsLocallyBijective AddCommGrpCat.{u} :=
  smallEtaleRingedSite_wEqualsLocallyBijective_over B S hS Z.1 Z.2 U

/-- The derived category of the modules over the inverse image of the structure sheaf. -/
local instance inverseImageRingedSite_hasDerivedCategory {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) :
    HasDerivedCategory.{u + 1} (RingedSite.Modules.{u + 1, u, u}
      (inverseImageRingedSite B S hS f)) :=
  HasDerivedCategory.standard _

attribute [local instance] DCAG.hasSheafCompose_forget₂_commRingCat
  RingedSite.sliceRestrictionPreservesFiniteLimits
  RingedSite.sliceRestrictionPreservesFiniteColimits

/-- The derived categories of the modules on the slices of the inverse image ringed site. -/
local instance inverseImageRingedSite_slice_hasDerivedCategory {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    HasDerivedCategory.{u + 1} (RingedSite.Modules.{u + 1, u, u}
      ((inverseImageRingedSite B S hS f).over U)) :=
  HasDerivedCategory.standard _

attribute [local instance] RingedSite.sliceHasDerivedCategory
  DCAG.SheafOfModules.DerivedTensorProduct.sliceDerived

/-- The tensor bifunctor of a slice of the inverse image ringed site is additive. -/
local instance inverseImageRingedSite_slice_sheafTensor_additive {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) :
    (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS f).over U).O).Additive :=
  inferInstance

/-- The tensor bifunctor of a slice of the inverse image ringed site is additive in its second
variable. -/
local instance inverseImageRingedSite_slice_sheafTensor_obj_additive
    {Z W : AlgebraicSpaces B S hS} (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C) M :
    ((DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
      ((inverseImageRingedSite B S hS f).over U).O).obj M).Additive :=
  inferInstance

/-- The total complexes of the tensor bifunctor of a slice of the inverse image ringed site
exist. -/
local instance inverseImageRingedSite_slice_hasMapBifunctor {Z W : AlgebraicSpaces B S hS}
    (f : Z ⟶ W) (U : (inverseImageRingedSite B S hS f).C)
    (K L : CochainComplex
      (RingedSite.Modules.{u + 1, u, u} ((inverseImageRingedSite B S hS f).over U)) ℤ) :
    HomologicalComplex.HasMapBifunctor K L
      (DCAG.SheafOfModules.Tensor.sheafTensor.{u + 1, u, u, u, u}
        ((inverseImageRingedSite B S hS f).over U).O) (ComplexShape.up ℤ) :=
  DCAG.SheafOfModules.KFlatResolution.hasTotal _ _

attribute [local instance] DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceTensorObjAdditive
  DCAG.SheafOfModules.DerivedTensorProduct.sliceHasMapBifunctor

/-- The derived category of the modules on an algebraic space, the one of
`AlgebraicGeometry.Space.derivedModules`. -/
local instance instModulesHasDerivedCategory (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)
    (hF : IsAlgebraicSpace B S hS F) :
    HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS F hF) :=
  HasDerivedCategory.standard _

end AlgebraicGeometry.Space
