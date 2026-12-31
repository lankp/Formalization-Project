/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/DerivedMonoidalModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.Categories.Monoidal.ReseatFunctorBraided
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.Categories.MorphismProperty.NatIsoTransport
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategoryModelComparison
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatColimits
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal

/-!
# Left duals in the standard and the locally small model of `D(𝒪_X)`

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedMonoidalModelComparison`: the comparison of the two
  models is monoidal.
* `AlgebraicGeometry.Scheme.Modules.exactPairingOfStandard`: it preserves left duals.

## References

* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

-- The locally small models of the derived categories, which are not global instances.
attribute [local instance] SheafOfModules.hasDerivedCategory
  AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

variable (X : Scheme.{u})

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The monoidal structure of [Stacks, Tag 0FPT] on the standard model of `D(𝒪_X)`, whose tensor
product is the derived tensor product. It is an abbreviation, since it is used as an instance. -/
abbrev standardDerivedMonoidal :
    MonoidalCategory (@DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :=
  @DCAG.SheafOfModules.derivedMonoidalStructure _ X.sheaf _ _ _ _ _

/-- The comparison of the standard and the locally small model of `D(𝒪_X)` is monoidal, from
`standardDerivedMonoidal` to `canonicalDerivedMonoidal`. -/
@[instance_reducible]
def derivedMonoidalModelComparison :
    letI := standardDerivedMonoidal X
    letI := canonicalDerivedMonoidal X
    (DCAG.DerivedModel.schemeModulesComparison X).functor.Monoidal :=
  @reseatFunctorMonoidal _ _
    (@DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal _ _ _ X.sheaf _ _
      (HasDerivedCategory.standard _)) _ _ _ _
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidal X.sheaf) _ _
    (DCAG.DerivedModel.schemeModulesComparison X).functor
    (DCAG.SheafOfModules.DerivedMonoidal.derivedMonoidalModelComparison X.sheaf
      (HasDerivedCategory.standard _) inferInstance
      (DCAG.DerivedModel.schemeModulesComparison X).functor
      (DCAG.DerivedModel.shrinkComparisonQhIso X.Modules).symm)
    (@DCAG.SheafOfModules.derivedTensorMonoidalIso _ X.sheaf _ _ _ _ _)
    (@DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso _ _ _ X.sheaf _ _
      (HasDerivedCategory.standard _))
    (DCAG.SheafOfModules.DerivedMonoidal.monoidalTensorCanonicalIso X.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalUnitIso X.sheaf)

/-- If `N` is a left dual of `K` in the standard model of `D(𝒪_X)`, then so are their images in the
locally small model. -/
@[instance_reducible]
def exactPairingOfStandard (K N : @DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _))
    (h : letI := standardDerivedMonoidal X; ExactPairing K N) :
    letI := canonicalDerivedMonoidal X
    ExactPairing ((DCAG.DerivedModel.schemeModulesComparison X).functor.obj K)
      ((DCAG.DerivedModel.schemeModulesComparison X).functor.obj N) :=
  letI := standardDerivedMonoidal X
  letI := canonicalDerivedMonoidal X
  letI := derivedMonoidalModelComparison X
  ExactPairing.map _ K N

end AlgebraicGeometry.Scheme.Modules
