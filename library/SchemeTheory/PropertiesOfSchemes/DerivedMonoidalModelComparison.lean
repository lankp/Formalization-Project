/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/DerivedMonoidalModelComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal
public import Preliminaries.Categories.Monoidal.ReseatFunctor
public import Preliminaries.Categories.Monoidal.ReseatFunctorBraided
public import Preliminaries.Categories.Monoidal.Rigid
public import Preliminaries.CohomologyOnSites.Monoidal.DerivedCategoryModelComparison
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorInternalHom
public import Preliminaries.ModulesOnSites.Sheaf.SheafTensorAdditiveOnOpens

/-!
# Left duals in `D(𝒪_X)` at the standard and the locally small model

For a scheme `X` the comparison `D_std(𝒪_X) ⥤ D_ls(𝒪_X)` of the standard and the locally small
model of the derived category is monoidal, from the monoidal structure
`DCAG.SheafOfModules.derivedMonoidalStructure` of Stacks 0FPT at the standard model to
`AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal` at the locally small one. In
particular it carries left duals to left duals.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.derivedMonoidalModelComparison`
* `AlgebraicGeometry.Scheme.Modules.exactPairingOfStandard`
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.MonoidalCategory

universe u

namespace AlgebraicGeometry.Scheme.Modules

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorAdditive
  DCAG.Topology.SheafTensorAdditiveOnOpens.sheafTensorObjAdditive

variable (X : Scheme.{u})

attribute [local instance] DCAG.Topology.SheafTensorAdditiveOnOpens.hasMapBifunctorSheafTensor

/-- The monoidal structure of Stacks 0FPT on `D(𝒪_X)` at the standard model, with the derived
tensor product as tensor product: `DCAG.SheafOfModules.derivedMonoidalStructure` at `X`. -/
abbrev standardDerivedMonoidal :
    MonoidalCategory (@DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) :=
  @DCAG.SheafOfModules.derivedMonoidalStructure _ X.sheaf _ _ _ _ _

/-- **The comparison of the standard and the locally small model of `D(𝒪_X)` is monoidal**, from
the monoidal structure of Stacks 0FPT at the standard model, with the derived tensor product as
tensor product, to `AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal`. -/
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

/-- **A left dual at the standard model is a left dual at the locally small model.** If `N` is a
left dual of `K` in `D(𝒪_X)` for the monoidal structure of Stacks 0FPT at the standard model, then
it is one for `AlgebraicGeometry.Scheme.Modules.canonicalDerivedMonoidal` at the locally small
model; both models have the same objects. -/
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

end
