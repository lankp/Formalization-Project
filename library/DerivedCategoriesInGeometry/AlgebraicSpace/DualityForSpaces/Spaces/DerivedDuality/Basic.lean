/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DerivedDuality/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleEquiUniverseModel
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModuleCohomologyFilteredColimitsSpaceTypeU
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentDerivedCategory
public import Preliminaries.DerivedCategories.DerivedQCoh.DerivedEquivalence
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorMonoidalClosed

/-!
# The derived category of an algebraic space and its derived internal Hom

Let `X` be an algebraic space over a scheme `S`. Its `𝒪_X`-modules,
`AlgebraicGeometry.Space.Modules`, are the sheaves of modules on the small étale ringed site of
`X`, an `AlgebraicGeometry.RingedSite.{u + 1, u, u}`. The derived internal Hom
`RSheafHom_{𝒪_X}(-, -)` of `D(𝒪_X)` is built in this development for ringed sites whose objects,
morphisms and sections lie in one universe, because the internal Hom complex of Stacks 0A8Z raises
the module universe of a site whose objects lie in `Type (u + 1)`.

The small étale site is essentially `u`-small, and
`AlgebraicGeometry.Space.modulesEquivModelModules` identifies the `𝒪_X`-modules with the sheaves
of modules on its equi-universe model `AlgebraicGeometry.Space.smallEtaleModelRingedSite`, an
`AlgebraicGeometry.RingedSite.{u, u, u}`. This file transports the derived internal Hom of the
model back to `D(𝒪_X)` along the derived equivalence of that identification. This is the device
the development already uses for the derived tensor–Hom statements on an algebraic space
(Stacks 0E4Q).

## Main definitions

* `AlgebraicGeometry.Space.DerivedModules`: `D(𝒪_X)`, at the model of the derived category at
  which the dualizing complexes of Stacks 0E4Z are defined.
* `AlgebraicGeometry.Space.modelDerivedEquivalence`: `D(𝒪_X) ≌ D(𝒪_{model})`.

## Implementation notes

The derived categories are written at `CategoryTheory.HasDerivedCategory.standard`, explicitly,
since the dualizing complexes of Stacks 0E4Z
(`AlgebraicGeometry.Space.IsDualizingComplexOnSpace`) and the derived biduality morphism of the
model (`AlgebraicGeometry.RingedSite.derivedBiduality`) are stated there; no instance of that
model is declared.

## References

* [Stacks Project, Tag 0E4Z](https://stacks.math.columbia.edu/tag/0E4Z)
* [Stacks Project, Tag 0A97](https://stacks.math.columbia.edu/tag/0A97)
* [Stacks Project, Tag 07UA](https://stacks.math.columbia.edu/tag/07UA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- The equi-universe model of the small étale site of `F` has binary products: it is equivalent
to the small étale site, which has them. -/
instance smallEtaleModelRingedSite_hasBinaryProducts :
    HasBinaryProducts (smallEtaleModelRingedSite B S hS F hF).C := by
  change HasBinaryProducts (SmallEtaleModel B S hS F)
  have := (smallEtaleModelEquivalence B S hS F).isEquivalence_functor
  exact Adjunction.hasLimitsOfShape_of_equivalence (smallEtaleModelEquivalence B S hS F).functor

/-- Sheaves of modules on the equi-universe model of the small étale ringed site of `F`. -/
abbrev ModelModules :=
  SheafOfModules.{u}
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleModelRingedSite B S hS F hF).O)

/-- `D(𝒪_X)`: the derived category of the `𝒪_X`-modules of the algebraic space `F`, at the
standard model, at which the dualizing complexes of Stacks 0E4Z are defined. -/
abbrev DerivedModules :=
  @DerivedCategory (Modules.{u, u} B S hS F hF) _ _ (HasDerivedCategory.standard _)

/-- The derived category of the sheaves of modules on the equi-universe model, at the standard
model. -/
abbrev ModelDerivedModules :=
  @DerivedCategory (ModelModules B S hS F hF) _ _ (HasDerivedCategory.standard _)

/-- **`D(𝒪_X) ≌ D(𝒪_{model})`**: the equivalence of derived categories induced by the
identification `AlgebraicGeometry.Space.modulesEquivModelModules` of the `𝒪_X`-modules with the
sheaves of modules on the equi-universe model. -/
def modelDerivedEquivalence : DerivedModules B S hS F hF ≌ ModelDerivedModules B S hS F hF :=
  letI := additive_modulesEquivModelModules_functor B S hS F hF
  @DCAG.DerivedQCoh.Equivalence.mapDerivedCategory _ _ _ (HasDerivedCategory.standard _) _ _ _
    (HasDerivedCategory.standard _) (modulesEquivModelModules B S hS F hF) _

end AlgebraicGeometry.Space

end
