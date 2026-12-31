/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SpaceDerivedCategory.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; notation.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedModulePushforward
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesAbelianSmallEtale
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentSeparator
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentWeakSerreUnconditional
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleChartSchemeSiteLimits
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleGlobalSections
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomAnyModel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DerivedHomDuality.Duality
public import Preliminaries.CohomologyOnSites.Cech.ComplexOverTheTerminalSlice
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.DerivedCategories.DerivedCategory.PostcomposedTotalRightDerived
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral

/-!
# The derived category of `𝒪_X`-modules on an algebraic space, at the standard model

For an algebraic space `X` over a scheme `S` of a big fppf site `B`, the unbounded derived category
`D(𝒪_X)` of the `𝒪_X`-modules on the small étale site of `X`, at the module universe `u` of the
structure rings, **at the standard model** `CategoryTheory.HasDerivedCategory.standard` (morphisms
in `Type (u + 1)`), with its cohomology and single-degree functors and the subcategory
`D_QCoh(𝒪_X)`.

## Main definitions

* `AlgebraicGeometry.Space.spaceHasDerivedCategory X`: the standard model, as a term.
* `AlgebraicGeometry.Space.spaceDerivedCategory X`: `D(𝒪_X)` at that model.
* `AlgebraicGeometry.Space.spaceDerivedHomology` and `AlgebraicGeometry.Space.spaceDerivedSingle`:
  the cohomology functors and the single-degree functors at that model.
* `AlgebraicGeometry.Space.spaceQuasicoherentProp X`: `D_QCoh(𝒪_X)` as a property of the objects
  of `spaceDerivedCategory X`, with its triangulated structure
  `AlgebraicGeometry.Space.isTriangulated_spaceQuasicoherentProp`.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The standard model of the derived category of the `𝒪_X`-modules of an algebraic space, as a
term (no instance is declared). -/
abbrev spaceHasDerivedCategory (X : AlgebraicSpaces B S hS) :
    @HasDerivedCategory.{u + 1} (Modules.{u, u} B S hS X.1 X.2) _
      (modulesAbelianSmallEtale B S hS X.1 X.2) :=
  @HasDerivedCategory.standard _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)

/-- `D(𝒪_X)`: the unbounded derived category of `𝒪_X`-modules on the small étale site of an
algebraic space, at the standard model. -/
abbrev spaceDerivedCategory (X : AlgebraicSpaces B S hS) :=
  @DerivedCategory (Modules.{u, u} B S hS X.1 X.2) _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X)

/-- The cohomology sheaf functor `Hⁿ : D(𝒪_X) ⥤ Mod(𝒪_X)` at the standard model. -/
abbrev spaceDerivedHomology (X : AlgebraicSpaces B S hS) (n : ℤ) :
    spaceDerivedCategory B S hS X ⥤ Modules.{u, u} B S hS X.1 X.2 :=
  @DerivedCategory.homologyFunctor _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X) n

/-- The functor `Mod(𝒪_X) ⥤ D(𝒪_X)` placing a module in degree `n`, at the standard model. -/
abbrev spaceDerivedSingle (X : AlgebraicSpaces B S hS) (n : ℤ) :
    Modules.{u, u} B S hS X.1 X.2 ⥤ spaceDerivedCategory B S hS X :=
  @DerivedCategory.singleFunctor _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X) n

/-- `D_QCoh(𝒪_X)`, as a property of the objects of `spaceDerivedCategory X`: every cohomology sheaf
is quasi-coherent (Stacks 071X). -/
abbrev spaceQuasicoherentProp (X : AlgebraicSpaces B S hS) :
    ObjectProperty (spaceDerivedCategory B S hS X) :=
  @DerivedCategoryB.derivedCategoryB _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X)
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))

/-! ### The triangulated structure of `spaceDerivedCategory` -/

/-- The shift functors of `D(𝒪_X)` are additive. -/
instance additive_shiftFunctor_spaceDerivedCategory (X : AlgebraicSpaces B S hS) (n : ℤ) :
    (shiftFunctor (spaceDerivedCategory B S hS X) n).Additive :=
  @DerivedCategory.instAdditiveShiftFunctorInt _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X) n

/-- `D(𝒪_X)` is pretriangulated. -/
instance pretriangulatedSpaceDerivedCategory (X : AlgebraicSpaces B S hS) :
    Pretriangulated (spaceDerivedCategory B S hS X) :=
  @DerivedCategory.instPretriangulated _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X)

/-- `D(𝒪_X)` is triangulated. -/
instance isTriangulated_spaceDerivedCategory (X : AlgebraicSpaces B S hS) :
    IsTriangulated (spaceDerivedCategory B S hS X) :=
  @DerivedCategory.instIsTriangulated _ _ (modulesAbelianSmallEtale B S hS X.1 X.2)
    (spaceHasDerivedCategory B S hS X)

/-- `D_QCoh(𝒪_X)` is closed under isomorphisms in `D(𝒪_X)`. -/
instance isClosedUnderIsomorphisms_spaceQuasicoherentProp (X : AlgebraicSpaces B S hS) :
    (spaceQuasicoherentProp B S hS X).IsClosedUnderIsomorphisms :=
  ⟨fun e h n ↦ SheafOfModules.IsQuasicoherentOnSite.of_iso
    ((spaceDerivedHomology B S hS X n).mapIso e) (h n)⟩

/-- `D_QCoh(𝒪_X)` is a triangulated subcategory of `D(𝒪_X)`. -/
instance isTriangulated_spaceQuasicoherentProp (X : AlgebraicSpaces B S hS) :
    (spaceQuasicoherentProp B S hS X).IsTriangulated :=
  @DerivedCategoryB.derivedCategoryB_isTriangulated _ _
    (modulesAbelianSmallEtale B S hS X.1 X.2) (spaceHasDerivedCategory B S hS X) _
    (@WeakSerre.isWeakSerre_of_isWeakSerreClass _ _ (modulesAbelianSmallEtale B S hS X.1 X.2) _
      (quasicoherentSheaves_isWeakSerreClass_schemeUniverse B S hS X.1 X.2))

end AlgebraicGeometry.Space

end
