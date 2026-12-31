/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.Simplicial.AbelianLowerShriek.Exact
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.CohomologyOnSites.TensorComplex.Restriction
public import Preliminaries.CohomologyOnSites.Slice.QuasiIsomorphismLocality
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import Preliminaries.CohomologyOfSheaves.TorAmplitude.FlatRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackLocallyFree
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional

/-!
# The structure sheaf in the derived category

The structure sheaf of an algebraic space as an object of the derived category and of `D_qc`, its
pullback, and the unit `𝒪_Y ⟶ Rg_*𝒪_X` of a morphism `g : X ⟶ Y`.

## Main definitions

* `IntegralTransform.structureObj`: `𝒪_X ∈ D(𝒪_X)`: the structure sheaf of the small étale site of
  `X`, in degree zero.
* `IntegralTransform.structureQcObj`: `𝒪_X` as an object of `D_qc(X)`.
* `IntegralTransform.Elliptic.pullStructureIso`: `Lg^*𝒪_Y ≅ 𝒪_X`.
* `IntegralTransform.Elliptic.structureUnit`: the unit `𝒪_Y ⟶ Rg_*𝒪_X`: the unit of `Lg^* ⊣ Rg_*` at
  `𝒪_Y`, followed by `Rg_*` of `Lg^*𝒪_Y ≅ 𝒪_X`.

## References

* [GL26] Guisado Villalgordo–Lank, *Relative Fourier–Mukai theory for algebraic spaces*
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

namespace DCAG.IntegralTransform

section

variable (X : AlgebraicSpaces B S hS)

/-- **`𝒪_X ∈ D(𝒪_X)`**: the structure sheaf of the small étale site of `X`, in degree zero.  It is
AxiomMath's `AlgebraicGeometry.Space.structureDerived X` in the spelling of the small étale site
(`structureObj_eq_structureDerived`).  An abbreviation, so that a morphism induced by an isomorphism
of modules is an isomorphism. -/
abbrev structureObj : D B S hS X :=
  (DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj
  (SheafOfModules.unit _)

end

/-- `𝒪_X` as an object of `D_qc(X)`.  An abbreviation, so that its underlying object is read as
`structureObj X` in the types of morphisms. -/
abbrev structureQcObj (X : AlgebraicSpaces B S hS) : (Dqc X).FullSubcategory :=
  ⟨structureObj X, fun i ↦ by
    have key {C : Type (u + 1)} [Category.{u + 1} C] [Abelian C] [HasDerivedCategory.{u + 1} C]
        (M : C) {i : ℤ} (hi : i ≠ 0) : IsZero ((DerivedCategory.homologyFunctor C i).obj
          ((DerivedCategory.singleFunctor C 0).obj M)) := by
      rcases lt_or_gt_of_ne hi with hi | hi
      · exact DerivedCategory.isZero_of_isGE _ 0 i hi
      · exact DerivedCategory.isZero_of_isLE _ 0 i hi
    by_cases hi : i = 0
    · subst hi
      exact SheafOfModules.IsQuasicoherentOnSite.of_iso
        ((DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _).symm
        (_root_.SheafOfModules.isQuasicoherentOnSite_unit _)
    · exact SheafOfModules.IsQuasicoherentOnSite.of_isZero (key _ hi)⟩

end DCAG.IntegralTransform

namespace DCAG.IntegralTransform.Elliptic

variable {X Y : AlgebraicSpaces B S hS} (g : X ⟶ Y)

/-- `Lg^*𝒪_Y ≅ 𝒪_X`: AxiomMath's `smallEtaleDerivedModulePullbackUnitIso`.  An abbreviation: it is
the notation of the statements for AxiomMath's isomorphism. -/
abbrev pullStructureIso : (pull g).obj (structureObj Y) ≅ structureObj X :=
  smallEtaleDerivedModulePullbackUnitIso g

/-- **The unit `𝒪_Y ⟶ Rg_*𝒪_X`**: the unit of `Lg^* ⊣ Rg_*` at `𝒪_Y`, followed by `Rg_*` of
`Lg^*𝒪_Y ≅ 𝒪_X`.  For `g` the diagonal of `f`, this is the unit
`𝒪_{Y ×_X Y} ⟶ R(Δ_f)_*𝒪_Y` of
[GL26, Lemma 11.1 (`lem:ideal_sheaf_relatively_perfect`)]. -/
def structureUnit : structureObj Y ⟶ (push g).obj (structureObj X) :=
  (pullPushAdj g).unit.app (structureObj Y) ≫ (push g).map (pullStructureIso g).hom

end DCAG.IntegralTransform.Elliptic
