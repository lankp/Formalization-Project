/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.SitesAndSheaves.QuasiCompact.CoveringSetOfObjects
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.ResolutionPropertyAmple
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.DerivedEquivalence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
public import Preliminaries.MoreOnAlgebra.Koszul.Tensor.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Basic
public import TopicsForDerivedCategoriesInGeometry.RelativelyQuasiPerfect.BoxGeneration.BoxProduct

/-!
# Koszul objects on an algebraic space over an affine scheme

Let `R` be the ring of global functions of an affine scheme and let `f : Y ⟶ Spec R` be a morphism
from an algebraic space.  For `x₁, …, x_q ∈ R`, the morphisms `ι : R ⟶ K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` and
`π : K(x₁)[-1] ⊗^L ⋯ ⊗^L K(x_q)[-1] ⟶ R` induce morphisms `ι_C : C ⟶ Lf^*(K(x₁) ⊗^L ⋯) ⊗^L C` and
`π_C : Lf^*(K(x₁)[-1] ⊗^L ⋯) ⊗^L C ⟶ C`, natural in `C ∈ D(Y)`.  The object
`K(x₁) ⊗^L ⋯ ⊗^L K(x_q)` is represented by the Koszul complex of `x₁, …, x_q`, by
`DerivedCategory.Koszul.nonempty_derivedKoszul_iso_obj`.

## Main definitions

* `DCAG.DirectImageLocalization.pullAffine`: the functor `Lf^* : D(R) ⥤ D(Y)`.
* `DCAG.DirectImageLocalization.tensorPullAffineUnitIso`: `Lf^*R ⊗^L C ≅ C`.
* `DCAG.DirectImageLocalization.koszulι`, `koszulπ`: the morphisms `ι_C` and `π_C`, as
  natural transformations.

## References

* [Lan26m] P. Lank, §2.5, before Lemma 2.16.
* [Stacks] The Stacks Project, Tag 0621.

## Tags

Koszul complex, algebraic space, derived pullback, derived tensor product
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open AlgebraicGeometry.BigFppfOver MonoidalCategory DerivedCategory.DerivedTensor
open DCAG.AlgebraicSpace DCAG.IntegralTransform DCAG.BaseChange

namespace DCAG.DirectImageLocalization

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {U : BigFppfOver B S hS}
  [IsAffine ((toScheme B S hS).obj U)] {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Affine.space U)

/-- The functor `Lf^* : D(R) ⥤ D(Y)` for a morphism `f : Y ⟶ Spec R`. -/
def pullAffine : DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) ⥤ D B S hS Y :=
  Affine.derivedAssociated U ⋙ pull f

/-- `Lf^* R ≅ 𝒪_Y`. -/
def pullAffineUnitIso : (pullAffine f).obj (𝟙_ _) ≅ structureObj Y :=
  (pull f).mapIso ((Affine.derivedAssociated U).mapIso (unitIso _) ≪≫
      representedAffineDerivedAssociatedSingleUnitIso B S hS U 0) ≪≫
    smallEtaleDerivedPullbackUnitIso B S hS f

/-- `Lf^* R ⊗^L C ≅ C`, naturally in `C`. -/
def tensorPullAffineUnitIso : (tensor Y).obj ((pullAffine f).obj (𝟙_ _)) ≅ 𝟭 (D B S hS Y) :=
  (tensor Y).mapIso (pullAffineUnitIso f) ≪≫ tensorLeftUnitor Y

variable (x : List Γ((toScheme B S hS).obj U, ⊤))

/-- The morphisms `ι_C : C ⟶ Lf^*(K(x₁) ⊗^L ⋯ ⊗^L K(x_q)) ⊗^L C`, natural in `C`. -/
def koszulι : 𝟭 (D B S hS Y) ⟶
    (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.obj x)) :=
  (tensorPullAffineUnitIso f).inv ≫ (tensor Y).map ((pullAffine f).map (DerivedCategory.Koszul.ι x))

/-- The morphisms `π_C : Lf^*(K(x₁)[-1] ⊗^L ⋯ ⊗^L K(x_q)[-1]) ⊗^L C ⟶ C`, natural in `C`. -/
def koszulπ : (tensor Y).obj ((pullAffine f).obj (DerivedCategory.Koszul.dualObj x)) ⟶
    𝟭 (D B S hS Y) :=
  (tensor Y).map ((pullAffine f).map (DerivedCategory.Koszul.π x)) ≫ (tensorPullAffineUnitIso f).hom

end DCAG.DirectImageLocalization
