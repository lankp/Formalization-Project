/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/ProperFlatSingleDegreeRankLocus.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SingleDegreeFreeGeometricPoint
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.LocallyFree
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallZariskiSite
public import Preliminaries.SheavesOfModules.LocallyFree
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.TorIndependentDerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import Preliminaries.ModulesOnSites.Spaces.SmallEtaleFlatTopos
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.FlatAlgebraBaseChange

/-!
# The locus where `Rf_{T,*}𝓕_T` is locally free of given rank in one degree

Let `f : X ⟶ Y` be a flat, quasi-compact and quasi-separated morphism of algebraic spaces and
`𝓕` a quasi-coherent `𝒪_X`-module flat over `Y`. The formation of `K = Rf_*𝓕` commutes with
arbitrary base change (Stacks 08IR), so if `K` is perfect, then for `i, r ∈ ℤ` there is an open
subspace `V ⊆ Y` such that a morphism `T ⟶ Y` factors through `V` exactly when `Rf_{T,*}𝓕_T` is
a finite locally free module of rank `r` placed in degree `i`. This is the argument of the proof
of Stacks 0E6A, whose remaining input is the perfectness of `K` (Stacks 0CTM); the open subspace
comes from Stacks 0D20.

## Main results

* `AlgebraicGeometry.Space.torIndependent_of_isFlat_left`: a flat morphism is Tor independent
  of every morphism into its target.
* The reduction of Stacks 0E6A to perfectness of `Rf_*𝓕`, in the namespace
  `AlgebraicGeometry.Space`:
  `exists_openSubspace_iff_isFiniteLocallyFreeOfIntRankInDegree_derivedModulePushforward`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **A flat morphism is Tor independent of every morphism into its target.** If
`f : X ⟶ Y` is flat, then `X` and `Y'` are Tor independent over `Y` (Stacks 08IP) for every
`g : Y' ⟶ Y`: the étale local rings of `X` are flat over those of `Y`. -/
theorem torIndependent_of_isFlat_left {X Y' Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (g : Y' ⟶ Y) (hf : IsFlat B S hS f.hom) :
    TorIndependent X.2 Y'.2 Y.2 f.hom g.hom := by
  intro x y h
  refine ⟨etaleLocalRingMap X.2 f.hom x, etaleLocalRingMap Y'.2 g.hom y,
    etaleLocalRingMap_isEtaleLocalRingMap X.2 f.hom x,
    etaleLocalRingMap_isEtaleLocalRingMap Y'.2 g.hom y, ?_⟩
  exact @RingTheory.TorIndependence.torIndependent_of_flat_left _ _ _ _ _ _
    (etaleLocalRingMap X.2 f.hom x).toAlgebra
    ((eqToHom (congrArg (etaleLocalRing B S hS Y.1) h) ≫
      CommRingCat.ofHom (etaleLocalRingMap Y'.2 g.hom y)).hom).toAlgebra
    ((isFlat_iff_forall_etaleLocalRingMap_flat B S hS f).1 hf x)

end AlgebraicGeometry.Space

end
