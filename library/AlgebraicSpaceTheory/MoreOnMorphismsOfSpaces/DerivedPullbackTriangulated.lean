/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/PseudoCoherent/DerivedPullbackTriangulated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.DerivedPullbackComposition
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.RelativelyPerfect
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationComposition
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullbackExists
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Preliminaries.Categories.Adjunction.BaseChangeSquare
public import Preliminaries.CohomologyOnSites.DerivedPullback.CompositionOfToposHom
public import Preliminaries.CohomologyOnSites.DerivedPullback.DerivedPullbackExistence

/-!
# The derived pullback is triangulated

## Main results

* `isTriangulated_smallEtaleDerivedModulePullback`: for a morphism `f` of algebraic spaces, the
  derived pullback `Lf^*` is a triangulated functor.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 06YY
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPullbackOfToposHom
open DCAG.Cohomology.DerivedPullbackCompositionOfToposHom
  (isIso_derivedPullbackComparison_app_isKFlat)

namespace AlgebraicGeometry.Space

universe u

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The category of modules on the small étale site of an algebraic space is abelian. This is
Mathlib's instance with its universes given, for use as a local instance where they are not
determined. -/
abbrev abelianSmallEtaleModules (X : AlgebraicSpaces B S hS) :
    Abelian (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
  SheafOfModules.instAbelian.{u, u, u, u + 1} (ringedToposStructureRingSheaf B S hS X)

attribute [local instance 2000] abelianSmallEtaleModules

/-- The derived pullback along a morphism of algebraic spaces commutes with shifts. -/
instance instCommShiftSmallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) : (smallEtaleDerivedModulePullback B S hS f).CommShift ℤ :=
  instCommShiftDerivedPullback (X := smallEtaleRingedTopos B S hS X)
    (Y := smallEtaleRingedTopos B S hS Y) (smallEtaleRingedToposHom B S hS f)

/-- Each morphism of the derived category of `𝒪_Y`-modules is isomorphic to one given by a morphism
of K-flat complexes. -/
private theorem essSurj_mapArrow_isKFlat (Y : AlgebraicSpaces B S hS) :
    ((DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS Y)).ι ⋙ DerivedCategory.Qh).mapArrow.EssSurj := by
  let W := smallEtaleModuleQuasiIso B S hS Y
  let P : ObjectProperty (HomotopyCategory
      (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) (ComplexShape.up ℤ)) :=
    DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
      (Y := smallEtaleRingedTopos B S hS Y)
  have : (LeftDerivedByResolutions.inclusionLocalizerMorphism W P).HasLeftResolutions :=
    fun M ↦ by
      obtain ⟨K, hK, s, hs⟩ :=
        DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.hasResolutions_isKFlat
          (Y := smallEtaleRingedTopos B S hS Y) M
      exact ⟨{ X₁ := ⟨K, hK⟩, w := s, hw := hs }⟩
  have := LeftDerivedByResolutions.isLocalizedEquivalence_inclusionLocalizerMorphism W P
  have := LeftDerivedByResolutions.hasRightCalculusOfFractions_inverseImage_ι W P
  have : (P.ι ⋙ DerivedCategory.Qh).IsLocalization (W.inverseImage P.ι) :=
    LocalizerMorphism.IsLocalizedEquivalence.isLocalization
      (LeftDerivedByResolutions.inclusionLocalizerMorphism W P) DerivedCategory.Qh
  exact Localization.essSurj_mapArrow_of_hasRightCalculusOfFractions
    (P.ι ⋙ DerivedCategory.Qh) (W.inverseImage P.ι)

/-- The derived pullback along a morphism of algebraic spaces is triangulated. -/
instance isTriangulated_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) : (smallEtaleDerivedModulePullback B S hS f).IsTriangulated := by
  let P := DCAG.Cohomology.DerivedPullbackPushforwardAdjunction.IsKFlat
    (Y := smallEtaleRingedTopos B S hS Y)
  have := essSurj_mapArrow_isKFlat B S hS Y
  have := Functor.IsLeftDerivedFunctor.natTrans_commShift
    (smallEtaleDerivedModulePullback B S hS f) (smallEtaleDerivedModulePullbackComparison B S hS f)
    (smallEtaleModuleQuasiIso B S hS Y) ℤ
  apply Functor.isTriangulated_of_rightExtension (smallEtaleDerivedModulePullback B S hS f)
    (smallEtaleDerivedModulePullbackComparison B S hS f)
  intro K L g
  obtain ⟨a, ⟨ea⟩⟩ := Functor.EssSurj.mem_essImage
    (F := (P.ι ⋙ DerivedCategory.Qh).mapArrow) (Arrow.mk g)
  refine ⟨CochainComplex.mappingCone.triangleh (P.ι.map a.hom).out,
    HomotopyCategory.mappingCone_triangleh_distinguished _, ?_, ?_, ?_, ?_⟩
  · exact isIso_derivedPullbackComparison_app_isKFlat
      (smallEtaleRingedToposHom B S hS f) _ a.left.property
  · exact isIso_derivedPullbackComparison_app_isKFlat
      (smallEtaleRingedToposHom B S hS f) _ a.right.property
  · exact isIso_derivedPullbackComparison_app_isKFlat
      (smallEtaleRingedToposHom B S hS f) _
      (DCAG.Sheaves.RingedToposDerivedPullback.isKFlat_mappingCone (P.ι.map a.hom).out
        a.left.property a.right.property)
  · exact ⟨eqToIso (congrArg (fun m ↦ Arrow.mk (DerivedCategory.Qh.map m))
      (HomotopyCategory.quotient_map_out (P.ι.map a.hom))) ≪≫ ea⟩

/-- The derived pullback along a morphism of algebraic spaces is additive. -/
instance additive_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) :
    (smallEtaleDerivedModulePullback B S hS f).Additive := by
  have := isTriangulated_smallEtaleDerivedModulePullback B S hS f
  infer_instance

/-- The derived pullback along a morphism of algebraic spaces preserves zero morphisms. -/
instance preservesZeroMorphisms_smallEtaleDerivedModulePullback {X Y : AlgebraicSpaces B S hS}
    (f : X ⟶ Y) : (smallEtaleDerivedModulePullback B S hS f).PreservesZeroMorphisms := by
  have := additive_smallEtaleDerivedModulePullback B S hS f
  infer_instance

end AlgebraicGeometry.Space

end
