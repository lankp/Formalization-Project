/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
import TopicsForDerivedCategoriesInGeometry.Perfectness.Defs
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TriangulatedCategories.WeakApproximability.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedClassicalGenerator
import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmodulePushforward
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedQuasicoherentDerived
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import SchemeTheory.Varieties.Curve.Defs
import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.IdealSheafResults
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.TrivialDualizingSheaf
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.NonSmoothCubic

/-!
# Elliptic fibrations: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on elliptic fibrations (Section 11), proved from the
library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.Examples.Elliptic
  DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic
  DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The isomorphism between two cones of a morphism of a pretriangulated category. -/
private noncomputable def coneIso {C : Type*} [Category* C] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {X Y Z Z' : C} {f : X ⟶ Y} {v : Y ⟶ Z} {w : Z ⟶ X⟦(1 : ℤ)⟧} {v' : Y ⟶ Z'}
    {w' : Z' ⟶ X⟦(1 : ℤ)⟧} (h : Triangle.mk f v w ∈ distTriang C)
    (h' : Triangle.mk f v' w' ∈ distTriang C) : Z ≅ Z' :=
  Triangle.π₃.mapIso (isoTriangleOfIso₁₂ _ _ h h' (Iso.refl _) (Iso.refl _) (by simp))

/-- **Lemma 11.1**, by `DCAG.Examples.Elliptic.isRelativelyPerfect_fst_snd_diagCone`. -/
theorem lem_ideal_sheaf_relatively_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) (C : D B S hS (Limits.pullback f f))
    (v : (push (pullback.diagonal f)).obj (IntegralTransform.structureObj Y) ⟶ C)
    (w : C ⟶ (IntegralTransform.structureObj (Limits.pullback f f))⟦(1 : ℤ)⟧)
    (hC : Triangle.mk (structureUnit (pullback.diagonal f)) v w ∈
      distTriang (D B S hS (Limits.pullback f f))) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.fst f f) C ∧
      DCAG.RelativelyPerfect.IsRelativelyPerfect (pullback.snd f f) C := by
  let e := coneIso (structureConeTriangle_distinguished (pullback.diagonal f)) hC
  have h := isRelativelyPerfect_fst_snd_diagCone f hf hfl
  exact ⟨RelativelyPerfect.isRelativelyPerfect_of_iso e h.1,
    RelativelyPerfect.isRelativelyPerfect_of_iso e h.2⟩

/-- **Example 11.3** over a field, by
`DCAG.Examples.Elliptic.isEllipticFibration_pullback_snd_schemeSpaceMap`. -/
theorem ex_elliptic_fibrations {k : Type u} [Field k] (hk : B.Contains (Spec (.of k)))
    (σ : Spec (.of k) ⟶ S) {Y : Scheme.{u}} (f : Y ⟶ Spec (.of k)) [IsProper f]
    (hf : IsGenusOneCurve f)
    (hω : AlgebraicGeometry.SheafOfModules.IsTrivial Y.presheaf Y.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField f)) :
    IsEllipticFibration (pullback.snd (Examples.overFieldHom hS hk σ f)
      (Examples.overFieldHom hS hk σ f)) :=
  have : IsProper (Y := Spec (.of k))
      ((BigFppfOver.toScheme B S hS).map (Examples.overFieldSiteHom hS hk σ f)) := ‹IsProper f›
  isEllipticFibration_pullback_snd_schemeSpaceMap (Examples.overFieldSiteHom hS hk σ f) hf hω

/-- **Example 11.3**, the fibres over a field, by
`DCAG.Examples.Elliptic.IsGenusOneCurve.fibre_pullback_snd`. -/
theorem ex_elliptic_fibrations_fibres {k : Type u} [Field k] {Y : Scheme.{u}}
    (f : Y ⟶ Spec (.of k)) [IsProper f] (hf : IsGenusOneCurve f)
    (hω : AlgebraicGeometry.SheafOfModules.IsTrivial Y.presheaf Y.ringCatSheaf.2
      (DCAG.Duality.dualizingSheafOverField f)) {L : Type u} [Field L] {y : Spec (.of L) ⟶ Y}
    {W : Scheme.{u}} {q : W ⟶ Limits.pullback f f} {ρ : W ⟶ Spec (.of L)}
    (sq : IsPullback q ρ (pullback.snd f f) y) :
    ∃ _ : IsProper ρ, IsIso ((Scheme.ΓSpecIso (.of L)).inv ≫ ρ.appTop) ∧
      AlgebraicGeometry.IsGorenstein W ∧ IsProjectiveMorphism ρ ∧ IsGenusOneCurve ρ ∧
        AlgebraicGeometry.SheafOfModules.IsTrivial W.presheaf W.ringCatSheaf.2
          (DCAG.Duality.dualizingSheafOverField ρ) :=
  hf.fibre_pullback_snd hω sq

/-- **Example 11.3** for self-products, by
`DCAG.Examples.Elliptic.IsEllipticFibration.pullback_snd_self`. -/
theorem ex_elliptic_fibrations_self_product {X Y : AlgebraicSpaces B S hS} {f : Y ⟶ X}
    (hf : IsEllipticFibration f) : IsEllipticFibration (pullback.snd f f) :=
  hf.pullback_snd_self

/-- **Example 11.3** for products, by `DCAG.Examples.Elliptic.isEllipticFibration_pullback`.
-/
theorem ex_elliptic_fibrations_product {S' X Y : AlgebraicSpaces B S hS} {g : X ⟶ S'} {f : Y ⟶ S'}
    (hg : IsEllipticFibration g) (hf : IsEllipticFibration f) :
    IsEllipticFibration (pullback.fst g f) ∧ IsEllipticFibration (pullback.snd g f) :=
  isEllipticFibration_pullback hg hf

/-- **Proposition 11.4**, by
`DCAG.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso`. -/
theorem prop_derived_pullback_ideal_sheaf {X Y T : AlgebraicSpaces B S hS} (f : Y ⟶ X) (t : T ⟶ X)
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    Nonempty (DCAG.IntegralTransform.baseChangeKernel f f t (idealSheaf f) ≅ idealSheaf
      (pullback.snd f t)) :=
  nonempty_baseChangeKernel_idealSheaf_iso f t hf hfl

end GL26
