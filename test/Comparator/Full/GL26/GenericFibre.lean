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
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.GenericFibre

/-!
# Families of curves with elliptic generic fibre: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on Example 1.8, proved from the library's tagged
theorems.  This is a part of the solution module `Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
  DCAG.Examples.Elliptic DCAG.IntegralTransform
  DCAG.IntegralTransform.Elliptic DCAG.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

section GenericFibre

attribute [local instance] pointTopology

section

variable {S : Scheme.{u}} [IsIntegral S] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of (S.residueField (genericPoint S)))) [Smooth c] [IsProper c]
  [GeometricallyConnected c]

/-- **Example 1.8**, by `DCAG.Examples.Elliptic.exists_model_isOpen_FMLocus_idealSheaf`. -/
theorem ex_generic_elliptic_fibration [CompactSpace S] (hreg : AlgebraicGeometry.IsRegular S)
    (hdS : topologicalKrullDim S = 1) (hdC : topologicalKrullDim C = 1) (hg : genus c = 1) :
    ∃ (Y : Scheme.{u}) (f : Y ⟶ S) (q : C ⟶ Y) (_ : IsProper f), Flat f ∧
      topologicalKrullDim Y = 2 ∧ IsPullback q c f (S.fromSpecResidueField (genericPoint S)) ∧
      ∀ (B : BigFppfSite.{u}) (hBS : B.Contains S),
        haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hBS
        let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
        let F : schemeSpace (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj hBS) : BigFppfOver B S hBS) ⟶
          schemeSpace X := schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))
        let η : Pts (schemeSpace X) := (schemePointsHomeomorph B S hBS X).symm (genericPoint S)
        (∀ x : Representative (schemeSpace X), x.Represents η →
          IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform F F x.hom
            (idealSheaf F)) ∧
            IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform F F
              x.hom (idealSheaf F))) ∧
          IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
            {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  exact exists_model_isOpen_FMLocus_idealSheaf c hreg hdS hdC hg

/-- **Example 1.8**, the locus, by
`DCAG.Examples.Elliptic.isOpen_FMLocus_idealSheaf_structureSpaceMap`. -/
theorem ex_generic_elliptic_fibration_locus [IsNoetherian S] (hdS : topologicalKrullDim S ≤ 1)
    (hdC : topologicalKrullDim C = 1) (hg : genus c = 1) {Y : Scheme.{u}} (f : Y ⟶ S) [IsProper f]
    [Flat f] {q : C ⟶ Y} (sq : IsPullback q c f (S.fromSpecResidueField (genericPoint S)))
    {B : BigFppfSite.{u}} (hBS : B.Contains S) :
    haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f hBS
    let X : BigFppfOver B S hBS := Over.mk (𝟙 (B.obj hBS))
    let F : schemeSpace (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj hBS) : BigFppfOver B S hBS) ⟶
      schemeSpace X := schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))
    let η : Pts (schemeSpace X) := (schemePointsHomeomorph B S hBS X).symm (genericPoint S)
    (∀ x : Representative (schemeSpace X), x.Represents η →
      IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform F F x.hom
        (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (DCAG.IntegralTransform.fibreTransform F F x.hom
          (idealSheaf F))) ∧
      IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
        {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  exact isOpen_FMLocus_idealSheaf_structureSpaceMap c hdS hdC hg f sq B hBS _

end

/-- **Example 1.8**, the integers, by
`DCAG.Examples.Elliptic.finite_setOf_primeFieldPoint_notMem_FMLocus`. -/
theorem ex_generic_elliptic_fibration_integers {η : (⊤_ Scheme.{u} : Scheme.{u})}
    (hη : IsGenericPoint η ⊤) {C : Scheme.{u}}
    (c : C ⟶ Spec (.of ((⊤_ Scheme.{u}).residueField η))) [Smooth c] [IsProper c]
    [GeometricallyConnected c] (hdC : topologicalKrullDim C = 1) (hg : genus c = 1)
    {Y : Scheme.{u}} (f : Y ⟶ ⊤_ Scheme.{u}) [IsProper f] [Flat f] {q : C ⟶ Y}
    (sq : IsPullback q c f ((⊤_ Scheme.{u}).fromSpecResidueField η))
    {B : BigFppfSite.{u}} :
    haveI hBY : B.Contains Y := Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f
      B.contains_terminal
    let X : BigFppfOver B (⊤_ Scheme.{u}) B.contains_terminal :=
      Over.mk (𝟙 (B.obj B.contains_terminal))
    let F : schemeSpace (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj B.contains_terminal) :
      BigFppfOver B _ B.contains_terminal) ⟶
      schemeSpace X := schemeSpaceMap (Over.homMk ⟨f⟩ (Category.comp_id _))
    {ℓ : ℕ | ℓ.Prime ∧ ¬ ∀ x : Representative (schemeSpace X), CharP x.carrier ℓ →
      IsEquivalenceOn (Dqc _) (Dqc _) (DCAG.IntegralTransform.fibreTransform F F x.hom
        (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _)
          (DCAG.IntegralTransform.fibreTransform F F x.hom (idealSheaf F))}.Finite := by
  generalize (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f B.contains_terminal :
    B.Contains Y) = hBY
  intro X F
  obtain rfl : η = genericPoint (⊤_ Scheme.{u}) := hη.eq (genericPoint_spec _)
  let p : (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj B.contains_terminal) :
    BigFppfOver B _ B.contains_terminal) ⟶
    AlgebraicGeometry.BigFppfOver.terminalObj B _ B.contains_terminal :=
    Over.homMk ⟨f⟩ (Category.comp_id _)
  have : IsProper ((BigFppfOver.toScheme B _ B.contains_terminal).map p) := ‹IsProper f›
  have : Flat ((BigFppfOver.toScheme B _ B.contains_terminal).map p) := ‹Flat f›
  have : IsNoetherian ((BigFppfOver.toScheme B _ B.contains_terminal).obj X) :=
    isNoetherian_terminal
  have hF : IsProperHom F := (DCAG.Examples.Elliptic.isProper_yoneda_map_iff p).2 ‹_›
  have hfl : IsFlatHom F := isFlat_yoneda_map B _ B.contains_terminal p ‹_›
  have hN : IsNoetherianSpace (schemeSpace X) :=
    isNoetherian_yoneda_of_isNoetherian X
  have hK : DbCoh _ (idealSheaf F) :=
    (DbCoh _).prop_of_iso (nonempty_diagIdeal_iso F hF).some (dbCoh_diagIdeal F hN hF)
  refine ((finite_setOf_primeFieldPoint_notMem_FMLocus p hdC hg sq).image
    ((↑) : Nat.Primes → ℕ)).subset fun ℓ ⟨hℓ, h⟩ ↦ ⟨⟨ℓ, hℓ⟩, fun hmem ↦ h fun y hy ↦ ?_, rfl⟩
  have : Fact ℓ.Prime := ⟨hℓ⟩
  obtain ⟨x, hx, hxe⟩ := hmem
  have hy' : y.Represents (BaseChange.primeFieldPoint B ℓ) :=
    (BaseChange.represents_primeFieldPoint_iff B ℓ y).2 (CharP.cast_eq_zero _ ℓ)
  have he := (Openness.isOpen_FMLocus_and_preimage_FMLocus_eq_and_isEquivalenceOn_of_point_eq F F
    hN hF hfl hF hfl hK).2.2 x y (hx.trans hy'.symm) hxe
  exact ⟨he, (isEquivalenceOn_fibreTransform_idealSheaf_iff p y).1 he⟩

end GenericFibre

end GL26
