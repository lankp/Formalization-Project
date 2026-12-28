/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import FourierMukai.BaseChange.Adjoints.Defs
import FourierMukai.BaseChange.Cube.Defs
import FourierMukai.BaseChange.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Duality.Defs
import FourierMukai.Examples.Defs
import FourierMukai.Examples.EllipticFibration.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.IntegralTransform.Kernels.Induced.Defs
import FourierMukai.Mates.Defs
import FourierMukai.Mates.Monoidal.Defs
import FourierMukai.Mates.PullPush.Defs
import FourierMukai.Openness.Defs
import FourierMukai.Perfectness.Defs
import FourierMukai.Reflexivity.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleHigherDirectImageRestriction
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Basic
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Perfect.SupportedClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineDirectImageFree
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSubmodulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.AlgebraicClosureSite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompactImageFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InverseImageSliceTensor
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOpenLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import FourierMukai.Examples.EllipticFibration.GenericFibre

/-!
# Families of curves with elliptic generic fibre: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on Example 1.8, proved from the library's tagged
theorems.  This is a part of the solution module `FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
  FourierMukai.Examples.Elliptic FourierMukai.IntegralTransform
  FourierMukai.IntegralTransform.Elliptic FourierMukai.Openness

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

section GenericFibre

attribute [local instance] pointTopology

section

variable {S : Scheme.{u}} [IsIntegral S] {C : Scheme.{u}}
  (c : C ⟶ Spec (.of (S.residueField (genericPoint S)))) [Smooth c] [IsProper c]
  [GeometricallyConnected c]

/-- **Example 1.8**, by `FourierMukai.Examples.Elliptic.exists_model_isOpen_FMLocus_idealSheaf`. -/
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
          IsEquivalenceOn (Dqc _) (Dqc _) (FourierMukai.IntegralTransform.fibreTransform F F x.hom
            (idealSheaf F)) ∧
            IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform F F
              x.hom (idealSheaf F))) ∧
          IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
            {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  exact exists_model_isOpen_FMLocus_idealSheaf c hreg hdS hdC hg

/-- **Example 1.8**, the locus, by
`FourierMukai.Examples.Elliptic.isOpen_FMLocus_idealSheaf_structureSpaceMap`. -/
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
      IsEquivalenceOn (Dqc _) (Dqc _) (FourierMukai.IntegralTransform.fibreTransform F F x.hom
        (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _) (FourierMukai.IntegralTransform.fibreTransform F F x.hom
          (idealSheaf F))) ∧
      IsOpen (FMLocus F F (idealSheaf F)) ∧ η ∈ FMLocus F F (idealSheaf F) ∧
        {s : Pts (schemeSpace X) | IsClosedPt s ∧ s ∉ FMLocus F F (idealSheaf F)}.Finite := by
  exact isOpen_FMLocus_idealSheaf_structureSpaceMap c hdS hdC hg f sq B hBS _

end

/-- **Example 1.8**, the integers, by
`FourierMukai.Examples.Elliptic.finite_setOf_primeFieldPoint_notMem_FMLocus`. -/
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
      IsEquivalenceOn (Dqc _) (Dqc _) (FourierMukai.IntegralTransform.fibreTransform F F x.hom
        (idealSheaf F)) ∧
        IsEquivalenceOn (DbCoh _) (DbCoh _)
          (FourierMukai.IntegralTransform.fibreTransform F F x.hom (idealSheaf F))}.Finite := by
  generalize (Scheme.size_lt_of_locallyOfFiniteType_of_quasiCompact f B.contains_terminal :
    B.Contains Y) = hBY
  intro X F
  obtain rfl : η = genericPoint (⊤_ Scheme.{u}) := hη.eq (genericPoint_spec _)
  let p : (Over.mk (⟨f⟩ : B.obj hBY ⟶ B.obj B.contains_terminal) :
    BigFppfOver B _ B.contains_terminal) ⟶
    AlgebraicSpace.baseObject B _ B.contains_terminal :=
    Over.homMk ⟨f⟩ (Category.comp_id _)
  have : IsProper ((BigFppfOver.toScheme B _ B.contains_terminal).map p) := ‹IsProper f›
  have : Flat ((BigFppfOver.toScheme B _ B.contains_terminal).map p) := ‹Flat f›
  have : IsNoetherian ((BigFppfOver.toScheme B _ B.contains_terminal).obj X) :=
    isNoetherian_terminal
  have hF : IsProperHom F := (FourierMukai.Examples.Elliptic.isProper_yoneda_map_iff p).2 ‹_›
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
