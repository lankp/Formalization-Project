/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Affine.Defs
import FourierMukai.AlgebraicSpace.Birational.Defs
import FourierMukai.AlgebraicSpace.Coherent.Supported.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Defs
import FourierMukai.AlgebraicSpace.FieldSpaceRingHom.Defs
import FourierMukai.AlgebraicSpace.Localization.Defs
import FourierMukai.AlgebraicSpace.OverRat.Defs
import FourierMukai.AlgebraicSpace.QuasiExcellent.Defs
import FourierMukai.AlgebraicSpace.ZariskiSite.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.DirectImageLocalization.AcyclicChain.Defs
import FourierMukai.DirectImageLocalization.BaseIdeal.Defs
import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.DirectImageLocalization.Koszul.Defs
import FourierMukai.DirectImageLocalization.Limits.Defs
import FourierMukai.DirectImageLocalization.Linear.Defs
import FourierMukai.DirectImageLocalization.LocalReduction.Defs
import FourierMukai.DirectImageLocalization.ZariskiSite.Defs
import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense.Defs
import FourierMukai.ForMathlib.FieldTheory.KummerExtension.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.CrepantDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorFunctions.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Hurwitz.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Pairs.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.Ramification.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RationalSection.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RegularPullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyBig.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.StrictNormalCrossings.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.WeilDivisor.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.FieldTrace.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.KummerCover.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.LogResolution.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.Discrepancy.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.NormalizationIn.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Properties.ExcellentOverRat.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.ForStacks.RingTheory.KummerAlgebra.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.Toric.Space.Defs
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.RingSheafProductFactor
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Duality.Compactification.ShriekComposition
import StacksFrontier.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import StacksFrontier.AlgebraicGeometry.Duality.RelativeDualizing.DerivedStalkModel
import StacksFrontier.AlgebraicGeometry.Duality.RightAdjointPushforward.FiniteTwistedInverseImage
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekEtale
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Containing
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Stability
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
import StacksFrontier.AlgebraicGeometry.NormalizationBaseChangeBirational.Basic
import StacksFrontier.AlgebraicGeometry.Spaces.BlowupPropernessAndStrictTransformImage
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedImmersionStructureSheafCoherent
import StacksFrontier.AlgebraicGeometry.Spaces.ClosedSubspaceIdealOrderIso
import StacksFrontier.AlgebraicGeometry.Spaces.CoherentDevissageFiltration
import StacksFrontier.AlgebraicGeometry.Spaces.DerivedSupportTriangulated
import StacksFrontier.AlgebraicGeometry.Spaces.Dimension
import StacksFrontier.AlgebraicGeometry.Spaces.FormalFunctionsGeometricStalk
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.Proper
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.DerivedPullbackCompositionPullbackData
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedOnComplement
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTopDegree
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedSingleCounit
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Thickenings.InfinitesimalNeighbourhoodImmersion
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import StacksFrontier.CategoryTheory.Triangulated.Quotient
import StacksFrontier.Homology.Tor.DerivedExtensionScalars
import StacksFrontier.RingTheory.Dualizing.Complex
import StacksFrontier.RingTheory.Excellent.Basic
import StacksFrontier.RingTheory.Henselian.HenselizationCompletion
import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization
import StacksFrontier.RingTheory.KrullDimension.SystemOfParameters.Regular
import StacksFrontier.RingTheory.Regular.RegularRingHom
import StacksFrontier.RingTheory.RegularLocalRing.SystemOfParameters
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Basic
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Dualizing
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.ProperTrace.Finite

/-!
# The solution of the third-tier comparator for [Lan26m]: trace maps

The statements of `Preprints/Full/Lan26m.lean` on trace maps (Reminder 9.7 (2) and Lemma 9.8),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

/-! ### Section 9: trace maps -/

section FiniteTrace

open Stacks.Duality Stacks.AlgebraicGeometry.DerivedAffinePushforward

attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Reminder 9.7 (2)**, by `Stacks.Duality.exists_iso_derivedHomSheaf_qcqsTrace`. -/
theorem remind_vanishing_dualizing_trace_finite {Y W : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian Y] [AlgebraicGeometry.IsNoetherian W] (g : Y ⟶ W) [IsFinite g]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ e : (derivedPushforwardOverRing.{u} g).obj ((properShriek g).obj M).obj ≅
        (pushforwardRingModelEquiv g).functor.obj
          ((derivedHomSheaf g).obj ((structureSheafModelEquiv W).inverse.obj M.obj)),
      ((qcqsTrace g).app M).hom =
        (derivedPushforwardOverRingCompRestrictScalarsIso.{u} g).hom.app
            ((properShriek g).obj M).obj ≫
          (scalarRestriction g).mapDerivedCategory.map e.hom ≫
            (scalarRestrictionAdjunctionLS g).counit.app M.obj :=
  have : PseudoCoherent g := (pseudoCoherent_iff_locallyOfFiniteType g).2 inferInstance
  exists_iso_derivedHomSheaf_qcqsTrace g M hM

end FiniteTrace

section TraceMaps

open Stacks.Duality

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- **Reminder 9.7 (2)**, by `Stacks.Duality.bijective_pushforwardQCoh_map_comp_qcqsTrace`. -/
theorem remind_vanishing_dualizing_trace {Y W : Scheme.{u}} [CompactSpace Y]
    [QuasiSeparatedSpace Y] [CompactSpace W] [QuasiSeparatedSpace W] (g : Y ⟶ W)
    (L : quasiCoherentDerivedCategory Y) (M : quasiCoherentDerivedCategory W) :
    Function.Bijective fun φ : L ⟶ (properShriek g).obj M ↦
      (pushforwardQCoh g).map φ ≫ (qcqsTrace g).app M :=
  bijective_pushforwardQCoh_map_comp_qcqsTrace g L M

/-- **Reminder 9.7 (2)**, by `Stacks.Duality.nonempty_upperShriek_iso_properShriek`. -/
theorem remind_vanishing_dualizing_trace_restriction {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y W : FTS S} (g : Y ⟶ W) [IsProper g.left]
    (j : CompactificationOf (Over.mk g.left)) :
    Nonempty (pushforwardQCoh g.left ⊣ properShriek g.left) ∧
      Nonempty (compactificationUpperShriek g j ≅
        (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W.left ⥤ _) ⋙
          properShriek g.left) :=
  ⟨⟨twistedInverseImageAdjunction g.left _⟩, nonempty_upperShriek_iso_properShriek g j⟩

/-- **Lemma 9.8 (1)**, by `Stacks.Duality.existsUnique_iso_qcqsTrace_comp`. -/
theorem lem_vanishing_trace_composition {Y' Y W : Scheme.{u}} [CompactSpace Y']
    [QuasiSeparatedSpace Y'] [CompactSpace Y] [QuasiSeparatedSpace Y] [CompactSpace W]
    [QuasiSeparatedSpace W] (g : Y' ⟶ Y) (h : Y ⟶ W) (M : quasiCoherentDerivedCategory W) :
    ∃! ψ : (properShriek (g ≫ h)).obj M ≅ (properShriek g).obj ((properShriek h).obj M),
      (qcqsTrace (g ≫ h)).app M = (pushforwardQCoh (g ≫ h)).map ψ.hom ≫
        (pushforwardQCohComp g h).inv.app _ ≫
          (pushforwardQCoh h).map ((qcqsTrace g).app ((properShriek h).obj M)) ≫
            (qcqsTrace h).app M :=
  existsUnique_iso_qcqsTrace_comp g h M

/-- **Lemma 9.8 (2)**, by `Stacks.Duality.exists_iso_pullbackQCoh_map_qcqsTrace`. -/
theorem lem_vanishing_trace_flat {W W' Y Y' : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian W'] [AlgebraicGeometry.IsNoetherian Y]
    [AlgebraicGeometry.IsNoetherian Y'] {p' : Y' ⟶ Y} {h' : Y' ⟶ W'} {h : Y ⟶ W} {p : W' ⟶ W}
    [IsProper h] [Flat p] (sq : IsPullback p' h' h p) (M : quasiCoherentDerivedCategory W)
    (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    ∃ α : (pullbackQCoh p').obj ((properShriek h).obj M) ≅
        (properShriek h').obj ((pullbackQCoh p).obj M),
      (pullbackQCoh p).map ((qcqsTrace h).app M) =
        baseChangeQCoh sq ((properShriek h).obj M) ≫ (pushforwardQCoh h').map α.hom ≫
          (qcqsTrace h').app ((pullbackQCoh p).obj M) :=
  exists_iso_pullbackQCoh_map_qcqsTrace sq M hM

/-- **Lemma 9.8 (3)**, by `Stacks.Duality.isIso_pullbackQCoh_map_qcqsTrace`. -/
theorem lem_vanishing_trace_iso {W Y : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]
    [AlgebraicGeometry.IsNoetherian Y] (h : Y ⟶ W) [IsProper h] (W₁ : W.Opens) [IsIso (h ∣_ W₁)]
    (M : quasiCoherentDerivedCategory W) (hM : DerivedCategoryB.IsBoundedBelow M.obj) :
    IsIso ((pullbackQCoh W₁.ι).map ((qcqsTrace h).app M)) :=
  isIso_pullbackQCoh_map_qcqsTrace h W₁ M hM

end TraceMaps

end

end Lan26m
