/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.Affine.Defs
import FourierMukai.AlgebraicSpace.Birational.Defs
import FourierMukai.AlgebraicSpace.DerivedCategory.Defs
import FourierMukai.AlgebraicSpace.EtaleLocalRing.Defs
import FourierMukai.AlgebraicSpace.EulerCharacteristic.Defs
import FourierMukai.AlgebraicSpace.FieldSpaceRingHom.Defs
import FourierMukai.AlgebraicSpace.Localization.Defs
import FourierMukai.AlgebraicSpace.OverRat.Defs
import FourierMukai.AlgebraicSpace.QuasiExcellent.Defs
import FourierMukai.AlgebraicSpace.ZariskiSite.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.DirectImageLocalization.Defs
import FourierMukai.DirectImageLocalization.Koszul.Defs
import FourierMukai.DirectImageLocalization.Limits.Defs
import FourierMukai.DirectImageLocalization.Linear.Defs
import FourierMukai.DirectImageLocalization.LocalReduction.Defs
import FourierMukai.DirectImageLocalization.ZariskiSite.Defs
import FourierMukai.ForMathlib.CategoryTheory.ObjectProperty.RetractDense.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.DivisorIdeal.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatAmple.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatCartier.Pullback.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RatLinearEquivalence.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Divisors.RelativelyNef.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.NormalModel.BirationalTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Morphisms.Birational.StrictTransform.Defs
import FourierMukai.ForStacks.AlgebraicGeometry.Spaces.ModulesLinearOver.Defs
import FourierMukai.RelativelyPerfect.Defs
import StacksFrontier.AlgebraicGeometry.AmplePullback.Affine
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.BlowUp
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierAffineLocal
import StacksFrontier.AlgebraicGeometry.Duality.UpperShriekDualizingComplexOfCharts
import StacksFrontier.AlgebraicGeometry.FunctionField.DominantMap
import StacksFrontier.AlgebraicGeometry.MoreMorphisms.RelativeRegularImmersion.Containing
import StacksFrontier.AlgebraicGeometry.Morphisms.Birational.Basic
import StacksFrontier.AlgebraicGeometry.Morphisms.Closure.SchemeTheoreticallyDense
import StacksFrontier.AlgebraicGeometry.Morphisms.Projective.BaseChange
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
import StacksFrontier.AlgebraicGeometry.Variety.NumericalIntersection
import StacksFrontier.CategoryTheory.Triangulated.Quotient
import StacksFrontier.RingTheory.Henselian.HenselizationCompletion
import StacksFrontier.RingTheory.Henselian.StrictHenselization.OfHenselization
import FourierMukai.AlgebraicSpace.Birational.BlowupNowhereDense
import FourierMukai.ForStacks.AlgebraicGeometry.Duality.RegularShiftedInvertible
import StacksFrontier.AlgebraicGeometry.Blowup.ExceptionalCartier
import StacksFrontier.AlgebraicGeometry.Blowup.IsomorphismOffCenter.Basic
import StacksFrontier.AlgebraicGeometry.Blowup.ReesAlgebra.Projective
import StacksFrontier.AlgebraicGeometry.Divisors.EffectiveCartierComplement

/-!
# The solution of the third-tier comparator for [Lan26m]: blow-ups and dualizing complexes

The statements of `Preprints/Full/Lan26m.lean` on blow-ups and on dualizing complexes of schemes
(Section 8), proved from the library's tagged theorems and those of AxiomMath.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe u

section BlowUp

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- **Reminder 8.6**, by
AxiomMath's `AlgebraicGeometry.isProjective_blowUpToBase` and
`AlgebraicGeometry.isIso_blowUp_restrict_compl_support`. -/
theorem remind_blow_up [IsNoetherian X] :
    IsProjective (blowUpToBase I) ∧ IsIso (blowUpToBase I ∣_ I.support.compl) :=
  ⟨isProjective_blowUpToBase I fun U ↦
      (IsLocallyNoetherian.component_noetherian U).noetherian (I.ideal U),
    isIso_blowUp_restrict_compl_support I⟩

/-- **Reminder 8.6**, by
AxiomMath's `Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal` and
`Stacks.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor`, and
`AlgebraicGeometry.Scheme.IdealSheafData.dense_blowUpToBase_preimage_compl_support`. -/
theorem remind_blow_up_exceptional_divisor :
    Stacks.Divisors.IsEffectiveCartierDivisor (I.comap (blowUpToBase I)) ∧
      Scheme.Opens.IsSchemeTheoreticallyDense (I.comap (blowUpToBase I)).support.compl ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) :=
  ⟨Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I,
    Stacks.Divisors.isSchemeTheoreticallyDense_compl_of_isEffectiveCartierDivisor _
      (Stacks.Blowup.isEffectiveCartierDivisor_exceptionalIdeal I),
    I.dense_blowUpToBase_preimage_compl_support⟩

/-- **Reminder 8.6**, by
`AlgebraicGeometry.Scheme.IdealSheafData.isBirational_blowUpToBase_of_isNowhereDense` and
`AlgebraicGeometry.Scheme.IdealSheafData.dense_and_dense_and_isIso_blowUpToBase`. -/
theorem remind_blow_up_birational [IsNoetherian X] (hI : IsNowhereDense (I.support : Set X)) :
    IsProjective (blowUpToBase I) ∧ IsBirational (blowUpToBase I) ∧
      Dense (I.support.compl : Set X) ∧
      Dense (blowUpToBase I ⁻¹ᵁ I.support.compl : Set (blowUp I)) ∧
      IsIso (blowUpToBase I ∣_ I.support.compl) :=
  ⟨(remind_blow_up I).1, Scheme.IdealSheafData.isBirational_blowUpToBase_of_isNowhereDense hI,
    Scheme.IdealSheafData.dense_and_dense_and_isIso_blowUpToBase hI⟩

end BlowUp

section Dualizing

open Stacks.Duality CategoryTheory.Limits

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
attribute [local instance] MvPolynomial.gradedAlgebra

/-- **Lemma 8.10**, by
AxiomMath's `Stacks.Duality.isDualizingComplex_upperShriek_obj`. -/
theorem lem_unit_generic_dualizing {S Z : Scheme.{u}} [AlgebraicGeometry.IsNoetherian S] (g : Z ⟶ S)
    [IsProper g] (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((upperShriek (ftsHomToBase g) j).obj K).obj :=
  isDualizingComplex_upperShriek_obj (ftsHomToBase g) j K hK

/-- **Lemma 8.10**, by
`Stacks.Duality.exists_isInvertible_iso_shift_restrict_upperShriek`. -/
theorem lem_unit_generic_dualizing_components {S Z : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] (hZ : IsRegular Z) (g : Z ⟶ S) [IsProper g]
    (j : CompactificationOf (Over.mk (ftsHomToBase g).left))
    (K : quasiCoherentDerivedCategory S) (hK : IsDualizingComplex K.obj)
    (Z₀ : Z.Opens) (z : Z) (hZ₀ : (Z₀ : Set Z) = connectedComponent z) :
    ∃ (L : Z₀.toScheme.Modules) (m : ℤ),
      SheafOfModules.IsInvertible Z₀.toScheme.sheaf.obj Z₀.toScheme.ringCatSheaf.property L ∧
      Nonempty ((Scheme.Modules.restrictFunctor Z₀.ι).mapDerivedCategory.obj
        ((upperShriek (ftsHomToBase g) j).obj K).obj ≅
          ((DerivedCategory.singleFunctor Z₀.toScheme.Modules 0).obj L)⟦m⟧) :=
  exists_isInvertible_iso_shift_restrict_upperShriek hZ g j K hK Z₀ z hZ₀

end Dualizing

end

end Lan26m
