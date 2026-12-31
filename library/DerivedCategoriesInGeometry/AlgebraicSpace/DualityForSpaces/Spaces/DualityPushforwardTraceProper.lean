/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityPushforwardTraceProper.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FiniteDirectImageVanishing
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingIdealChain
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiAffineTfaeComplete
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedVariants
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineEtaleSheafifySections
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.CohomologyBaseChangeCoefficients
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPushforwardCoherentProperSupport
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PseudoCoherentIffCoherentHomology
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceCriterion
public import Preliminaries.CohomologyOfSheaves.Leray.ModuleSheafSpectralSequence
public import Preliminaries.CohomologyOnSites.Slice.FlatLocality
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowNaturalTransformations
public import Preliminaries.DerivedCategories.DerivedCategory.BoundedSerreInducedTStructure
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessEssentiallySmall
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.CohomologyOfSchemes.TwistCohomologyFiniteness.Basic
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjStandardOpenScalars
public import SchemeTheory.ConstructionsOfSchemes.ModuleHomGlue.Pullback
public import SchemeTheory.ConstructionsOfSchemes.Morphism.Twist
public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SymmetricAlgebraGrading
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineVeroneseNaturality
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.Divisors.AssociatedPoints.Vanishing
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.TwistedSheaf.StepAssembly
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
import Preliminaries.Tags.StacksAttribute

/-!
# The trace map on derived internal Homs for a proper morphism

## Main results

* `AlgebraicGeometry.Space.derivedCategoryBMinus_derivedModulePushforward`: the derived direct image
  along a proper morphism to a Noetherian algebraic space maps `D^-_Coh` to `D^-_Coh`.
* `AlgebraicGeometry.Space.isIso_smallEtalePushforwardTrace_of_isProper`: for such a morphism,
  `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is an isomorphism for `L` in `D^-_Coh` and `K` in
  `D^+_QCoh`.

## References

* [Stacks Project, Tag 0GG5](https://stacks.math.columbia.edu/tag/0GG5)
* [Stacks Project, Tag 08FA](https://stacks.math.columbia.edu/tag/08FA)
* [Stacks Project, Tag 08IK](https://stacks.math.columbia.edu/tag/08IK)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite Pretriangulated

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}
  (f : X ⟶ Y)

/-- The truncation `τ_{≥ m} E` of a bounded above complex with coherent cohomology is bounded with
coherent cohomology. -/
private theorem derivedCategoryBBounded_truncGE_obj (m : ℤ)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2) E) :
    DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2)
      ((DerivedCategory.TStructure.t.truncGE m).obj E) := by
  have hBX := WeakSerre.isWeakSerre_of_isWeakSerreClass (isCoherent.{u, u} B S hS X.1 X.2)
  obtain ⟨b, hb⟩ := hE.1
  refine ⟨⟨⟨m, fun j hj => DerivedCategory.isZero_of_isGE _ m j hj⟩, ⟨b, fun j hj => ?_⟩⟩,
    DerivedCategoryB.derivedCategoryB_truncGE_obj _ hBX m E hE.2⟩
  by_cases hjm : m ≤ j
  · exact (hb j hj).of_iso ((DerivedCategory.truncGECompHomologyFunctorIso m j hjm).app E).symm
  · exact DerivedCategory.isZero_of_isGE _ m j (by lia)

/-- Let `f : X ⟶ Y` be proper with `Y` Noetherian. If `E` is bounded with coherent cohomology, then
so is `Rf_* E`. -/
private theorem derivedCategoryBBounded_derivedModulePushforward_of_isProper
    (hf : IsProper B S hS f.hom) (hY : IsNoetherian B S hS Y.1)
    (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS X.1 X.2) E) :
    DerivedCategoryB.derivedCategoryBBounded (isCoherent.{u, u} B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj E) :=
  derivedCategoryBBounded_derivedModulePushforward B S hS f hf.2.1.1 hY _ hE fun j => by
    have := (hE.2 j).toIsCoherentOnSite
    have := isFiniteTypeOnSite_of_isCoherentOnSite B S hS X
      ((DerivedCategory.homologyFunctor _ j).obj E)
    have hF := isClosed_supportOfSheaf_of_isFiniteTypeOnSite B S hS X.1 X.2
      ((DerivedCategory.homologyFunctor _ j).obj E)
    exact ⟨hF, isProperOver_of_isProper B S hS X.2 Y.2 f.hom hf.2.1.1 hf _ hF⟩

/-- Let `f : X ⟶ Y` be a proper morphism to a Noetherian algebraic space. Then `Rf_*` maps
`D^-_Coh(𝒪_X)` to `D^-_Coh(𝒪_Y)`. -/
theorem derivedCategoryBMinus_derivedModulePushforward (hf : IsProper B S hS f.hom)
    (hY : IsNoetherian B S hS Y.1) (E : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hE : DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2) E) :
    DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS Y.1 Y.2)
      ((derivedModulePushforward B S hS f).obj E) := by
  have hEq : QcohDerived B S hS X E := fun i => (hE.2 i).toIsQuasicoherentOnSite
  have hQX := WeakSerre.isWeakSerre_of_isWeakSerreClass
    (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
      ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)))
  obtain ⟨N, hN⟩ := exists_isLE_derivedModulePushforward_obj f hf.2.1.2
    (isQuasiSeparated_of_isSeparated B S hS hf.1) hY.1
  obtain ⟨b, hb⟩ := hE.1
  have hEb : E.IsLE b := (DerivedCategory.isLE_iff E b).2 fun i hi => hb i hi
  refine ⟨⟨b + N, fun i hi => ?_⟩, fun i => ?_⟩
  · have := hN E hEq b hEb
    exact DerivedCategory.isZero_of_isLE _ (b + N) i hi
  · let m := i - N
    let T := (DerivedCategory.TStructure.t.triangleLTGE m).obj E
    have hT' := (derivedModulePushforward B S hS f).map_distinguished T
      (DerivedCategory.TStructure.t.triangleLTGE_distinguished m E)
    have hlt : QcohDerived B S hS X ((DerivedCategory.TStructure.t.truncLT m).obj E) :=
      DerivedCategoryB.derivedCategoryB_truncLT_obj _ hQX m E hEq
    have hltLE : ((DerivedCategory.TStructure.t.truncLT m).obj E).IsLE (m - 1) :=
      DerivedCategory.TStructure.t.isLE_truncLT_obj _ _ _ (by clear * -; lia)
    have h₁ : ((derivedModulePushforward B S hS f).mapTriangle.obj T).obj₁.IsLE (m - 1 + N) :=
      hN _ hlt (m - 1) hltLE
    have hiso := DerivedCategory.isIso_homologyMap_mor₂_of_isLE₁ _ hT' i (m - 1 + N) h₁
      (by clear * - m; lia)
    have hcoh := derivedCategoryBBounded_derivedModulePushforward_of_isProper f hf hY _
      (derivedCategoryBBounded_truncGE_obj m E hE)
    exact (isCoherent.{u, u} B S hS Y.1 Y.2).prop_of_iso
      (asIso ((DerivedCategory.homologyFunctor _ i).map
        ((derivedModulePushforward B S hS f).mapTriangle.obj T).mor₂)).symm (hcoh.2 i)

/-- Let `f : X ⟶ Y` be a proper morphism of Noetherian algebraic spaces, `L` in `D^-_Coh(𝒪_X)` and
`K` in `D^+_QCoh(𝒪_Y)`. Then the map `Rf_* RHom(L, a(K)) ⟶ RHom(Rf_* L, K)` is an isomorphism. -/
@[stacks 0GG5]
theorem isIso_smallEtalePushforwardTrace_of_isProper (hf : IsProper B S hS f.hom)
    (hX : IsNoetherian B S hS X.1) (hY : IsNoetherian B S hS Y.1)
    (L : DerivedCategory (Modules.{u, u} B S hS X.1 X.2))
    (hL : DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2) L)
    (K : DerivedCategory (Modules.{u, u} B S hS Y.1 Y.2))
    (hK : DerivedCategoryB.derivedCategoryBPlus
      (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
        ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Y.1 Y.2).O))) K) :
    IsIso (smallEtalePushforwardTrace f hX.1 hX.2.1 hY.2.1
      ⟨L, fun i => (hL.2 i).toIsQuasicoherentOnSite⟩ ⟨K, hK.2⟩) := by
  have hfL := derivedCategoryBMinus_derivedModulePushforward f hf hY L hL
  refine isIso_smallEtalePushforwardTrace_of_isPseudoCoherent f hX.1 hX.2.1 hY.2.1 _ _ hY.1
    hK.1 ?_ ?_
  · exact (isPseudoCoherent_iff_isCoherent_homology X hX
      ⟨L, fun i => (hL.2 i).toIsQuasicoherentOnSite⟩).2 ⟨hL.1, hL.2⟩
  · exact (isPseudoCoherent_iff_isCoherent_homology Y hY
      ⟨_, fun i => (hfL.2 i).toIsQuasicoherentOnSite⟩).2 ⟨hfL.1, hfL.2⟩

end AlgebraicGeometry.Space

end
