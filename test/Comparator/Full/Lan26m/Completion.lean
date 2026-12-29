/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Affine.Defs
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Supported.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldSpaceRingHom.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Localization.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.ZariskiSite.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicChain.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Koszul.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Limits.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Linear.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Defs
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ZariskiSite.Defs
import Preliminaries.Categories.ObjectProperty.RetractDense.Defs
import Preliminaries.Fields.KummerExtension.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.CrepantDivisor.Defs
import SchemeTheory.Divisors.DivisorFunctions.Defs
import SchemeTheory.Divisors.DivisorIdeal.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Hurwitz.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.Pairs.Defs
import SchemeTheory.Divisors.Ramification.Defs
import SchemeTheory.Divisors.RatAmple.Defs
import SchemeTheory.Divisors.RatCartier.Defs
import SchemeTheory.Divisors.RatCartier.Pullback.Defs
import SchemeTheory.Divisors.RatLinearEquivalence.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.RationalSection.Pullback.Defs
import SchemeTheory.Divisors.RegularPullback.Defs
import SchemeTheory.Divisors.RelativelyBig.Defs
import SchemeTheory.Divisors.RelativelyNef.Defs
import SchemeTheory.Divisors.StrictNormalCrossings.Defs
import SchemeTheory.Divisors.WeilDivisor.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.FieldTrace.Defs
import SchemeTheory.MorphismsOfSchemes.KummerCover.Defs
import SchemeTheory.MorphismsOfSchemes.Birational.LogResolution.Defs
import SchemeTheory.Divisors.BirationalTransform.Defs
import DerivedCategoriesInGeometry.Scheme.CanonicalDivisors.NormalModel.Discrepancy.Defs
import SchemeTheory.MorphismsOfSchemes.Birational.StrictTransform.Defs
import SchemeTheory.MorphismsOfSchemes.NormalizationIn.Defs
import SchemeTheory.PropertiesOfSchemes.ExcellentOverRat.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Modules.ModulesLinearOver.Defs
import Preliminaries.CommutativeAlgebra.KummerAlgebra.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import AlgebraicSpaceTheory.ToricSpaces.Defs
import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
import SchemeTheory.PropertiesOfSchemes.AmplePullback.Affine
import SchemeTheory.Divisors.ReesAlgebra.BlowUp
import SchemeTheory.Divisors.EffectiveCartierAffineLocal
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Compactification.ShriekComposition
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RightAdjointPushforward.FiniteTwistedInverseImage
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekDualizingComplexOfCharts
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekEtale
import SchemeTheory.ConstructionsOfSchemes.FunctionField.DominantMap
import SchemeTheory.Divisors.Containing
import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
import SchemeTheory.MorphismsOfSchemes.Birational.Stability
import SchemeTheory.MorphismsOfSchemes.Closure.SchemeTheoreticallyDense
import SchemeTheory.MorphismsOfSchemes.Projective.BaseChange
import SchemeTheory.Varieties.NormalizationBaseChangeBirational.Basic
import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.BlowupPropernessAndStrictTransformImage
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentDevissageFiltration
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DerivedSupportTriangulated
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Dimension
import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.FormalFunctionsGeometricStalk
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullbackCompositionPullbackData
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedOnComplement
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTopDegree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedSingleCounit
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.InfinitesimalNeighbourhoodImmersion
import SchemeTheory.Varieties.NumericalIntersection
import Preliminaries.DerivedCategories.Quotient
import Preliminaries.MoreOnAlgebra.Tor.DerivedExtensionScalars
import Preliminaries.MoreOnAlgebra.Dualizing.Complex
import Preliminaries.MoreOnAlgebra.Excellent.Basic
import Mathlib.RingTheory.AdicCompletion.LocalRing
import Preliminaries.MoreOnAlgebra.EtaleCohomology.HenselianRings.HenselizationTower
import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
import Preliminaries.CommutativeAlgebra.Henselian.HenselizationUniversalProperty
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
import Mathlib.Algebra.Polynomial.Lifts
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.IsTensorProduct
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Preliminaries.CommutativeAlgebra.HenselizationUniverse.Basic
import Preliminaries.CommutativeAlgebra.AdicCompletion.EvalFactorPow
import Preliminaries.Tags.EgaSgaAttribute
import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.OfHenselization
import Preliminaries.CommutativeAlgebra.KrullDimension.SystemOfParameters.Regular
import Preliminaries.MoreOnAlgebra.RegularRingHom
import Preliminaries.CommutativeAlgebra.RegularLocalRing.SystemOfParameters
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.CompletedHenselization
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Completion
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.HenselianBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.LocalReduction.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.UnitTensor

/-!
# The solution of the third-tier comparator for [Lan26m]: completion and henselizations

The statements of `Preprints/Full/Lan26m.lean` on the passage to the completion and to the strict
henselization (Section 5), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory IsLocalRing
open DCAG DCAG.AlgebraicSpace DCAG.DirectImageLocalization
open DCAG.CategoricalPreliminaries DCAG.IntegralTransform
open DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {Y : AlgebraicSpaces B S hS}

variable {Y' : AlgebraicSpaces B S hS} {R R' : Type u} [CommRing R] [CommRing R'] [Algebra R R']
  {T T' : BigFppfOver B S hS} {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R)}
  {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of R')} {c : T' ⟶ T}
  {f : Y ⟶ Space.yonedaSpace B S hS T} {x : Pts (Space.yonedaSpace B S hS T)}
  {x' : Pts (Space.yonedaSpace B S hS T')}

/-- **Lemma 5.1**, by
`DCAG.DirectImageLocalization.exists_iso_unit_app_eq`. -/
theorem lem_completion_unit_tensor (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ σ : tensorObj ((push g).obj (structureObj Y')) E ≅ (push g).obj ((pull g).obj E),
      (pullPushAdj g).unit.app E = (tensorLeftUnitor Y).inv.app E ≫
        ((tensor Y).map (structureUnit g)).app E ≫ σ.hom :=
  exists_iso_unit_app_eq g hqc hqs hE

/-- **Lemma 5.1**, by
`DCAG.DirectImageLocalization.exists_distinguished_unit_app_tensorObj`. -/
theorem lem_completion_unit_tensor_cones (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) {K : D B S hS Y}
    {k : (push g).obj (structureObj Y') ⟶ K} {d : K ⟶ (structureObj Y)⟦(1 : ℤ)⟧}
    (hK : Triangle.mk (structureUnit g) k d ∈ distTriang _) {E : D B S hS Y} (hE : Dqc Y E) :
    ∃ (b : (push g).obj ((pull g).obj E) ⟶ tensorObj K E) (c : tensorObj K E ⟶ E⟦(1 : ℤ)⟧),
      Triangle.mk ((pullPushAdj g).unit.app E) b c ∈ distTriang _ :=
  exists_distinguished_unit_app_tensorObj g hqc hqs hK hE

/-- **Lemma 5.1**, by
`DCAG.DirectImageLocalization.isSplitMono_unit_app`. -/
theorem lem_completion_unit_tensor_left_inverses (g : Y' ⟶ Y) (hqc : IsQuasiCompact B S hS g.hom)
    (hqs : IsQuasiSeparated B S hS g.hom) (h : IsSplitMono (structureUnit g)) {E : D B S hS Y}
    (hE : Dqc Y E) : IsSplitMono ((pullPushAdj g).unit.app E) :=
  isSplitMono_unit_app g hqc hqs h hE

/-- **Lemma 5.2 (1)**, by
`DCAG.DirectImageLocalization.isProperHom_snd_and_preimage_eq`. -/
theorem lem_completion_flat_local_proper [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'} =
        ptsMap (pullback.fst f (representedSpaceMap B S hS c)) ⁻¹' (ptsMap f ⁻¹' {x}) :=
  isProperHom_snd_and_preimage_eq hc hR hf hx hx'

/-- **Lemma 5.2 (1)**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.pullback_snd_of_flat`. -/
theorem lem_completion_flat_local_proper_unit [Module.Flat R R'] (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) :=
  h.pullback_snd_of_flat hc hf

/-- **Lemma 5.2 (2)**, by
`DCAG.DirectImageLocalization.dbCohSupported_le_inverseImage_pull_fst`. -/
theorem lem_completion_flat_local_pullback_supports [IsLocalRing R] [IsLocalRing R']
    [IsNoetherianRing R] [IsNoetherianRing R'] [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    DbCohSupported Y (ptsMap f ⁻¹' {x}) ≤
      (DbCohSupported (pullback f (representedSpaceMap B S hS c))
        (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})).inverseImage
          (pull (pullback.fst f (representedSpaceMap B S hS c))) :=
  dbCohSupported_le_inverseImage_pull_fst hc hR hf hx hx'

/-- **Lemma 5.2 (2)**, by
`DCAG.DirectImageLocalization.exists_push_comp_pull_iso`. -/
theorem lem_completion_flat_local_pullback [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    ∃ φ : (Dqc Y).ι ⋙ push f ⋙ pull (representedSpaceMap B S hS c) ≅
        (Dqc Y).ι ⋙ pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
          push (pullback.snd f (representedSpaceMap B S hS c)),
      ∀ E, φ.hom.app E = smallEtaleDerivedModuleBaseChangeMap B S hS f
        (representedSpaceMap B S hS c) _ _ pullback.condition E.obj :=
  exists_push_comp_pull_iso hc hf

/-- **Lemma 5.2 (2)**, by
`DCAG.DirectImageLocalization.isZero_push_pull_and_map_eq_zero`. -/
theorem lem_completion_flat_local_pullback_kernel [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R'))) (hf : IsProperHom f) :
    (∀ E : D B S hS Y, Dqc Y E → IsZero ((push f).obj E) →
      IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj E))) ∧
    ∀ (E F : D B S hS Y) (α : E ⟶ F), Dqc Y E → Dqc Y F → (push f).map α = 0 →
      (push (pullback.snd f (representedSpaceMap B S hS c))).map
        ((pull (pullback.fst f (representedSpaceMap B S hS c))).map α) = 0 :=
  isZero_push_pull_and_map_eq_zero hc hf

/-- **Lemma 5.2 (3)**, by
`DCAG.DirectImageLocalization.supp_subset_and_isZero_push_of_pull`. -/
theorem lem_completion_flat_local_descent [IsLocalRing R] [IsLocalRing R'] [IsNoetherianRing R']
    [Module.Flat R R']
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R R')))
    (hR : (maximalIdeal R).map (algebraMap R R') = maximalIdeal R') (hf : IsProperHom f)
    (hx : IsClosedPt x) (hx' : IsClosedPt x') {C : D B S hS Y} (hC : Dqc Y C)
    (hs : supp _ ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C) ⊆
      ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'})
    (h : IsZero ((push (pullback.snd f (representedSpaceMap B S hS c))).obj
      ((pull (pullback.fst f (representedSpaceMap B S hS c))).obj C))) :
    supp Y C ⊆ ptsMap f ⁻¹' {x} ∧ IsZero ((push f).obj C) :=
  supp_subset_and_isZero_push_of_pull hc hR hf hx hx' hC hs h

/-- **Reminder 5.3**, by
`AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq`. -/
theorem remind_completion_completion (R : Type u) [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] :
    IsNoetherianRing (AdicCompletion (maximalIdeal R) R) ∧
      Module.Flat R (AdicCompletion (maximalIdeal R) R) ∧
      (maximalIdeal R).map (algebraMap R (AdicCompletion (maximalIdeal R) R)) =
        maximalIdeal (AdicCompletion (maximalIdeal R) R) ∧
      Function.Bijective (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R))) :=
  AdicCompletion.isNoetherianRing_and_flat_and_map_maximalIdeal_eq R

/-- **Proposition 5.4 (1)**, by
`DCAG.DirectImageLocalization.isEquivalenceOn_pull_adicCompletion`. -/
theorem prop_completion_equivalence [IsLocalRing R] [IsNoetherianRing R]
    {eR : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))))
    (hf : IsProperHom f) (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsEquivalenceOn (DbCohSupported Y (ptsMap f ⁻¹' {x}))
        (DbCohSupported (pullback f (representedSpaceMap B S hS c))
          (ptsMap (pullback.snd f (representedSpaceMap B S hS c)) ⁻¹' {x'}))
        (pull (pullback.fst f (representedSpaceMap B S hS c))) ∧
      IsEquivalenceOn (DbCohSupported (Space.yonedaSpace B S hS T) {x})
        (DbCohSupported (Space.yonedaSpace B S hS T') {x'})
        (pull (representedSpaceMap B S hS c)) ∧
      Nonempty ((DbCohSupported Y (ptsMap f ⁻¹' {x})).ι ⋙ push f ⋙
          pull (representedSpaceMap B S hS c) ≅
        (DbCohSupported Y (ptsMap f ⁻¹' {x})).ι ⋙
          pull (pullback.fst f (representedSpaceMap B S hS c)) ⋙
            push (pullback.snd f (representedSpaceMap B S hS c))) :=
  isEquivalenceOn_pull_adicCompletion hc hf hx hx'

/-- **Proposition 5.4 (2)**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_iff_adicCompletion`. -/
theorem prop_completion_ff [IsLocalRing R] [IsNoetherianRing R]
    {eR : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal R) R))}
    (h : IsStructureUnitIso f)
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eR.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap R (AdicCompletion (maximalIdeal R) R))))
    (hf : IsProperHom f) (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x') :
    IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      ((quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful ↔
        (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :=
  full_and_faithful_quotientPush_iff_adicCompletion h hc hf hT hT' hp hx hx'

/-- **Lemma 5.5**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_isHenselization`. -/
theorem lem_completion_henselian {A H : Type u} [CommRing A] [HenselianLocalRing A]
    [IsNoetherianRing A] [CommRing H] [IsLocalRing H] [Algebra A H]
    (K : Type u) [Field K] [Algebra (ResidueField A) K] [IsSepClosure (ResidueField A) K]
    [IsHenselization A K H] {e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of A)}
    {e' : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of H)}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      e'.hom ≫ Spec.map (CommRingCat.ofHom (algebraMap A H)))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (hΦ : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful :=
  full_and_faithful_quotientPush_of_isHenselization K hc hf h hT hT' hp hx hx' hΦ

/-- **Theorem 5.6 (1)**, by
`isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization`. -/
theorem thm_residue_proper [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    {eA : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eA.hom ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
          ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
            (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f) :
    IsNoetherianSpace (Space.yonedaSpace B S hS T') ∧
      IsNoetherianSpace (pullback f (representedSpaceMap B S hS c)) ∧
      IsProperHom (pullback.snd f (representedSpaceMap B S hS c)) ∧
      IsStructureUnitIso (pullback.snd f (representedSpaceMap B S hS c)) ∧
      (IsRegularSpace Y → IsRegularSpace (pullback f (representedSpaceMap B S hS c))) :=
  isProperHom_and_isStructureUnitIso_pullback_snd_completion_strictHenselization K hc hf h

/-- **Theorem 5.6 (2)**, by
`full_and_faithful_quotientPush_of_completion_strictHenselization`. -/
theorem thm_residue_ff [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    {eA : (BigFppfOver.toScheme B S hS).obj T' ≅ Spec (.of (AdicCompletion (maximalIdeal A) A))}
    (hc : (BigFppfOver.toScheme B S hS).map c ≫ e.hom =
      eA.hom ≫ Spec.map (CommRingCat.ofHom
        ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
          ((algebraMap (AdicCompletion (maximalIdeal R) R) A).comp
            (algebraMap R (AdicCompletion (maximalIdeal R) R))))))
    (hf : IsProperHom f) (h : IsStructureUnitIso f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (hT' : IsNoetherianSpace (Space.yonedaSpace B S hS T'))
    (hp : IsProperHom (pullback.snd f (representedSpaceMap B S hS c)))
    (hx : IsClosedPt x) (hx' : IsClosedPt x')
    (hΦ : (quotientPush _ hT' hp hx').Full ∧ (quotientPush _ hT' hp hx').Faithful) :
    (quotientPush f hT hf hx).Full ∧ (quotientPush f hT hf hx).Faithful :=
  full_and_faithful_quotientPush_of_completion_strictHenselization K hc hf h hT hT' hp hx hx' hΦ

/-- **Remark 5.8**, by
`DCAG.DirectImageLocalization.HasFullyFaithfulDirectImages.of_ringEquiv`. -/
theorem rem_ff_supported_isomorphism_ff {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasFullyFaithfulDirectImages B S hS A) :
    HasFullyFaithfulDirectImages B S hS A' :=
  h.of_ringEquiv E

/-- **Remark 5.8**, by
`DCAG.DirectImageLocalization.HasEquivalenceDirectImages.of_ringEquiv`. -/
theorem rem_ff_supported_isomorphism_eq {A A' : Type u} [CommRing A] [CommRing A']
    (E : A ≃+* A') (h : HasEquivalenceDirectImages B S hS A) :
    HasEquivalenceDirectImages B S hS A' :=
  h.of_ringEquiv E

/-- **Proposition 5.9 (1)**, by
`DCAG.DirectImageLocalization.hasEquivalenceDirectImages_of_isRegularLocalRing`. -/
theorem prop_local_reduction_regular (A : Type u) [CommRing A] [IsRegularLocalRing A] :
    HasEquivalenceDirectImages B S hS A :=
  hasEquivalenceDirectImages_of_isRegularLocalRing A

/-- **Proposition 5.9 (2)**, by
`HasFullyFaithfulDirectImages.of_completion_strictHenselization`. -/
theorem prop_local_reduction_complete [IsLocalRing R] [IsNoetherianRing R] {A : Type u} [CommRing A]
    [IsLocalRing A] [Algebra (AdicCompletion (maximalIdeal R) R) A]
    (K : Type u) [Field K] [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsSepClosure (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A]
    (h : HasFullyFaithfulDirectImages B S hS (AdicCompletion (maximalIdeal A) A)) :
    HasFullyFaithfulDirectImages B S hS R :=
  .of_completion_strictHenselization K h

end

end Lan26m
