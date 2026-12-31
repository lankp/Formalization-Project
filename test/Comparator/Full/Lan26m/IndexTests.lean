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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.NilpotentFiltration
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.IndexOne
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibreIndex
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.IndexTests

/-!
# The solution of the third-tier comparator for [Lan26m]: fibres of index one

The statements of `preprints/Full/Lan26m.lean` on coherent modules supported on a closed subspace
and on fibres of index one (Lemmas A.9 and A.10, Proposition A.11), proved from the library's tagged
theorems.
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

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

open AlgebraicGeometry.BigFppfOver

variable {V W X Y : AlgebraicSpaces B S hS} {U : BigFppfOver B S hS}

/-- **Lemma A.9**, by
`DCAG.AlgebraicSpace.exists_filtration_of_supportOfSheaf_subset`. -/
theorem lem_appendix_generation_nilpotent (hV : IsNoetherianSpace V) (ι : W ⟶ V)
    (hι : IsClosedImmersion B S hS ι.hom) {F : Space.Modules.{u, u} B S hS V.1 V.2}
    (hF : IsCoherent B S hS V.1 V.2 F)
    (hs : supportOfSheaf B S hS V.1 ((SheafOfModules.toSheaf _).obj F) ⊆ Set.range (ptsMap ι)) :
    ∃ n : ℕ, 1 ≤ n ∧ idealPowSubmodule (kernelIdealSheaf B S hS ι) n F = ⊥ ∧
      ∃ (Fil : ℕ → F.Submodule) (hFil : ∀ j, Fil (j + 1) ≤ Fil j), Fil 0 = ⊤ ∧ Fil n = ⊥ ∧
        ∀ j, IsCoherent B S hS V.1 V.2 (Fil j).toSheafOfModules ∧
          ∃ G : Space.Modules.{u, u} B S hS W.1 W.2, IsCoherent B S hS W.1 W.2 G ∧
            Nonempty (cokernel (DCAG.SheafOfModules.Submodule.homOfLE (hFil j)) ≅
              (modulePushforward B S hS ι).obj G) :=
  exists_filtration_of_supportOfSheaf_subset hV ι hι hF hs

/-- **Lemma A.10**, by
`DCAG.DirectImageLocalization.hasFibreIndexOne_of_iso_residueField`. -/
theorem lem_length [IsAffine ((toScheme B S hS).obj U)]
    [IsLocalRing Γ((toScheme B S hS).obj U, ⊤)] (g : V ⟶ Affine.space U)
    (hU : IsNoetherianSpace (Affine.space U)) (hg : IsProperHom g) {x : Pts (Affine.space U)}
    (hx : IsClosedPt x)
    (h : ∃ E : D B S hS V, DbCohSupported V (ptsMap g ⁻¹' {x}) E ∧
      Nonempty ((Affine.derivedGlobalSections U g).obj E ≅ (DerivedCategory.singleFunctor _ 0).obj
        (ModuleCat.of Γ((toScheme B S hS).obj U, ⊤)
          (IsLocalRing.ResidueField Γ((toScheme B S hS).obj U, ⊤))))) :
    HasFibreIndexOne g x :=
  hasFibreIndexOne_of_iso_residueField g hU hg hx h

/-- **Proposition A.11 (a)**, by
`DCAG.DirectImageLocalization.hasFibreIndexOne_of_isAlgClosed`. -/
theorem prop_index_tests_closed {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {x : Pts X} {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom]
    [IsAlgClosed r.carrier] : HasFibreIndexOne f x :=
  hasFibreIndexOne_of_isAlgClosed h hf hr

/-- **Proposition A.11 (a)**, by
`DCAG.AlgebraicSpace.isAlgClosed_carrier_of_isClosedPt`. -/
theorem prop_index_tests_closed_example {k : Type u} [Field k] [IsAlgClosed k]
    {hk : B.Contains (Spec (.of k))} {σ : Spec (.of k) ⟶ S} (hX : IsNoetherianSpace X)
    {g : X ⟶ fieldSpace hS hk σ} (hg : IsLocallyOfFiniteType B S hS g.hom) {x : Pts X}
    (hx : IsClosedPt x) {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] :
    IsAlgClosed r.carrier :=
  isAlgClosed_carrier_of_isClosedPt hX hg hx hr

/-- **Proposition A.11 (b)**, by
`DCAG.DirectImageLocalization.hasFibreIndexOne_of_dimension_le_two`. -/
theorem prop_index_tests_dim {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts X} {r : Representative X} (hr : r.Represents x)
    (h2 : dimension B S hS (pullback f r.hom).1 (pullback f r.hom).2 ≤ 2) :
    HasFibreIndexOne f x :=
  hasFibreIndexOne_of_dimension_le_two hX hf h hr h2

/-- **Proposition A.11 (c)**, by
`DCAG.DirectImageLocalization.hasFibreIndexOne_of_isRegularAt`. -/
theorem prop_index_tests_regular {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) {x : Pts X} (hx : IsRegularAt B S hS X.1 x) :
    HasFibreIndexOne f x :=
  hasFibreIndexOne_of_isRegularAt hX hf h hx

end

end Lan26m
