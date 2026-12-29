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
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.LocalRing
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Birational.Schemes
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Dimension.FibreClosure
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.CanonicalMorphism
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.EtaleLocalRing.Completion
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Points.StrictHenselizationStalk
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.AcyclicCover
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Basic
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BirationalUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Equivalence
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FibreDimension
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FlatBaseChange
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Lift
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ProperDirectImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.PullbackTopDegree
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.StructureUnit
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Threefold
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.ThreefoldEquivalence
import TriangulatedCategories.ConservativeFunctor
import TriangulatedCategories.VerdierLocalization.VerdierQuotientZero
import Comparator.Full.Lan26m.Ascent
import Comparator.Full.Lan26m.Birational
import Comparator.Full.Lan26m.BlowUp
import Comparator.Full.Lan26m.CompleteLocalRings
import Comparator.Full.Lan26m.Completion
import Comparator.Full.Lan26m.CyclicCovers
import Comparator.Full.Lan26m.Discrepancies
import Comparator.Full.Lan26m.Divisors
import Comparator.Full.Lan26m.DualizingComplexes
import Comparator.Full.Lan26m.FiniteCovers
import Comparator.Full.Lan26m.IndexTests
import Comparator.Full.Lan26m.KltModels
import Comparator.Full.Lan26m.KummerCovers
import Comparator.Full.Lan26m.Localization
import Comparator.Full.Lan26m.ModelDiscrepancies
import Comparator.Full.Lan26m.Normalization
import Comparator.Full.Lan26m.Pairs
import Comparator.Full.Lan26m.Pointwise
import Comparator.Full.Lan26m.Preliminaries
import Comparator.Full.Lan26m.RegularBaseChange
import Comparator.Full.Lan26m.RegularHomomorphisms
import Comparator.Full.Lan26m.RegularPullback
import Comparator.Full.Lan26m.RelativeDivisors
import Comparator.Full.Lan26m.SpacesOverRat
import Comparator.Full.Lan26m.Toric
import Comparator.Full.Lan26m.Towers
import Comparator.Full.Lan26m.TraceMaps

/-!
# The solution of the third-tier comparator for [Lan26m]

Each statement of `Preprints/Full/Lan26m.lean`, proved from the library's tagged theorem: the
solution module of `comparator/Full/Lan26m.json`.  Most are in the modules of the folder
`test/Comparator/Full/Lan26m/`, one per subject, which this module imports.

## Implementation notes

The imports of the statement file come first, in its order.  AxiomMath declares some theorems in two
modules, with one statement and two proofs, for example
`AlgebraicGeometry.Space.isSeparated_of_mono`; Lean keeps the last one imported, and the comparator
compares the proofs on which a statement rests.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open DCAG DCAG.AlgebraicSpace DCAG.DirectImageLocalization
open DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- **Definition 2.7**, by
`DCAG.DirectImageLocalization.isStructureUnitIso_iff`. -/
theorem def_unit_condition (f : Y ⟶ X) : IsStructureUnitIso f ↔
    IsIso (structureMap f) ∧ ∀ i : ℕ, 0 < i →
      IsZero (moduleHigherPushforward B S hS f (SheafOfModules.unit _) i) :=
  isStructureUnitIso_iff f

/-- **Remark 2.8**, by
`DCAG.DirectImageLocalization.isStructureUnitIso_of_iso`. -/
theorem remark_2_8 (f : Y ⟶ X) (e : structureObj X ≅ (push f).obj (structureObj Y)) :
    IsStructureUnitIso f :=
  isStructureUnitIso_of_iso f e

/-- **Lemma 2.9 (1)**, by
`DCAG.DirectImageLocalization.exists_isLE_push`. -/
theorem lem_basic_r (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    ∃ r : ℕ, ∀ E : D B S hS Y, Dqc Y E → ∀ m : ℤ, E.IsLE m →
      Dqc X ((push f).obj E) ∧ ((push f).obj E).IsLE (m + r) :=
  exists_isLE_push f hX hf

/-- **Lemma 2.9 (2)**, by
`DCAG.DirectImageLocalization.dminusCoh_push`. -/
theorem lem_basic_coh_bounded_above (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DminusCoh Y ≤ (DminusCoh X).inverseImage (push f) :=
  dminusCoh_push f hX hf

/-- **Lemma 2.9 (2)**, by
`DCAG.DirectImageLocalization.dbCoh_push`. -/
theorem lem_basic_coh_bounded (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) :
    DbCoh Y ≤ (DbCoh X).inverseImage (push f) :=
  dbCoh_push f hX hf

/-- **Lemma 2.9 (2)**, by
`DCAG.DirectImageLocalization.supp_push_subset`. -/
theorem lem_basic_coh_supports (f : Y ⟶ X) {T : Set (Pts X)} (hT : IsClosed T) {E : D B S hS Y}
    (hs : supp Y E ⊆ ptsMap f ⁻¹' T) : supp X ((push f).obj E) ⊆ T :=
  supp_push_subset f hT hs

/-- **Lemma 2.9 (2)**, by
`DCAG.DirectImageLocalization.dbCohSupported_push`. -/
theorem lem_basic_coh_bounded_with_supports (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {T : Set (Pts X)} (hT : IsClosed T) :
    DbCohSupported Y (ptsMap f ⁻¹' T) ≤ (DbCohSupported X T).inverseImage (push f) :=
  dbCohSupported_push f hX hf hT

/-- **Lemma 2.9 (3)**, by
`DCAG.DirectImageLocalization.dminusCoh_pull`. -/
theorem lem_basic_pullback_bounded_above (f : Y ⟶ X) (hY : IsNoetherianSpace Y)
    (hX : IsNoetherianSpace X) :
    DminusCoh X ≤ (DminusCoh Y).inverseImage (pull f) :=
  dminusCoh_pull f hY hX

/-- **Lemma 2.9 (3)**, by
`DCAG.DirectImageLocalization.supp_pull_subset`. -/
theorem lem_basic_pullback_supports (f : Y ⟶ X) {T : Set (Pts X)} {E : D B S hS X}
    (hs : supp X E ⊆ T) :
    supp Y ((pull f).obj E) ⊆ ptsMap f ⁻¹' T :=
  supp_pull_subset f hs

/-- **Lemma 2.9 (4)**, by
`DCAG.DirectImageLocalization.isIso_projectionFormulaMap`. -/
theorem lem_basic_projection (f : Y ⟶ X) (hf : IsProperHom f) {F : D B S hS Y} (hF : Dqc Y F)
    {E : D B S hS X} (hE : Dqc X E) : IsIso (smallEtaleProjectionFormulaMap B S hS f F E) :=
  isIso_projectionFormulaMap f hf hF hE

/-- **Lemma 2.9 (5)**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.isIso_unit_app`. -/
theorem lem_basic_unit {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f)
    {E : D B S hS X} (hE : Dqc X E) : IsIso ((pullPushAdj f).unit.app E) :=
  IsStructureUnitIso.isIso_unit_app h hf hE

/-- **Lemma 2.9 (5)**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.surjective_ptsMap`. -/
theorem lem_basic_unit_surjectivity {f : Y ⟶ X} (h : IsStructureUnitIso f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) :=
  IsStructureUnitIso.surjective_ptsMap h hf

/-- **Lemma 2.9 (6)**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.dminusCoh_and_isZero_push_cone_counit`. -/
theorem lem_basic_factor {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧} (h : IsStructureUnitIso f)
    (hX : IsNoetherianSpace X) (hf : IsProperHom f) (hE : DminusCoh Y E)
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) :
    DminusCoh Y C ∧ IsZero ((push f).obj C) :=
  IsStructureUnitIso.dminusCoh_and_isZero_push_cone_counit h hX hf hE hC

/-- **Lemma 2.9 (6)**, by
`DCAG.DirectImageLocalization.supp_cone_counit_subset`. -/
theorem lem_basic_factor_supports {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _)
    {T : Set (Pts X)} (hT : IsClosed T) (hs : supp Y E ⊆ ptsMap f ⁻¹' T) :
    supp Y C ⊆ ptsMap f ⁻¹' T :=
  supp_cone_counit_subset hC hT hs

/-- **Lemma 2.9 (6)**, by
`DCAG.DirectImageLocalization.exists_comp_eq_of_push_map_eq_zero`. -/
theorem lem_basic_factor_factorization {f : Y ⟶ X} {E C : D B S hS Y} {p : E ⟶ C}
    {d : C ⟶ ((pull f).obj ((push f).obj E))⟦(1 : ℤ)⟧}
    (hC : Triangle.mk ((pullPushAdj f).counit.app E) p d ∈ distTriang _) {E' : D B S hS Y}
    (α : E ⟶ E') (hα : (push f).map α = 0) : ∃ β : C ⟶ E', p ≫ β = α :=
  exists_comp_eq_of_push_map_eq_zero hC α hα

/-- **Lemma A.2**, by
`DCAG.DirectImageLocalization.isZero_moduleHigherPushforward_of_lt`. -/
theorem lem_appendix_generation_amplitude {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {e : ℕ} (he : FibreDimensionLE f hX.2.1 e)
    {G : Space.Modules.{u, u} B S hS Y.1 Y.2} (hG : coh Y G)
    {j : ℕ} (hj : e < j) : IsZero (moduleHigherPushforward B S hS f G j) :=
  isZero_moduleHigherPushforward_of_lt hX hf he hG hj

/-- **Lemma A.2**, by
`DCAG.DirectImageLocalization.isLE_push_of_fibreDimensionLE`. -/
theorem lem_appendix_generation_amplitude_complexes {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {e : ℕ} (he : FibreDimensionLE f hX.2.1 e)
    {E : D B S hS Y} (hE : DminusCoh Y E) {m : ℤ}
    (hm : E.IsLE m) : ((push f).obj E).IsLE (m + e) :=
  isLE_push_of_fibreDimensionLE hX hf he hE hm

/-! ### Birational morphisms -/

section

variable {f : Y ⟶ X} {V : AlgebraicSpaces B S hS} {a : V ⟶ Y}

/-- **Lemma 8.4 (1), first claim**, by
`DCAG.AlgebraicSpace.IsBirationalHom.surjective_ptsMap`. -/
theorem lem_birational_basic_restrict_surjectivity (h : IsBirationalHom f) (hf : IsProperHom f) :
    Function.Surjective (ptsMap f) :=
  DCAG.AlgebraicSpace.IsBirationalHom.surjective_ptsMap h hf

/-- **Lemma 8.4 (1), second claim**, by
`DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd_of_isOpenImmersion`. -/
theorem lem_birational_basic_restrict_open_subspaces {X' : AlgebraicSpaces B S hS}
    (h : IsBirationalHom f) (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X)
    (hc : IsOpenImmersion B S hS c.hom) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) :=
  DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd_of_isOpenImmersion h hf hX c hc

/-- **Lemma 8.4 (2), first claim**, by
`DCAG.AlgebraicSpace.IsBirationalHom.isIntegralSpace`. -/
theorem lem_birational_basic_integral (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1)
    (hY : HasEtaleLocalProperty B S hS Y.1 (fun T : Scheme.{u} ↦ IsReduced T)) :
    IsIntegralSpace B S hS Y.1 :=
  DCAG.AlgebraicSpace.IsBirationalHom.isIntegralSpace h hX hf hXi hY

/-- **Lemma 8.4 (2), second and third claims**, by
`DCAG.AlgebraicSpace.IsBirationalHom.ptsMap_eq_iff`. -/
theorem lem_birational_basic_integral_generic_points (h : IsBirationalHom f)
    (hX : IsNoetherianSpace X) {x : Pts X}
    (hx : IsGenericPoint x Set.univ) {y₀ : Pts Y} (hy₀ : IsGenericPoint y₀ Set.univ) (y : Pts Y) :
    ptsMap f y = x ↔ y = y₀ :=
  DCAG.AlgebraicSpace.IsBirationalHom.ptsMap_eq_iff h hX hx hy₀ y

/-- **Lemma 8.4 (3), first claim**, by
`DCAG.AlgebraicSpace.IsBirationalHom.comp`. -/
theorem lem_birational_basic_composite (ha : IsBirationalHom a)
    (h : IsBirationalHom f) : IsBirationalHom (a ≫ f) :=
  DCAG.AlgebraicSpace.IsBirationalHom.comp ha h

/-- **Lemma 8.4 (3), second claim**, by
`DCAG.AlgebraicSpace.IsBirationalHom.of_comp`. -/
theorem lem_birational_basic_composite_cancellation (h : IsBirationalHom f) (hc : IsBirationalHom
    (a ≫ f)) : IsBirationalHom a :=
  DCAG.AlgebraicSpace.IsBirationalHom.of_comp h hc

/-- **Lemma 8.4 (4)**, by
`DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd`. -/
theorem lem_birational_basic_flat {X' : AlgebraicSpaces B S hS} (h : IsBirationalHom f)
    (hf : IsProperHom f) (hX : IsNoetherianSpace X) (c : X' ⟶ X) (hc : IsFlatHom c) :
    IsProperHom (pullback.snd f c) ∧ IsBirationalHom (pullback.snd f c) :=
  DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd h hf hX c hc

/-- **Remark 8.3**, by
`DCAG.AlgebraicSpace.isBirationalHom_schemeSpaceMap_iff`. -/
theorem rem_birational_schemes {V T : BigFppfOver B S hS} (h : V ⟶ T)
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)] :
    IsBirationalHom (schemeSpaceMap h) ↔
      _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map h) :=
  DCAG.AlgebraicSpace.isBirationalHom_schemeSpaceMap_iff h

/-- **Remark 8.19**, by
`DCAG.DirectImageLocalization.isStructureUnitIso_iff_of_isBirational`. -/
theorem rem_birational_definitions_vanishing {V T : BigFppfOver B S hS} {h : V ⟶ T}
    (hb : _root_.AlgebraicGeometry.IsBirational ((BigFppfOver.toScheme B S hS).map h))
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)]
    [IsLocallyNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    [_root_.AlgebraicGeometry.IsNormal ((BigFppfOver.toScheme B S hS).obj T)]
    [IsReduced ((BigFppfOver.toScheme B S hS).obj V)] :
    IsStructureUnitIso (schemeSpaceMap h) ↔ ∀ i : ℕ, 0 < i →
      IsZero (((Scheme.Modules.pushforward ((BigFppfOver.toScheme B S hS).map h)).rightDerived
        i).obj (SheafOfModules.unit _)) :=
  DCAG.DirectImageLocalization.isStructureUnitIso_iff_of_isBirational hb

end

/-! ### Birational morphisms at the local rings of a scheme -/

section

variable {T : BigFppfOver B S hS} {Y : AlgebraicSpaces B S hS}
  (f : Y ⟶ Space.yonedaSpace B S hS T) (p : (BigFppfOver.toScheme B S hS).obj T)

/-- **Lemma 8.4 (1), third claim**, by
`DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd_stalkHom`. -/
theorem lem_birational_basic_restrict_local_rings {T : BigFppfOver B S hS}
    {Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ Space.yonedaSpace B S hS T} (h : IsBirationalHom f) (hf : IsProperHom f)
    (hT : IsNoetherianSpace (Space.yonedaSpace B S hS T))
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsProperHom (pullback.snd f (stalkHom T p)) ∧
      IsBirationalHom (pullback.snd f (stalkHom T p)) :=
  DCAG.AlgebraicSpace.IsBirationalHom.pullback_snd_stalkHom h hf hT p

/-- **Lemma 8.4 (1), fourth claim**, by
`DCAG.AlgebraicSpace.isReduced_pullback_stalkHom`. -/
theorem lem_birational_basic_restrict_reduced
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsReduced V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsReduced V) :=
  DCAG.AlgebraicSpace.isReduced_pullback_stalkHom f p h

/-- **Lemma 8.4 (1), fourth claim**, by
`DCAG.AlgebraicSpace.isNormal_pullback_stalkHom`. -/
theorem lem_birational_basic_restrict_normal
    (h : HasEtaleLocalProperty B S hS Y.1 (fun V : Scheme.{u} ↦ IsNormal V)) :
    HasEtaleLocalProperty B S hS (pullback f (stalkHom T p)).1
      (fun V : Scheme.{u} ↦ IsNormal V) :=
  DCAG.AlgebraicSpace.isNormal_pullback_stalkHom f p h

/-- **Lemma 8.4 (1), fourth claim**, by
`DCAG.AlgebraicSpace.isRegularSpace_pullback_stalkHom`. -/
theorem lem_birational_basic_restrict_regular (h : IsRegularSpace Y) :
    IsRegularSpace (pullback f (stalkHom T p)) :=
  DCAG.AlgebraicSpace.isRegularSpace_pullback_stalkHom f p h

/-- **Lemma 8.4 (1), fifth claim**, by
`DCAG.AlgebraicSpace.exists_iso_yonedaSpace_pullback_stalkHom`. -/
theorem lem_birational_basic_restrict_schemes {V : BigFppfOver B S hS}
    (f : Space.yonedaSpace B S hS V ⟶ Space.yonedaSpace B S hS T) :
    ∃ W : BigFppfOver B S hS, Nonempty (pullback f (stalkHom T p) ≅ Space.yonedaSpace B S hS W) ∧
      ∀ w : (BigFppfOver.toScheme B S hS).obj W, ∃ v : (BigFppfOver.toScheme B S hS).obj V,
        Nonempty (((BigFppfOver.toScheme B S hS).obj W).presheaf.stalk w ≅
          ((BigFppfOver.toScheme B S hS).obj V).presheaf.stalk v) :=
  DCAG.AlgebraicSpace.exists_iso_yonedaSpace_pullback_stalkHom p f

end

/-! ### Morphisms with fibres of dimension at most two -/

section

variable {f : Y ⟶ X}

/-- **Lemma A.3 (1)**, by
`DCAG.DirectImageLocalization.isZero_moduleHigherPushforward_modulePullback`. -/
theorem lem_appendix_generation_acyclic_pullback (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (N : Space.Modules.{u, u} B S hS X.1 X.2) (hN : coh X N) {j : ℕ} (hj : 0 < j) :
    IsZero (moduleHigherPushforward B S hS f ((modulePullback B S hS f).obj N) j) :=
  DCAG.DirectImageLocalization.isZero_moduleHigherPushforward_modulePullback
    hX hf h h2 N hN hj

/-- **Lemma A.3 (2)**, by
`DCAG.DirectImageLocalization.exists_acyclic_hom`. -/
theorem lem_appendix_generation_acyclic_cover (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2)
    (F : Space.Modules.{u, u} B S hS Y.1 Y.2) (hF : coh Y F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (c : G ⟶ F), coh Y G ∧
      (∀ j : ℕ, 0 < j → IsZero (moduleHigherPushforward B S hS f G j)) ∧
      IsIso ((modulePushforward B S hS f).map c) ∧
      ∀ Z : Set (Pts X), IsClosed Z → supp Y ((singleFunctor _ 0).obj F) ⊆ ptsMap f ⁻¹' Z →
        supp Y ((singleFunctor _ 0).obj G) ⊆ ptsMap f ⁻¹' Z :=
  DCAG.DirectImageLocalization.exists_acyclic_hom hX hf h h2 F hF

/-- **Lemma A.4**, by
`DCAG.DirectImageLocalization.exists_hom_isIso_push_map`. -/
theorem lem_cd2_surjective (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) (n : ℤ) :
    ∃ (Q C : D B S hS Y) (q : (pull f).obj M ⟶ Q) (p : Q ⟶ C)
      (d : C ⟶ ((pull f).obj M)⟦(1 : ℤ)⟧), DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧
        IsIso ((push f).map q) ∧ Triangle.mk q p d ∈ distTriang _ ∧ C.IsLE n :=
  DCAG.DirectImageLocalization.exists_hom_isIso_push_map hX hf h h2 hZ hM n

/-- **Lemma A.4**, by
`DCAG.DirectImageLocalization.exists_nonempty_iso_push`. -/
theorem lem_cd2_surjective_in_particular (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) {Z : Set (Pts X)}
    (hZ : IsClosed Z) {M : D B S hS X} (hM : DbCohSupported X Z M) :
    ∃ Q : D B S hS Y, DbCohSupported Y (ptsMap f ⁻¹' Z) Q ∧ Nonempty (M ≅ (push f).obj Q) :=
  DCAG.DirectImageLocalization.exists_nonempty_iso_push hX hf h h2 hZ hM

end

/-! ### The dimension of the fibres -/

section

variable {f : Y ⟶ X}

/-- **Lemma A.6**, by
`DCAG.AlgebraicSpace.exists_ptsMap_eq_topologicalKrullDim_closure_eq`. -/
theorem lem_appendix_generation_dimension (f : Y ⟶ X) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : x ∈ Set.range (ptsMap f)) :
    ∃ y : Pts Y, ptsMap f y = x ∧ topologicalKrullDim (closure ({y} : Set (Pts Y))) =
      dimension B S hS (pullback f (Openness.residueRepresentative hX.2.1 x).hom).1
        (pullback f (Openness.residueRepresentative hX.2.1 x).hom).2 +
      topologicalKrullDim (closure ({x} : Set (Pts X))) :=
  DCAG.AlgebraicSpace.exists_ptsMap_eq_topologicalKrullDim_closure_eq f hX hf hx

/-- **Corollary A.7**, by
`DCAG.AlgebraicSpace.IsBirationalHom.fibreDimensionLE_two`. -/
theorem cor_appendix_generation_threefold (h : IsBirationalHom f) (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) :
    FibreDimensionLE f hX.2.1 2 :=
  DCAG.AlgebraicSpace.IsBirationalHom.fibreDimensionLE_two h hX hf hXi hYi hd

end

/-! ### Verdier quotients and exact functors -/

section

open Functor

variable {C D C' E : Type*} [Category* C] [Category* D] [Category* C'] [Category* E]
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D]

/-- **Lemma 2.1 (1)**, by
`CategoryTheory.ObjectProperty.map_eq_zero_iff_exists_fac`. -/
theorem lem_preliminaries_verdier_morphism [CategoryTheory.IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] {M N : C} (φ : M ⟶ N) :
    A.trW.Q.map φ = 0 ↔ ∃ (K : C) (_ : A K) (a : M ⟶ K) (b : K ⟶ N), a ≫ b = φ :=
  CategoryTheory.ObjectProperty.map_eq_zero_iff_exists_fac A A.trW.Q φ

/-- **Lemma 2.1 (2)**, by
`CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff`. -/
theorem lem_preliminaries_verdier_object [CategoryTheory.IsTriangulated C] (A : ObjectProperty C)
    [A.IsTriangulated] [A.IsStableUnderRetracts] (M : C) : IsZero (A.trW.Q.obj M) ↔ A M :=
  CategoryTheory.ObjectProperty.isZero_trW_Q_obj_iff A M

/-- **Lemma 2.1 (3)**, by
`CategoryTheory.Functor.existsUnique_trW_Q_comp_eq`. -/
theorem lem_preliminaries_verdier_universal {A : ObjectProperty C} (F : C ⥤ D) [F.CommShift ℤ]
    [F.IsTriangulated] (hF : A ≤ F.kernel) : ∃! G : A.trW.Localization ⥤ D, A.trW.Q ⋙ G = F :=
  CategoryTheory.Functor.existsUnique_trW_Q_comp_eq F hF

/-- **Lemma 2.1 (3)**, by
`CategoryTheory.Functor.existsUnique_iso_liftVerdierQuotient`. -/
theorem lem_preliminaries_verdier_universal_uniqueness {A : ObjectProperty C} (F : C ⥤ D)
    [F.CommShift ℤ] [F.IsTriangulated] (hF : A ≤ F.kernel) (q : C ⥤ C') [q.IsLocalization A.trW]
    (G : C' ⥤ D) (α : q ⋙ G ≅ F) : ∃! e : G ≅ F.liftVerdierQuotient hF q,
      whiskerLeft q e.hom ≫ (F.liftVerdierQuotientIso hF q).hom = α.hom :=
  CategoryTheory.Functor.existsUnique_iso_liftVerdierQuotient F hF q G α

/-- **Lemma 2.1 (3)**, by
`CategoryTheory.Functor.isTriangulated_liftVerdierQuotient`. -/
theorem lem_preliminaries_verdier_universal_exactness [CategoryTheory.IsTriangulated C]
    {A : ObjectProperty C} [A.IsTriangulated] (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : A ≤ F.kernel) : (F.liftVerdierQuotient hF A.trW.Q).IsTriangulated :=
  CategoryTheory.Functor.isTriangulated_liftVerdierQuotient F hF A.trW.Q

/-- **Lemma 2.1 (4)**, by
`CategoryTheory.ObjectProperty.bijective_whiskerLeft`. -/
theorem lem_preliminaries_verdier_natural (A : ObjectProperty C) (F G : A.trW.Localization ⥤ E) :
    Function.Bijective (fun τ : F ⟶ G ↦ whiskerLeft A.trW.Q τ) :=
  CategoryTheory.ObjectProperty.bijective_whiskerLeft A A.trW.Q F G

/-- **Lemma 2.2 (1)**, by
`CategoryTheory.Functor.reflectsIsomorphisms_of_kernel_le_isZero`. -/
theorem lem_thick_conservative (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.kernel ≤ IsZero) : F.ReflectsIsomorphisms :=
  CategoryTheory.Functor.reflectsIsomorphisms_of_kernel_le_isZero F hF

/-- **Lemma 2.2 (2)**, by
`CategoryTheory.Functor.isThick_fullFrom`. -/
theorem lem_thick_good (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : F.kernel ≤ IsZero)
    (P : ObjectProperty C)
    (hP : ∀ M, P M ↔ ∀ N, Function.Surjective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    (∀ M, P M → ∀ N, Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) ∧
      P.IsTriangulated ∧ P.IsStableUnderRetracts := by
  have := F.reflectsIsomorphisms_of_kernel_le_isZero hF
  obtain rfl : P = F.fullFrom := by
    ext M
    exact hP M
  exact F.isThick_fullFrom

/-- **Lemma 2.2 (2)**, by
`CategoryTheory.Functor.isThick_fullTo`. -/
theorem lem_thick_good_dual (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated]
    (hF : F.kernel ≤ IsZero) (P : ObjectProperty C)
    (hP : ∀ N, P N ↔ ∀ M, Function.Surjective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) :
    (∀ N, P N → ∀ M, Function.Bijective (F.map : (M ⟶ N) → (F.obj M ⟶ F.obj N))) ∧
      P.IsTriangulated ∧ P.IsStableUnderRetracts := by
  have := F.reflectsIsomorphisms_of_kernel_le_isZero hF
  obtain rfl : P = F.fullTo := by
    ext N
    exact hP N
  exact F.isThick_fullTo

/-- **Lemma 2.2 (3)**, by
`CategoryTheory.Functor.faithful_and_isTriangulated_essImage`. -/
theorem lem_thick_full (F : C ⥤ D) [F.CommShift ℤ] [F.IsTriangulated] (hF : F.kernel ≤ IsZero)
    [F.Full] : F.Faithful ∧ F.essImage.IsTriangulated := by
  have := F.reflectsIsomorphisms_of_kernel_le_isZero hF
  exact F.faithful_and_isTriangulated_essImage

end

/-! ### The functor on the Verdier quotient by the kernel -/

section

variable (f : Y ⟶ X) (hX : IsNoetherianSpace X) (hf : IsProperHom f) {T : Set (Pts X)}
  (hT : IsClosed T)

/-- **Lemma 2.13**, by
`DCAG.DirectImageLocalization.kernel_quotientPush_le_isZero`. -/
theorem lem_preliminaries_phi_conservative : (quotientPush f hX hf hT).kernel ≤ IsZero :=
  DCAG.DirectImageLocalization.kernel_quotientPush_le_isZero f hX hf hT

/-- **Lemma 2.13**, by
`DCAG.DirectImageLocalization.reflectsIsomorphisms_quotientPush`. -/
theorem lem_preliminaries_phi_conservative_isomorphisms :
    (quotientPush f hX hf hT).ReflectsIsomorphisms :=
  DCAG.DirectImageLocalization.reflectsIsomorphisms_quotientPush f hX hf hT

/-- **Lemma 2.13**, by
`DCAG.DirectImageLocalization.faithful_quotientPush_of_full`. -/
theorem lem_preliminaries_phi_conservative_full [(quotientPush f hX hf hT).Full] :
    (quotientPush f hX hf hT).Faithful :=
  DCAG.DirectImageLocalization.faithful_quotientPush_of_full f hX hf hT

/-- **Theorem 1.4**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPush`. -/
theorem thm_intro_cd2 (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence :=
  DCAG.DirectImageLocalization.isEquivalence_quotientPush f hX hf h h2 hT

/-- **Theorem A.5**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPush`. -/
theorem thm_cd2_localization (h : IsStructureUnitIso f) (h2 : FibreDimensionLE f hX.2.1 2) :
    (quotientPush f hX hf hT).IsEquivalence :=
  DCAG.DirectImageLocalization.isEquivalence_quotientPush f hX hf h h2 hT

/-- **Remark A.8**, by
`DCAG.AlgebraicSpace.IsBirationalHom.isEquivalence_quotientPush`. -/
theorem rem_cd2_shen_sun_threefolds (h : IsBirationalHom f)
    (hXi : IsIntegralSpace B S hS X.1) (hYi : IsIntegralSpace B S hS Y.1)
    (hd : dimension B S hS Y.1 Y.2 ≤ 3) (hu : IsStructureUnitIso f) :
    (quotientPush f hX hf hT).IsEquivalence :=
  DCAG.AlgebraicSpace.IsBirationalHom.isEquivalence_quotientPush h hX hf hXi hYi hd hu hT

/-- **Remark A.8**, by
`DCAG.AlgebraicSpace.IsBirationalHom.isEquivalence_quotientPush_schemeSpaceMap`. -/
theorem rem_cd2_shen_sun_resolutions {V W : BigFppfOver B S hS} {h : V ⟶ W}
    (hb : IsBirationalHom (schemeSpaceMap h))
    [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj W)]
    [_root_.AlgebraicGeometry.IsIntegral ((BigFppfOver.toScheme B S hS).obj W)]
    [IsReduced ((BigFppfOver.toScheme B S hS).obj V)]
    [_root_.AlgebraicGeometry.IsProper ((BigFppfOver.toScheme B S hS).map h)]
    (hd : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj W) ≤ 3)
    (hu : IsStructureUnitIso (schemeSpaceMap h)) {Z : Set (Pts (schemeSpace W))}
    (hZ : IsClosed Z) :
    ∃ (hW : IsNoetherianSpace (schemeSpace W)) (hp : IsProperHom (schemeSpaceMap h)),
      (quotientPush (schemeSpaceMap h) hW hp hZ).IsEquivalence :=
  ⟨_, _,
    DCAG.AlgebraicSpace.IsBirationalHom.isEquivalence_quotientPush_schemeSpaceMap
      hb hd hu hZ⟩

end

/-! ### The derived pullback and truncations -/

section

attribute [-instance] modules_abelian

/-- **Reminder 6.2**, by
`DCAG.DirectImageLocalization.exists_isFlat_isStrictlyLE_representative`. -/
theorem remind_ascent_truncation (E : D B S hS X) (m : ℤ) (hE : E.IsLE m) :
    ∃ K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ,
      (∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
        (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) ∧
      K.IsStrictlyLE m ∧ Nonempty (DerivedCategory.Q.obj K ≅ E) :=
  DCAG.DirectImageLocalization.exists_isFlat_isStrictlyLE_representative E m hE

/-- **Reminder 6.2**, by
`DCAG.DirectImageLocalization.isIso_pullbackComparison_app_of_isStrictlyLE`. -/
theorem remind_ascent_truncation_termwise (f : Y ⟶ X)
    (K : CochainComplex (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ℤ) (m : ℤ)
    [K.IsStrictlyLE m]
    (hK : ∀ n : ℤ, AlgebraicGeometry.SheafOfModules.IsFlat.{u, u + 1, u, u}
      (O := (smallEtaleRingedTopos B S hS X).O) (K.X n)) :
    IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K)) :=
  DCAG.DirectImageLocalization.isIso_pullbackComparison_app_of_isStrictlyLE f K m hK

/-- **Reminder 6.2**, by
`DCAG.DirectImageLocalization.isLE_pull`. -/
theorem remind_ascent_truncation_bound (f : Y ⟶ X) {E : D B S hS X} {m : ℤ} (hE : E.IsLE m) :
    ((pull f).obj E).IsLE m :=
  DCAG.DirectImageLocalization.isLE_pull f hE

/-- **Reminder 6.2**, by
`AlgebraicGeometry.Space.isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap`. -/
theorem remind_ascent_truncation_top_cohomology (f : Y ⟶ X) (E : D B S hS X) (m : ℤ)
    (hE : E.IsLE m) : IsIso (homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE) :=
  AlgebraicGeometry.Space.isIso_homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE

/-- **Reminder 6.2**, by
`homologySmallEtaleDerivedModulePullbackTopDegreeMap_naturality`. -/
theorem remind_ascent_truncation_naturality (f : Y ⟶ X) {E E' : D B S hS X} (φ : E ⟶ E') (m : ℤ)
    (hE : E.IsLE m) (hE' : E'.IsLE m) :
    (DerivedCategory.homologyFunctor _ m).map ((pull f).map φ) ≫
        homologySmallEtaleDerivedModulePullbackTopDegreeMap f E' m hE' =
      homologySmallEtaleDerivedModulePullbackTopDegreeMap f E m hE ≫
        (modulePullback B S hS f).map ((DerivedCategory.homologyFunctor
          (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) m).map φ) :=
  homologySmallEtaleDerivedModulePullbackTopDegreeMap_naturality f φ m hE hE'

/-- **Reminder 6.2**, by
`DCAG.DirectImageLocalization.homEquiv_pullPushAdj_toOrdinary_comp`. -/
theorem remind_ascent_truncation_adjoint (f : Y ⟶ X)
    (F : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
    (G : SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))
    (g : (modulePullback B S hS f).obj F ⟶ G) :
    (pullPushAdj f).homEquiv ((DerivedCategory.singleFunctor _ 0).obj F)
        ((DerivedCategory.singleFunctor _ 0).obj G)
        (smallEtaleDerivedToOrdinaryPullbackSingle f F 0 ≫
          (DerivedCategory.singleFunctor _ 0).map g) =
      (DerivedCategory.singleFunctor _ 0).map
          ((modulePullbackAdjunction B S hS f).homEquiv F G g) ≫
        (modulePushforwardSingleToDerived B S hS f).app G :=
  DCAG.DirectImageLocalization.homEquiv_pullPushAdj_toOrdinary_comp f F G g

section FlatBaseChange

variable {X' : AlgebraicSpaces B S hS}

/-- **Lemma 2.11 (1)**, by
`DCAG.DirectImageLocalization.baseChangeMap_naturality`. -/
theorem lem_preliminaries_flat_base_change_iso_naturality (f : Y ⟶ X) (g : X' ⟶ X)
    {E E' : D B S hS Y} (a : E ⟶ E') :
    (pull g).map ((push f).map a) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E' =
      smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition E ≫
        (push (pullback.snd f g)).map ((pull (pullback.fst f g)).map a) :=
  DCAG.DirectImageLocalization.baseChangeMap_naturality f g a

/-- **Lemma 2.11 (1)**, by
`DCAG.DirectImageLocalization.isIso_baseChangeMap`. -/
theorem lem_preliminaries_flat_base_change_iso (f : Y ⟶ X) (g : X' ⟶ X)
    (hqc : IsQuasiCompact B S hS f.hom)
    (hqs : IsQuasiSeparated B S hS f.hom) (h : IsFlatHom f ∨ IsFlatHom g) {E : D B S hS Y}
    (hE : Dqc Y E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
      pullback.condition E) :=
  DCAG.DirectImageLocalization.isIso_baseChangeMap f g hqc hqs h hE

/-- **Lemma 2.11 (2)**, by
`DCAG.DirectImageLocalization.pull_map_unit_comp_baseChangeMap`. -/
theorem lem_preliminaries_flat_base_change_unit (f : Y ⟶ X) (g : X' ⟶ X) (M : D B S hS X) :
    (pull g).map ((pullPushAdj f).unit.app M) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition ((pull f).obj M) =
      (pullPushAdj (pullback.snd f g)).unit.app ((pull g).obj M) ≫
        (push (pullback.snd f g)).map
          (((smallEtaleDerivedModulePullbackCompIso B S hS (pullback.snd f g) g).hom ≫
            (smallEtaleDerivedModulePullbackSquareIso B S hS f g (pullback.snd f g)
              (pullback.fst f g) pullback.condition).inv).app M) :=
  DCAG.DirectImageLocalization.pull_map_unit_comp_baseChangeMap f g M

/-- **Lemma 2.11 (2)**, by
`DCAG.DirectImageLocalization.structureUnit_snd_eq`. -/
theorem lem_preliminaries_flat_base_change_unit_structure_sheaves (f : Y ⟶ X) (g : X' ⟶ X) :
    structureUnit (pullback.snd f g) =
      (pullStructureIso g).inv ≫ (pull g).map (structureUnit f) ≫
        smallEtaleDerivedModuleBaseChangeMap B S hS f g (pullback.snd f g) (pullback.fst f g)
          pullback.condition (structureObj Y) ≫
        (push (pullback.snd f g)).map (pullStructureIso (pullback.fst f g)).hom :=
  DCAG.DirectImageLocalization.structureUnit_snd_eq f g

/-- **Lemma 2.11 (3)**, by
`DCAG.DirectImageLocalization.isProperHom_snd_and_isNoetherianSpace`. -/
theorem lem_preliminaries_flat_base_change_proper {f : Y ⟶ X} {g : X' ⟶ X} (hf : IsProperHom f)
    (hX' : IsNoetherianSpace X') :
    IsProperHom (pullback.snd f g) ∧ IsNoetherianSpace (pullback f g) :=
  DCAG.DirectImageLocalization.isProperHom_snd_and_isNoetherianSpace hf hX'

/-- **Lemma 2.11 (3)**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.pullback_snd`. -/
theorem lem_preliminaries_flat_base_change_proper_unit {f : Y ⟶ X} {g : X' ⟶ X}
    (h : IsStructureUnitIso f) (hf : IsProperHom f)
    (hg : IsFlatHom g) : IsStructureUnitIso (pullback.snd f g) :=
  h.pullback_snd hf hg

end FlatBaseChange

section StrictHenselization

open IsLocalRing

universe v

/-- **Lemma 2.17 (1)**, by
`IsLocalRing.IsHenselization.isNoetherianRing_and_ringKrullDim`. -/
theorem lem_sh_completion_basic
    {R : Type*} {A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    IsNoetherianRing A ∧ (maximalIdeal R).map (algebraMap R A) = maximalIdeal A ∧
      (∃ e : K ≃+* ResidueField A, ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
        residue A (algebraMap R A r)) ∧
      (algebraMap R A).FaithfullyFlat ∧ ringKrullDim A = ringKrullDim R :=
  IsLocalRing.IsHenselization.isNoetherianRing_and_ringKrullDim

/-- **Lemma 2.17 (1)**, by
`IsLocalRing.IsHenselization.exists_iUnion_finiteEtale_of_henselianLocalRing`. -/
theorem lem_sh_completion_basic_colimit {R K : Type u} {A : Type v} [CommRing R]
    [HenselianLocalRing R] [CommRing A] [IsLocalRing A] [Algebra R A] [Field K]
    [Algebra (ResidueField R) K] [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ (F : ∀ L, FiniteEtaleLocalResidueLift.{u, u, u} R R K (RingEquiv.refl _) L)
      (map : ∀ {L L'}, L ≤ L' → F L →ₐ[R] F L') (ι : ∀ L, F L →ₐ[R] A),
      (∀ L L' (h : L ≤ L'), (map h).toRingHom.Etale) ∧
      (∀ L L' (h : L ≤ L') a, residue _ (map h a) = FiniteEtaleLocalResidueLift.residueMap
        (F L) (F L') (IntermediateField.inclusion h) (residue _ a)) ∧
      (∀ L, map (le_refl L) = AlgHom.id R (F L)) ∧
      (∀ L₁ L₂ L₃ (h₁₂ : L₁ ≤ L₂) (h₂₃ : L₂ ≤ L₃),
        (map h₂₃).comp (map h₁₂) = map (h₁₂.trans h₂₃)) ∧
      (∀ L L' (h : L ≤ L') a, ι L' (map h a) = ι L a) ∧
      (∀ L, Function.Injective (ι L)) ∧ ∀ x, ∃ L a, ι L a = x :=
  IsLocalRing.IsHenselization.exists_iUnion_finiteEtale_of_henselianLocalRing

/-- **Lemma 2.17 (2)**, by
`IsLocalRing.IsHenselization.exists_adicCompletion_ringEquiv_adicCompletion`. -/
theorem lem_sh_completion_iso
    {R : Type*} {A : Type*} [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] {K : Type*} [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A]
    {A' : Type*} [CommRing A'] [IsLocalRing A']
    [Algebra (AdicCompletion (maximalIdeal R) R) A']
    [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) K]
    [IsHenselization (AdicCompletion (maximalIdeal R) R) K A']
    (hK : ∀ x, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K
      (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) x) =
        algebraMap (ResidueField R) K x)
    (e : K ≃+* ResidueField A) (he : ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
      residue A (algebraMap R A r))
    (e' : K ≃+* ResidueField A')
    (he' : ∀ r, e' (algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) K (residue _ r)) =
      residue A' (algebraMap _ A' r)) :
    ∃! ψ : A →+* A', IsLocalHom ψ ∧
      ψ.comp (algebraMap R A) = (algebraMap _ A').comp
        (algebraMap R (AdicCompletion (maximalIdeal R) R)) ∧
      (∀ a, residue A' (ψ a) = e' (e.symm (residue A a))) ∧
      ∃ E : AdicCompletion (maximalIdeal A) A ≃+* AdicCompletion (maximalIdeal A') A',
        ∀ a, E (algebraMap A _ a) = algebraMap A' _ (ψ a) :=
  IsLocalRing.IsHenselization.exists_adicCompletion_ringEquiv_adicCompletion hK e he e' he'

/-- **Lemma 2.17 (2)**, by
`IsLocalRing.IsHenselization.isNoetherianRing_and_isAdicComplete_adicCompletion`. -/
theorem lem_sh_completion_iso_properties
    (R : Type*) (A : Type*) [CommRing R] [IsLocalRing R] [IsNoetherianRing R] [CommRing A]
    [IsLocalRing A] [Algebra R A] (K : Type*) [Field K] [Algebra (ResidueField R) K]
    [IsSepClosure (ResidueField R) K] [IsHenselization R K A] :
    ∃ _ : IsLocalRing (AdicCompletion (maximalIdeal A) A),
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (maximalIdeal R).map ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp
        (algebraMap R A)) = maximalIdeal (AdicCompletion (maximalIdeal A) A) ∧
      (∃ e : K ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) K (residue R r)) =
          residue _ (algebraMap A _ (algebraMap R A r))) ∧
      ((algebraMap A (AdicCompletion (maximalIdeal A) A)).comp (algebraMap R A)).Flat :=
  IsLocalRing.IsHenselization.isNoetherianRing_and_isAdicComplete_adicCompletion R A K

end StrictHenselization

section EtaleLocalRing

open IsLocalRing

universe v w

/-- **Lemma 2.18 (1)**, by
`DCAG.AlgebraicSpace.exists_isHenselization_etaleLocalRing`. -/
theorem lem_preliminaries_etale_local_ring_sh
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) :=
  DCAG.AlgebraicSpace.exists_isHenselization_etaleLocalRing ha x hu k

/-- **Lemma 2.18 (1)**, by
`DCAG.AlgebraicSpace.isNoetherianRing_and_ringKrullDim_etaleLocalRing`. -/
theorem lem_preliminaries_etale_local_ring_sh_dimension
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    (hX : IsNoetherianSpace X) :
    IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r) :=
  DCAG.AlgebraicSpace.isNoetherianRing_and_ringKrullDim_etaleLocalRing ha x hu k hX

/-- **Lemma 2.18 (1)**, by
`DCAG.AlgebraicSpace.exists_isHenselization_and_faithfullyFlat_etaleLocalRing`. -/
theorem lem_preliminaries_etale_local_ring_sh_homomorphism
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x) :=
  DCAG.AlgebraicSpace.exists_isHenselization_and_faithfullyFlat_etaleLocalRing ha x hu k

/-- **Lemma 2.18 (1)**, by
`DCAG.AlgebraicSpace.isAlgClosed_of_isOverRat`. -/
theorem lem_preliminaries_etale_local_ring_sh_characteristic_zero
    {U : BigFppfOver B S hS} {u : (BigFppfOver.toScheme B S hS).obj U}
    (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    (hX : IsOverRat X) (a : Space.yonedaSpace B S hS U ⟶ X) :
    IsAlgClosed k :=
  DCAG.AlgebraicSpace.isAlgClosed_of_isOverRat (u := u) k hX a

/-- **Lemma 2.18 (1)**, by
`DCAG.AlgebraicSpace.exists_isHenselization_etaleLocalRing_of_isIso`. -/
theorem lem_preliminaries_etale_local_ring_sh_schemes
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [IsIso a]
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) :
    ∃ ha : Space.IsEtale B S hS a.hom,
    (∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x,
      letI := φ.toAlgebra
      IsCanonicalStalkHom ha x φ ∧
        IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
          (etaleLocalRing B S hS X.1 x) ∧
        φ.FaithfullyFlat ∧ IsLocalHom φ ∧
        (maximalIdeal _).map φ = maximalIdeal (etaleLocalRing B S hS X.1 x)) ∧
    (IsNoetherianSpace X → IsNoetherianRing (etaleLocalRing B S hS X.1 x) ∧
      ringKrullDim (etaleLocalRing B S hS X.1 x) =
        ringKrullDim (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) ∧
      ∃ φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
          etaleLocalRing B S hS X.1 x, IsCanonicalStalkHom ha x φ ∧
        ∃ e : k ≃+* ResidueField (etaleLocalRing B S hS X.1 x),
          ∀ r, e (algebraMap _ k (residue _ r)) = residue _ (φ r)) :=
  DCAG.AlgebraicSpace.exists_isHenselization_etaleLocalRing_of_isIso x k hu

/-- **Lemma 2.18 (2)**, by
`DCAG.AlgebraicSpace.exists_isHenselization_strictHenselizationSpaceHom_eq`. -/
theorem lem_preliminaries_etale_local_ring_flat_construction {U : BigFppfOver B S hS}
    {a : Space.yonedaSpace B S hS U ⟶ X} (ha : Space.IsEtale B S hS a.hom)
    {u : (BigFppfOver.toScheme B S hS).obj U} (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+* etaleLocalRing B S hS X.1 x)
      (e : etaleLocalRing B S hS X.1 x ≃+* strictHenselizationRing X x)
      (j : strictHenselizationObj X.2 x ⟶ U),
      IsCanonicalStalkHom ha x φ ∧
      (letI := φ.toAlgebra
       IsHenselization (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u) k
        (etaleLocalRing B S hS X.1 x)) ∧
      (BigFppfOver.toScheme B S hS).map j = Spec.map (CommRingCat.ofHom (e.toRingHom.comp φ)) ≫
        ((BigFppfOver.toScheme B S hS).obj U).fromSpecStalk u ∧
      strictHenselizationSpaceHom X x = (ObjectProperty.homMk (yoneda.map j) :
        strictHenselizationSpace X x ⟶ Space.yonedaSpace B S hS U) ≫ a :=
  DCAG.AlgebraicSpace.exists_isHenselization_strictHenselizationSpaceHom_eq ha x hu k

/-- **Lemma 2.18 (2)**, by
`DCAG.AlgebraicSpace.isFlatHom_and_ptsMap_strictHenselizationSpaceHom`. -/
theorem lem_preliminaries_etale_local_ring_flat (x : GeometricPoint B S hS X.1) :
    IsFlatHom (strictHenselizationSpaceHom X x) ∧
      ptsMap (strictHenselizationSpaceHom X x) (strictHenselizationClosedPoint X.2 x) =
        x.image :=
  DCAG.AlgebraicSpace.isFlatHom_and_ptsMap_strictHenselizationSpaceHom x

/-- **Lemma 2.18 (2)**, by
`DCAG.AlgebraicSpace.isFlatHom_and_ptsMap_stalkHom`. -/
theorem lem_preliminaries_etale_local_ring_flat_schemes (T : BigFppfOver B S hS)
    (p : (BigFppfOver.toScheme B S hS).obj T) :
    IsFlatHom (stalkHom T p) ∧
      ptsMap (stalkHom T p) (stalkClosedPoint p) = (pointsEquivScheme B S hS T).symm p :=
  DCAG.AlgebraicSpace.isFlatHom_and_ptsMap_stalkHom T p

/-- **Lemma 2.18 (3)**, by
`DCAG.AlgebraicSpace.exists_ringEquiv_addEquiv_geometricModuleStalk`. -/
theorem lem_preliminaries_etale_local_ring_stalk (x : GeometricPoint B S hS X.1)
    (F : Space.Modules.{u, u} B S hS X.1 X.2) (hF : F.IsQuasicoherentOnSite) :
    ∃ (σ : ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS
          (strictHenselizationSpace X x).1 (strictHenselizationSpace X x).2).O)).obj.obj
            (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+* etaleLocalRing B S hS X.1 x)
      (e : ((modulePullback B S hS (strictHenselizationSpaceHom X x)).obj F).val.obj
          (.op (idChart B S hS (strictHenselizationObj X.2 x))) ≃+
        geometricModuleStalk B S hS X x F), ∀ r m, e (r • m) = σ r • e m :=
  DCAG.AlgebraicSpace.exists_ringEquiv_addEquiv_geometricModuleStalk x F hF

/-- **Lemma 2.18 (4)**, by
`DCAG.AlgebraicSpace.supp_subset_tfae`. -/
theorem lem_preliminaries_etale_local_ring_support
    {E : D B S hS X} (hE : Dqc X E) (T : Set (Pts X)) :
    List.TFAE [supp X E ⊆ T,
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T → ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧ ∀ i : ℤ,
        Limits.IsZero (geometricModuleStalk B S hS X x
          ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj E)),
      ∀ x : GeometricPoint B S hS X.1, x.image ∉ T →
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E),
      ∀ p ∉ T, ∃ x : GeometricPoint B S hS X.1, x.image = p ∧
        Limits.IsZero ((pull (strictHenselizationSpaceHom X x)).obj E)] :=
  DCAG.AlgebraicSpace.supp_subset_tfae hE T

/-- **Lemma 2.18 (5)**, by
`DCAG.AlgebraicSpace.exists_adicCompletion_etaleLocalRing_ringEquiv`. -/
theorem lem_preliminaries_etale_local_ring_completion
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    (hX : IsNoetherianSpace X) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsNoetherianRing (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k (etaleLocalRing B S hS X.1 x) ∧
      ∀ (T : Type w) [CommRing T] [IsLocalRing T] [Algebra (AdicCompletion (maximalIdeal R) R) T]
        [Algebra (ResidueField (AdicCompletion (maximalIdeal R) R)) k]
        [IsHenselization (AdicCompletion (maximalIdeal R) R) k T],
        (∀ z, algebraMap (ResidueField (AdicCompletion (maximalIdeal R) R)) k
          (ResidueField.map (algebraMap R (AdicCompletion (maximalIdeal R) R)) z) =
            algebraMap (ResidueField R) k z) →
        ∃ E : AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
            (etaleLocalRing B S hS X.1 x) ≃+* AdicCompletion (maximalIdeal T) T,
          ∀ r : R, E (algebraMap _ _ (φ r)) =
            algebraMap T _
              (algebraMap _ T (algebraMap R (AdicCompletion (maximalIdeal R) R) r)) :=
  DCAG.AlgebraicSpace.exists_adicCompletion_etaleLocalRing_ringEquiv ha x hu hX k

/-- **Lemma 2.18 (5)**, by
`DCAG.AlgebraicSpace.isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing`. -/
theorem lem_preliminaries_etale_local_ring_completion_properties
    {U : BigFppfOver B S hS} {a : Space.yonedaSpace B S hS U ⟶ X}
    (ha : Space.IsEtale B S hS a.hom) {u : (BigFppfOver.toScheme B S hS).obj U}
    (x : GeometricPoint B S hS X.1)
    (hu : ptsMap a ((pointsEquivScheme B S hS U).symm u) = x.image)
    (hX : IsNoetherianSpace X) (k : Type v) [Field k]
    [algk : Algebra (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k]
    [sepk : IsSepClosure
      (ResidueField (((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u)) k] :
    ∃ (φ : ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u →+*
        etaleLocalRing B S hS X.1 x)
      (_ : IsLocalRing (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
        (etaleLocalRing B S hS X.1 x))),
      letI := φ.toAlgebra
      letI R := ((BigFppfOver.toScheme B S hS).obj U).presheaf.stalk u
      letI A := etaleLocalRing B S hS X.1 x
      letI c := (algebraMap A (AdicCompletion (maximalIdeal A) A)).comp φ
      IsCanonicalStalkHom ha x φ ∧ IsHenselization R k A ∧
      IsNoetherianRing (AdicCompletion (maximalIdeal A) A) ∧
      IsAdicComplete (maximalIdeal (AdicCompletion (maximalIdeal A) A))
        (AdicCompletion (maximalIdeal A) A) ∧
      ringKrullDim (AdicCompletion (maximalIdeal A) A) = ringKrullDim R ∧
      (∃ e : k ≃+* ResidueField (AdicCompletion (maximalIdeal A) A),
        ∀ r, e (algebraMap (ResidueField R) k (residue R r)) = residue _ (c r)) ∧
      c.Flat ∧ IsLocalHom c ∧
      (maximalIdeal R).map c = maximalIdeal (AdicCompletion (maximalIdeal A) A) :=
  DCAG.AlgebraicSpace.isNoetherianRing_and_isAdicComplete_adicCompletion_etaleLocalRing
    ha x hu hX k

/-- **Lemma 2.18 (5)**, by
`DCAG.AlgebraicSpace.nonempty_adicCompletion_etaleLocalRing_ringEquiv_of_image_eq`. -/
theorem lem_preliminaries_etale_local_ring_completion_uniqueness
    {x x' : GeometricPoint B S hS X.1} (h : x.image = x'.image) :
    Nonempty (AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x))
      (etaleLocalRing B S hS X.1 x) ≃+*
        AdicCompletion (maximalIdeal (etaleLocalRing B S hS X.1 x'))
          (etaleLocalRing B S hS X.1 x')) :=
  DCAG.AlgebraicSpace.nonempty_adicCompletion_etaleLocalRing_ringEquiv_of_image_eq h

end EtaleLocalRing

end

end

end Lan26m
