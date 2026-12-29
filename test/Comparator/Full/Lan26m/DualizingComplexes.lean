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
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexStalk
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingComplexUniqueness
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperTrace.Dualizing
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.RegularLocal

/-!
# The solution of the third-tier comparator for [Lan26m]: dualizing complexes

The statements of `Preprints/Full/Lan26m.lean` on dualizing complexes (Reminder 9.7),
proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory TopologicalSpace Order AlgebraicGeometry

universe w u

/-! ### Section 9: dualizing complexes -/

section DualizingComplexes

open DCAG.Duality

section

attribute [local instance] HasDerivedCategory.standard

/-- **Reminder 9.7 (1)**, by
`DCAG.Duality.exists_isInvertibleModule_tensor_iso_of_isDualizingComplex`. -/
theorem remind_vanishing_dualizing_complexes_uniqueness {W : Scheme.{u}} [IsLocallyNoetherian W]
    [ConnectedSpace W] (K K' : DerivedCategory W.Modules)
    (hK : DCAG.Duality.IsDualizingComplex K) (hK' : DCAG.Duality.IsDualizingComplex K') :
    letI := Scheme.Modules.derivedMonoidal W
    ∃ (m : ℤ) (ℒ : W.Modules), DCAG.SheafOfModules.Tensor.IsInvertibleModule W.sheaf ℒ ∧
      Nonempty (K' ≅ MonoidalCategory.tensorObj K
        ((DerivedCategory.singleFunctor W.Modules m).obj ℒ)) :=
  exists_isInvertibleModule_tensor_iso_of_isDualizingComplex K K' hK hK'

/-- **Reminder 9.7 (1)**, by `DCAG.Duality.IsDualizingComplex.stalk`. -/
theorem remind_vanishing_dualizing_complexes_stalks {X : Scheme.{u}} [IsLocallyNoetherian X]
    [HasDerivedCategory.{w} X.Modules] {K : DerivedCategory X.Modules}
    (hK : DCAG.Duality.IsDualizingComplex K) (x : X) :
    Dualizing.IsDualizingComplex ((modulesStalkFunctor x).mapDerivedCategory.obj K) :=
  hK.stalk x

/-- **Reminder 9.7 (1)**, by
`Dualizing.IsDualizingComplex.exists_iso_single_of_isRegularLocalRing`. -/
theorem remind_vanishing_dualizing_complexes_regular_local_rings {A : Type u} [CommRing A]
    [IsRegularLocalRing A] {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : Dualizing.IsDualizingComplex K) :
    ∃ n : ℤ, Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj
      (ModuleCat.of A A)) :=
  hK.exists_iso_single_of_isRegularLocalRing

end

section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable {Y W : Scheme.{u}} [AlgebraicGeometry.IsNoetherian W]

/-- **Reminder 9.7 (1)**, by `DCAG.Duality.isDualizingComplex_upperShriek_ftsHomToBase`. -/
theorem remind_vanishing_dualizing_complexes_shriek (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] (j : CompactificationOf (Over.mk g))
    (K : quasiCoherentDerivedCategory W) (hK : IsDualizingComplex K.obj) :
    IsDualizingComplex ((schemeShriek (ftsHomToBase g) j).obj K).obj :=
  isDualizingComplex_upperShriek_ftsHomToBase g j K hK

/-- **Reminder 9.7 (1)**, by `DCAG.Duality.isDualizingComplex_properShriek`. -/
theorem remind_vanishing_dualizing_complexes_shriek_proper [AlgebraicGeometry.IsNoetherian Y]
    (g : Y ⟶ W) [IsProper g] (K : quasiCoherentDerivedCategory W)
    (hK : IsDualizingComplex K.obj) : IsDualizingComplex ((properShriek g).obj K).obj :=
  isDualizingComplex_properShriek g K hK

/-- **Reminder 9.7 (1)**, by `DCAG.Duality.nonempty_upperShriek_iso_pullback_of_etale`. -/
theorem remind_vanishing_dualizing_complexes_etale (g : Y ⟶ W) [IsSeparated g]
    [LocallyOfFiniteType g] [QuasiCompact g] [Etale g] (j : CompactificationOf (Over.mk g)) :
    Nonempty ((ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        schemeShriek (ftsHomToBase g) j ≅
      (ObjectProperty.ι _ : quasiCoherentDerivedCategoryPlusOfModel W ⥤ _) ⋙
        quasiCoherentDerivedPullback' g) :=
  nonempty_upperShriek_iso_pullback_of_etale g j

/-- **Reminder 9.7 (1)**, by `DCAG.Duality.nonempty_compactificationUpperShriek_comp_iso`. -/
theorem remind_vanishing_dualizing_complexes_composition {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {Y' Y Z : FTS S} (f : Y' ⟶ Y) (g : Y ⟶ Z)
    (k : CompactificationOf (Over.mk (f ≫ g).left)) (j : CompactificationOf (Over.mk f.left))
    (i : CompactificationOf (Over.mk g.left)) :
    Nonempty (compactificationUpperShriek (f ≫ g) k ≅
      upperShriekPlusAtModel i ⋙ compactificationUpperShriek f j) :=
  nonempty_compactificationUpperShriek_comp_iso f g k j i

end

end DualizingComplexes

end

end Lan26m
