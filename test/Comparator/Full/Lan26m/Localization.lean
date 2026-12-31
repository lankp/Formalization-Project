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
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.ClosedPoint
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.EulerCharacteristic.GenericPushforward
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.GenericPointChart
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.IdealSupport
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.Composition
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.DenseImage
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.FiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.RegularBase
import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.SplitUnit
import TriangulatedCategories.VerdierLocalization.FullOfQuotient
import TriangulatedCategories.VerdierLocalization.RetractClosure

/-!
# The solution of the third-tier comparator for [Lan26m]: the localized direct image

The statements of `preprints/Full/Lan26m.lean` on indices, dense images and the
functor on the Verdier quotient (Section 3), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open DCAG DCAG.AlgebraicSpace DCAG.CategoricalPreliminaries
open DCAG.DirectImageLocalization
open DCAG.IntegralTransform DCAG.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

section

attribute [-instance] modules_abelian

section RetractClosure

/-- **Lemma 3.3 (1)**, by `ObjectProperty.isLeast_retractClosure`. -/
theorem lem_summand_thick
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
    [IsTriangulated C] [P.IsTriangulated] :
    IsLeast {T : ObjectProperty C | T.IsTriangulated ∧ T.IsStableUnderRetracts ∧ P ≤ T}
      P.retractClosure :=
  ObjectProperty.isLeast_retractClosure P

/-- **Lemma 3.3 (1)**, by `ObjectProperty.isRetractDense_iff_eq_top_of_isLeast`. -/
theorem lem_summand_thick_density
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C] (P : ObjectProperty C)
    [IsTriangulated C] [P.IsTriangulated]
    {T : ObjectProperty C}
    (hT : IsLeast {T : ObjectProperty C | T.IsTriangulated ∧ T.IsStableUnderRetracts ∧ P ≤ T} T) :
    P.IsRetractDense ↔ T = ⊤ :=
  ObjectProperty.isRetractDense_iff_eq_top_of_isLeast P hT

/-- **Lemma 3.3 (2)**, by `ObjectProperty.prop_biprod_shift_of_prop_biprod`. -/
theorem lem_summand_dense
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    {X Y : C} (h : P (X ⊞ Y)) : P (X ⊞ X⟦(1 : ℤ)⟧) :=
  ObjectProperty.prop_biprod_shift_of_prop_biprod h

/-- **Lemma 3.3 (2)**, by `ObjectProperty.IsRetractDense.prop_biprod_shift`. -/
theorem lem_summand_dense_density
    {C : Type*} [Category* C] [HasZeroObject C] [HasShift C ℤ] [Preadditive C]
    [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    {P : ObjectProperty C} [P.IsTriangulated] [P.IsClosedUnderIsomorphisms]
    (hP : P.IsRetractDense) (X : C) :
    P (X ⊞ X⟦(1 : ℤ)⟧) :=
  ObjectProperty.IsRetractDense.prop_biprod_shift hP X

end RetractClosure

section Glue

variable {C D C' D' : Type*} [Category* C] [Category* D] [Category* C'] [Category* D']
  [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ] [Preadditive C] [Preadditive D]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [∀ n : ℤ, (shiftFunctor D n).Additive]
  [Pretriangulated C] [Pretriangulated D] {F : C ⥤ D} [F.CommShift ℤ] [F.IsTriangulated]
  {A : ObjectProperty C} [A.IsTriangulated]

/-- **Lemma 3.4**, by `CategoryTheory.Functor.full_of_full_of_isLocalization_trW`. -/
theorem lem_glue
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] {A' : ObjectProperty D}
    [A'.IsTriangulated] (q : C ⥤ C') [q.IsLocalization A.trW] (q' : D ⥤ D')
    [q'.IsLocalization A'.trW] [Preadditive D'] [q'.Additive] (G : C' ⥤ D') (α : q ⋙ G ≅ F ⋙ q')
    [G.Full]
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    (hA' : ∀ T, A T → ∀ X, Function.Bijective (F.map : (X ⟶ T) → (F.obj X ⟶ F.obj T)))
    (h : A' ≤ (A.map F).retractClosure) : F.Full :=
  CategoryTheory.Functor.full_of_full_of_isLocalization_trW q q' G α hA hA' h

/-- **Lemma 3.4**, by `CategoryTheory.Functor.full_and_faithful_of_full_of_isLocalization_trW`. -/
theorem lem_glue_faithful
    [CategoryTheory.IsTriangulated C] [CategoryTheory.IsTriangulated D] {A' : ObjectProperty D}
    [A'.IsTriangulated] (q : C ⥤ C') [q.IsLocalization A.trW] (q' : D ⥤ D')
    [q'.IsLocalization A'.trW] [Preadditive D'] [q'.Additive] (G : C' ⥤ D') (α : q ⋙ G ≅ F ⋙ q')
    [G.Full]
    (hA : ∀ T, A T → ∀ Y, Function.Bijective (F.map : (T ⟶ Y) → (F.obj T ⟶ F.obj Y)))
    (hA' : ∀ T, A T → ∀ X, Function.Bijective (F.map : (X ⟶ T) → (F.obj X ⟶ F.obj T)))
    (h : A' ≤ (A.map F).retractClosure) (hF : F.kernel ≤ IsZero) : F.Full ∧ F.Faithful :=
  CategoryTheory.Functor.full_and_faithful_of_full_of_isLocalization_trW q q' G α hA hA' h hF

end Glue

section IntegralSpace

variable {W : AlgebraicSpaces B S hS} {η : Pts W} {T : BigFppfOver B S hS}
  {j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W}

/-- **Lemma 3.6 (1)**, by
`DCAG.AlgebraicSpace.exists_isAffine_isOpenImmersion_mem_range`. -/
theorem lem_triangulated_integral_affine_neighbourhood (hW : IsNoetherianSpace W)
    (hη : IsGenericPoint η Set.univ) {U : Set (Pts W)} (hU : IsOpen U) (hηU : η ∈ U) :
    ∃ (T : BigFppfOver B S hS) (j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsOpenImmersion B S hS j.hom ∧
        η ∈ Set.range (ptsMap j) ∧ Set.range (ptsMap j) ⊆ U :=
  DCAG.AlgebraicSpace.exists_isAffine_isOpenImmersion_mem_range hW hη hU hηU

/-- **Lemma 3.6 (1)**, by
`DCAG.AlgebraicSpace.isNoetherianRing_and_isDomain_of_isOpenImmersion`. -/
theorem lem_triangulated_integral_affine (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hj : IsOpenImmersion B S hS j.hom) (hηj : η ∈ Set.range (ptsMap j))
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  DCAG.AlgebraicSpace.isNoetherianRing_and_isDomain_of_isOpenImmersion hW hWi hj hηj

/-- **Lemma 3.6 (1)**, by `DCAG.AlgebraicSpace.exists_isFractionRing_of_isOpenImmersion`. -/
theorem lem_triangulated_integral_affine_fraction_field (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hη : IsGenericPoint η Set.univ) (hj : IsOpenImmersion B S hS j.hom)
    (hηj : η ∈ Set.range (ptsMap j))
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    {x : Representative W} (hx : x.Represents η) [Mono x.hom.hom] :
    ∃ (g : x.siteObject B S hS W.1 ⟶ T)
      (φ : Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) →+* x.carrier),
      yoneda.map g ≫ j.hom = x.hom.hom ∧
      (BigFppfOver.toScheme B S hS).map g ≫ ((BigFppfOver.toScheme B S hS).obj T).isoSpec.hom =
        Spec.map (CommRingCat.ofHom φ) ∧
      @IsFractionRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) _ x.carrier _ φ.toAlgebra :=
  DCAG.AlgebraicSpace.exists_isFractionRing_of_isOpenImmersion hW hWi hη hj hηj hx

/-- **Lemma 3.6 (1)**, by `DCAG.AlgebraicSpace.isFlatHom_of_isGenericPoint`. -/
theorem lem_triangulated_integral_affine_flat (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hη : IsGenericPoint η Set.univ)
    {x : Representative W} (hx : x.Represents η)
    [Mono x.hom.hom] : IsFlatHom x.hom :=
  DCAG.AlgebraicSpace.isFlatHom_of_isGenericPoint hW hWi hη hx

/-- **Lemma 3.6 (2)**, by `DCAG.AlgebraicSpace.moduleSupportSet_ideal_eq_univ`. -/
theorem lem_triangulated_integral_ideal (hWi : IsIntegralSpace B S hS W.1)
    {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥) (hW : IsNoetherianSpace W) :
    moduleSupportSet B S hS W I.1.toSheafOfModules = Set.univ :=
  DCAG.AlgebraicSpace.moduleSupportSet_ideal_eq_univ hWi hI hW

/-- **Lemma 3.6 (2)**, by `DCAG.AlgebraicSpace.notMem_moduleSupportSet_cokernel_ideal`. -/
theorem lem_triangulated_integral_ideal_quotient (hWi : IsIntegralSpace B S hS W.1)
    {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥) (hW : IsNoetherianSpace W) {η : Pts W}
    (hη : IsGenericPoint η Set.univ) : η ∉ moduleSupportSet B S hS W
      (cokernel (C := Space.Modules.{u, u} B S hS W.1 W.2) I.1.ι) :=
  DCAG.AlgebraicSpace.notMem_moduleSupportSet_cokernel_ideal hWi hI hW hη

end IntegralSpace

section ClosedPoint

variable {k L : Type u} [Field k] [Field L] {hk : B.Contains (Spec (.of k))}
  {hL : B.Contains (Spec (.of L))} {σ : Spec (.of k) ⟶ S} {τ : Spec (.of L) ⟶ S}
  {P : AlgebraicSpaces B S hS} {f : P ⟶ fieldSpace hS hk σ} {p : fieldSpace hS hL τ ⟶ P}

/-- **Lemma 3.8 (1)**, by `DCAG.AlgebraicSpace.finite_of_isClosedImmersion_fieldSpace`. -/
theorem lem_triangulated_index_point_closed_finite (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hp : IsClosedImmersion B S hS p.hom) : (fieldSpaceRingHom (p ≫ f)).Finite :=
  DCAG.AlgebraicSpace.finite_of_isClosedImmersion_fieldSpace hf hp

/-- **Lemma 3.8 (1)**, by
`DCAG.AlgebraicSpace.isZero_fieldCohomology_structureSheafPushforward`. -/
theorem lem_triangulated_index_point_closed_higher_cohomology (hp : IsClosedImmersion B S hS p.hom)
    {q : ℕ} (hq : q ≠ 0) : IsZero (fieldCohomology f (structureSheafPushforward B S hS p) q) :=
  DCAG.AlgebraicSpace.isZero_fieldCohomology_structureSheafPushforward hp hq

/-- **Lemma 3.8 (1)**, by
`DCAG.AlgebraicSpace.nonempty_fieldCohomology_structureSheafPushforward_zero`. -/
theorem lem_triangulated_index_point_closed [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    Nonempty (fieldCohomology f (structureSheafPushforward B S hS p) 0 ≃ₗ[k] L) :=
  DCAG.AlgebraicSpace.nonempty_fieldCohomology_structureSheafPushforward_zero hp h

/-- **Lemma 3.8 (1)**, by `DCAG.AlgebraicSpace.eulerChar_structureSheafPushforward`. -/
theorem lem_triangulated_index_point_closed_euler_characteristic [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    eulerChar f (structureSheafPushforward B S hS p) = Module.finrank k L :=
  DCAG.AlgebraicSpace.eulerChar_structureSheafPushforward hp h

/-- **Lemma 3.8 (2)**, by `DCAG.AlgebraicSpace.exists_isClosedPt_of_isProperHom`. -/
theorem lem_triangulated_index_point_nonempty_closed_point [Nonempty (Pts P)] (hf : IsProperHom f) :
    ∃ y : Pts P, IsClosedPt y :=
  DCAG.AlgebraicSpace.exists_isClosedPt_of_isProperHom hf

/-- **Lemma 3.8 (2)**, by
`DCAG.AlgebraicSpace.isClosedImmersion_and_finite_of_isClosedPt`. -/
theorem lem_triangulated_index_point_nonempty_residue_field (hf : IsProperHom f) {y : Pts P}
    (hy : IsClosedPt y) {x : Representative P} (hx : x.Represents y) [hm : Mono x.hom.hom] :
    IsClosedImmersion B S hS x.hom.hom ∧
      (fieldSpaceRingHom (hL := x.contained) (τ := x.toBase) (x.hom ≫ f)).Finite :=
  DCAG.AlgebraicSpace.isClosedImmersion_and_finite_of_isClosedPt hf hy hx

/-- **Lemma 3.8 (2)**, by `DCAG.AlgebraicSpace.one_le_eulerIndex`. -/
theorem lem_triangulated_index_point_nonempty [Nonempty (Pts P)]
    (hf : IsProperHom f) : 1 ≤ eulerIndex f :=
  DCAG.AlgebraicSpace.one_le_eulerIndex hf

/-- **Lemma 3.8 (3)**, by `DCAG.AlgebraicSpace.eulerIndex_eq_one_of_section`. -/
theorem lem_triangulated_index_point_rational (hf : IsProperHom f) (s : fieldSpace hS hk σ ⟶ P)
    (hs : s ≫ f = 𝟙 _) : eulerIndex f = 1 :=
  DCAG.AlgebraicSpace.eulerIndex_eq_one_of_section hf s hs

end ClosedPoint

/-- **Lemma 3.10**, by `DCAG.AlgebraicSpace.exists_isCoherent_forall_homology_push_iso`. -/
theorem lem_triangulated_generic_pushforward {W : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) {f : Y ⟶ X}
    (hf : IsProperHom f) {i : W ⟶ X} (hi : IsClosedImmersion B S hS i.hom)
    (hWi : IsIntegralSpace B S hS W.1) {η : Pts W} (hη : IsGenericPoint η Set.univ)
    {r : Representative X} (hr : r.Represents (ptsMap i η)) [Mono r.hom.hom]
    {F : Space.Modules.{u, u} B S hS (pullback f r.hom).1 (pullback f r.hom).2}
    (hF : IsCoherent B S hS (pullback f r.hom).1 (pullback f r.hom).2 F) :
    ∃ (G : Space.Modules.{u, u} B S hS Y.1 Y.2) (T : Set (Pts W)), IsCoherent B S hS Y.1 Y.2 G ∧
      supportedModules B S hS Y (ptsMap f ⁻¹' Set.range (ptsMap i)) G ∧
      IsClosed T ∧ T ≠ Set.univ ∧
      (∀ q : ℕ, ∃ (N M : Space.Modules.{u, u} B S hS W.1 W.2) (a : M ⟶ N)
        (b : M ⟶ ⨁ fun _ : Fin (Module.finrank r.carrier
          (fieldCohomology (pullback.snd f r.hom) F q)) ↦ SheafOfModules.unit _),
        IsCoherent B S hS W.1 W.2 N ∧ IsCoherent B S hS W.1 W.2 M ∧
        Nonempty ((DerivedCategory.homologyFunctor _ (q : ℤ)).obj
          ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G)) ≅
            (modulePushforward B S hS i).obj N) ∧
        supportedModules B S hS W T (kernel a) ∧ supportedModules B S hS W T (cokernel a) ∧
        supportedModules B S hS W T (kernel b) ∧ supportedModules B S hS W T (cokernel b)) ∧
      ∀ q : ℤ, q < 0 → IsZero ((DerivedCategory.homologyFunctor _ q).obj
        ((push f).obj ((DerivedCategory.singleFunctor _ 0).obj G))) :=
  DCAG.AlgebraicSpace.exists_isCoherent_forall_homology_push_iso hX hf hi hWi hη hr hF

section DenseImage

attribute [local instance] pointTopology

/-- **Theorem 3.11 (1)**, by
`DCAG.DirectImageLocalization.isRetractDense_of_forall_supportedPush`. -/
theorem thm_index_dense
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A)) (hZf : Z ⊆ Set.range (ptsMap f)) :
    P.IsRetractDense :=
  DCAG.DirectImageLocalization.isRetractDense_of_forall_supportedPush hX hf hZ P hP hZf

/-- **Theorem 3.11 (1)**, by
`DCAG.DirectImageLocalization.eq_top_of_forall_supportedPush_of_isStableUnderRetracts`. -/
theorem thm_index_dense_thick_subcategories
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))
    [P.IsStableUnderRetracts]
    (hZf : Z ⊆ Set.range (ptsMap f)) : P = ⊤ :=
  DCAG.DirectImageLocalization.eq_top_of_forall_supportedPush_of_isStableUnderRetracts
    hX hf hZ P hP hZf

/-- **Theorem 3.11 (2)**, by
`DCAG.DirectImageLocalization.eq_top_of_forall_hasFibreIndexOne`. -/
theorem thm_index_part2
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ x ∈ Z, HasFibreIndexOne f x) : P = ⊤ :=
  DCAG.DirectImageLocalization.eq_top_of_forall_hasFibreIndexOne hX hf hZ P hP h

/-- **Corollary 3.12**, by
`DirectImageLocalization.isTriangulated_essImage_quotientPush_and_hasRetractDenseImage`. -/
theorem cor_image_essential_image
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f)
    {Z : Set (Pts X)} (hZ : IsClosed Z) [(quotientPush f hX hf hZ).Full] :
    (quotientPush f hX hf hZ).essImage.IsTriangulated ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage :=
  DCAG.DirectImageLocalization.isTriangulated_essImage_quotientPush_and_hasRetractDenseImage
    hX hf h hZ

/-- **Corollary 3.12**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_forall_hasFibreIndexOne`. -/
theorem cor_image
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {Z : Set (Pts X)} (hZ : IsClosed Z) [(quotientPush f hX hf hZ).Full]
    (hd : ∀ x ∈ Z, HasFibreIndexOne f x) : (quotientPush f hX hf hZ).IsEquivalence :=
  DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_forall_hasFibreIndexOne hX
    hf hZ hd

/-- **Corollary 3.12**, by
`DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_section`. -/
theorem cor_image_rational_point {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : IsClosedPt x) [(quotientPush f hX hf hx).Full]
    {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] {s : r.space ⟶ pullback f r.hom}
    (hs : s ≫ pullback.snd f r.hom = 𝟙 _) : (quotientPush f hX hf hx).IsEquivalence :=
  DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_section hX hf hx hr hs

end DenseImage

/-- **Lemma 3.14 (1)**, by `DCAG.DirectImageLocalization.dbCohSupported_pull`. -/
theorem lem_triangulated_tor_regular_bounded {V W : AlgebraicSpaces B S hS} {a : V ⟶ W}
    (h : RelativelyPerfect.HasGlobalFiniteTorDimension a)
    (hV : IsNoetherianSpace V) (hW : IsNoetherianSpace W) (T : Set (Pts W)) :
    DbCohSupported W T ≤ (DbCohSupported V (ptsMap a ⁻¹' T)).inverseImage (pull a) :=
  DCAG.DirectImageLocalization.dbCohSupported_pull h hV hW T

/-- **Lemma 3.14 (2)**, by
`DCAG.DirectImageLocalization.isZero_homology_pull_of_isRegularSpace`. -/
theorem lem_triangulated_tor_regular_regular_bound {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) {F : Space.Modules.{u, u} B S hS W.1 W.2}
    (hF : qcoh W F) {q : ℤ} (hq : q < -e) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) q).obj
      ((pull a).obj ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS W.1 W.2) 0).obj F))) :=
  DCAG.DirectImageLocalization.isZero_homology_pull_of_isRegularSpace a hW he hF hq

/-- **Lemma 3.14 (2)**, by
`DCAG.DirectImageLocalization.hasGlobalFiniteTorDimension_of_isRegularSpace`. -/
theorem lem_triangulated_tor_regular_regular {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) : RelativelyPerfect.HasGlobalFiniteTorDimension a :=
  DCAG.DirectImageLocalization.hasGlobalFiniteTorDimension_of_isRegularSpace a hW he

section Composition

attribute [local instance] pointTopology

variable {V W : AlgebraicSpaces B S hS}

/-- **Lemma 3.15**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.isEquivalence_quotientPushComp` and
`DCAG.DirectImageLocalization.quotientPushCompIso`. -/
theorem lem_composition_tor {a : V ⟶ W} {b : W ⟶ X} (hX : IsNoetherianSpace X)
    (hW : IsNoetherianSpace W) (ha : IsProperHom a) (hb : IsProperHom b)
    (h : IsStructureUnitIso a) {T : Set (Pts X)} (hT : IsClosed T)
    (H : DbCohSupported W (ptsMap b ⁻¹' T) ≤ (DbCoh V).inverseImage (pull a)) :
    ∃ (Ψ : SupportedQuotient (a ≫ b) T ⥤ SupportedQuotient b T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧ Ψ.IsEquivalence ∧
      Nonempty (toSupportedQuotient (a ≫ b) T ⋙ Ψ ≅
        supportedPushComp a b hW ha (hT.preimage (continuous_pointsMap B S hS b.hom)) ⋙
          toSupportedQuotient b T) ∧
      Nonempty (Ψ ⋙ quotientPush b hX hb hT ≅
        quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT) :=
  have hT' := hT.preimage (continuous_pointsMap B S hS b.hom)
  ⟨quotientPushComp a b hW ha hT', inferInstance, inferInstance,
    h.isEquivalence_quotientPushComp hW ha hT' H,
    ⟨Functor.mapVerdierQuotientIso _ _ _ _⟩, ⟨quotientPushCompIso a b hW ha hT' hX hb hT⟩⟩

/-- **Lemma 3.15**, by
`DCAG.DirectImageLocalization.IsStructureUnitIso.quotientPush_comp_iff`. -/
theorem lem_composition_tor_full_faithfulness {a : V ⟶ W} {b : W ⟶ X}
    (hW : IsNoetherianSpace W) (ha : IsProperHom a) (h : IsStructureUnitIso a) {T : Set (Pts X)}
    (H : DbCohSupported W (ptsMap b ⁻¹' T) ≤ (DbCoh V).inverseImage (pull a))
    (hX : IsNoetherianSpace X) (hb : IsProperHom b)
    (hT' : IsClosed T) :
    let Φ := quotientPush b hX hb hT'
    let Φ' := quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT'
    ((Φ'.Full ∧ Φ'.Faithful) ↔ Φ.Full ∧ Φ.Faithful) ∧ (Φ'.IsEquivalence ↔ Φ.IsEquivalence) := by
  exact h.quotientPush_comp_iff hW ha H hX hb hT'

/-- **Lemma 3.16 (1)**, by
`DCAG.DirectImageLocalization.exists_isTriangulated_nonempty_comp_quotientPush_iso`. -/
theorem lem_composition_full_functor {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) (hW : IsNoetherianSpace W) :
    ∃ (Ψ : SupportedQuotient (a ≫ b) T ⥤ SupportedQuotient b T) (_ : Ψ.CommShift ℤ),
      Ψ.IsTriangulated ∧
      Nonempty (toSupportedQuotient (a ≫ b) T ⋙ Ψ ≅
        supportedPushComp a b hW ha (hT.preimage (continuous_pointsMap B S hS b.hom)) ⋙
          toSupportedQuotient b T) ∧
      Nonempty (Ψ ⋙ quotientPush b hX hb hT ≅
        quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT) :=
  DCAG.DirectImageLocalization.exists_isTriangulated_nonempty_comp_quotientPush_iso hX
    ha hb hT hW

/-- **Lemma 3.16 (2)**, by
`DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_comp`. -/
theorem lem_composition_full_full {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).Full] :
    (quotientPush b hX hb hT).Full ∧ (quotientPush b hX hb hT).Faithful :=
  DCAG.DirectImageLocalization.full_and_faithful_quotientPush_of_comp hX ha hb hT h

/-- **Lemma 3.16 (3)**, by `DCAG.DirectImageLocalization.essImage_quotientPush_comp_le`. -/
theorem lem_composition_full_image {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) :
    (quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).essImage ≤
      (quotientPush b hX hb hT).essImage :=
  DCAG.DirectImageLocalization.essImage_quotientPush_comp_le hX ha hb hT

/-- **Lemma 3.16**, by `DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_comp`. -/
theorem lem_composition_full_equivalence {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).IsEquivalence] :
    (quotientPush b hX hb hT).IsEquivalence :=
  DCAG.DirectImageLocalization.isEquivalence_quotientPush_of_comp hX ha hb hT h

/-- **Lemma 3.16**, by
`DCAG.DirectImageLocalization.hasRetractDenseImage_quotientPush_of_comp`. -/
theorem lem_composition_full_dense_image {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : (quotientPush (a ≫ b) hX
      (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).HasRetractDenseImage) :
    (quotientPush b hX hb hT).HasRetractDenseImage :=
  DCAG.DirectImageLocalization.hasRetractDenseImage_quotientPush_of_comp hX ha hb hT h

end Composition

end

end

end Lan26m
