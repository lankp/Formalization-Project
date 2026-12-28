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
import FourierMukai.AlgebraicSpace.EulerCharacteristic.ClosedPoint
import FourierMukai.AlgebraicSpace.EulerCharacteristic.GenericPushforward
import FourierMukai.AlgebraicSpace.GenericPointChart
import FourierMukai.AlgebraicSpace.IdealSupport
import FourierMukai.DirectImageLocalization.Composition
import FourierMukai.DirectImageLocalization.DenseImage
import FourierMukai.DirectImageLocalization.FiniteTorDimension
import FourierMukai.DirectImageLocalization.RegularBase
import FourierMukai.DirectImageLocalization.SplitUnit
import FourierMukai.ForStacks.CategoryTheory.Triangulated.FullOfQuotient
import FourierMukai.ForStacks.CategoryTheory.Triangulated.RetractClosure

/-!
# The solution of the third-tier comparator for [Lan26m]: the localized direct image

The statements of `Preprints/Full/Lan26m.lean` on indices, dense images and the
functor on the Verdier quotient (Section 3), proved from the library's tagged theorems.
-/

namespace Lan26m

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated
open AlgebraicGeometry AlgebraicGeometry.Space DerivedCategory
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.CategoricalPreliminaries
open FourierMukai.DirectImageLocalization
open FourierMukai.IntegralTransform FourierMukai.IntegralTransform.Elliptic

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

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
`FourierMukai.AlgebraicSpace.exists_isAffine_isOpenImmersion_mem_range`. -/
theorem lem_triangulated_integral_affine_neighbourhood (hW : IsNoetherianSpace W)
    (hη : IsGenericPoint η Set.univ) {U : Set (Pts W)} (hU : IsOpen U) (hηU : η ∈ U) :
    ∃ (T : BigFppfOver B S hS) (j : AlgebraicGeometry.yonedaSpace B S hS T ⟶ W),
      IsAffine ((BigFppfOver.toScheme B S hS).obj T) ∧ IsOpenImmersion B S hS j.hom ∧
        η ∈ Set.range (ptsMap j) ∧ Set.range (ptsMap j) ⊆ U :=
  FourierMukai.AlgebraicSpace.exists_isAffine_isOpenImmersion_mem_range hW hη hU hηU

/-- **Lemma 3.6 (1)**, by
`FourierMukai.AlgebraicSpace.isNoetherianRing_and_isDomain_of_isOpenImmersion`. -/
theorem lem_triangulated_integral_affine (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hj : IsOpenImmersion B S hS j.hom) (hηj : η ∈ Set.range (ptsMap j))
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)] :
    IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) ∧
      IsDomain Γ((BigFppfOver.toScheme B S hS).obj T, ⊤) :=
  FourierMukai.AlgebraicSpace.isNoetherianRing_and_isDomain_of_isOpenImmersion hW hWi hj hηj

/-- **Lemma 3.6 (1)**, by `FourierMukai.AlgebraicSpace.exists_isFractionRing_of_isOpenImmersion`. -/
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
  FourierMukai.AlgebraicSpace.exists_isFractionRing_of_isOpenImmersion hW hWi hη hj hηj hx

/-- **Lemma 3.6 (1)**, by `FourierMukai.AlgebraicSpace.isFlatHom_of_isGenericPoint`. -/
theorem lem_triangulated_integral_affine_flat (hW : IsNoetherianSpace W)
    (hWi : IsIntegralSpace B S hS W.1)
    (hη : IsGenericPoint η Set.univ)
    {x : Representative W} (hx : x.Represents η)
    [Mono x.hom.hom] : IsFlatHom x.hom :=
  FourierMukai.AlgebraicSpace.isFlatHom_of_isGenericPoint hW hWi hη hx

/-- **Lemma 3.6 (2)**, by `FourierMukai.AlgebraicSpace.moduleSupportSet_ideal_eq_univ`. -/
theorem lem_triangulated_integral_ideal (hWi : IsIntegralSpace B S hS W.1)
    {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥) (hW : IsNoetherianSpace W) :
    moduleSupportSet B S hS W I.1.toSheafOfModules = Set.univ :=
  FourierMukai.AlgebraicSpace.moduleSupportSet_ideal_eq_univ hWi hI hW

/-- **Lemma 3.6 (2)**, by `FourierMukai.AlgebraicSpace.notMem_moduleSupportSet_cokernel_ideal`. -/
theorem lem_triangulated_integral_ideal_quotient (hWi : IsIntegralSpace B S hS W.1)
    {I : QuasicoherentIdeals B S hS W} (hI : I.1 ≠ ⊥) (hW : IsNoetherianSpace W) {η : Pts W}
    (hη : IsGenericPoint η Set.univ) : η ∉ moduleSupportSet B S hS W
      (cokernel (C := Space.Modules.{u, u} B S hS W.1 W.2) I.1.ι) :=
  FourierMukai.AlgebraicSpace.notMem_moduleSupportSet_cokernel_ideal hWi hI hW hη

end IntegralSpace

section ClosedPoint

variable {k L : Type u} [Field k] [Field L] {hk : B.Contains (Spec (.of k))}
  {hL : B.Contains (Spec (.of L))} {σ : Spec (.of k) ⟶ S} {τ : Spec (.of L) ⟶ S}
  {P : AlgebraicSpaces B S hS} {f : P ⟶ fieldSpace hS hk σ} {p : fieldSpace hS hL τ ⟶ P}

/-- **Lemma 3.8 (1)**, by `FourierMukai.AlgebraicSpace.finite_of_isClosedImmersion_fieldSpace`. -/
theorem lem_triangulated_index_point_closed_finite (hf : IsLocallyOfFiniteType B S hS f.hom)
    (hp : IsClosedImmersion B S hS p.hom) : (fieldSpaceRingHom (p ≫ f)).Finite :=
  FourierMukai.AlgebraicSpace.finite_of_isClosedImmersion_fieldSpace hf hp

/-- **Lemma 3.8 (1)**, by
`FourierMukai.AlgebraicSpace.isZero_fieldCohomology_structureSheafPushforward`. -/
theorem lem_triangulated_index_point_closed_higher_cohomology (hp : IsClosedImmersion B S hS p.hom)
    {q : ℕ} (hq : q ≠ 0) : IsZero (fieldCohomology f (structureSheafPushforward B S hS p) q) :=
  FourierMukai.AlgebraicSpace.isZero_fieldCohomology_structureSheafPushforward hp hq

/-- **Lemma 3.8 (1)**, by
`FourierMukai.AlgebraicSpace.nonempty_fieldCohomology_structureSheafPushforward_zero`. -/
theorem lem_triangulated_index_point_closed [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    Nonempty (fieldCohomology f (structureSheafPushforward B S hS p) 0 ≃ₗ[k] L) :=
  FourierMukai.AlgebraicSpace.nonempty_fieldCohomology_structureSheafPushforward_zero hp h

/-- **Lemma 3.8 (1)**, by `FourierMukai.AlgebraicSpace.eulerChar_structureSheafPushforward`. -/
theorem lem_triangulated_index_point_closed_euler_characteristic [Algebra k L]
    (hp : IsClosedImmersion B S hS p.hom) (h : fieldSpaceRingHom (p ≫ f) = algebraMap k L) :
    eulerChar f (structureSheafPushforward B S hS p) = Module.finrank k L :=
  FourierMukai.AlgebraicSpace.eulerChar_structureSheafPushforward hp h

/-- **Lemma 3.8 (2)**, by `FourierMukai.AlgebraicSpace.exists_isClosedPt_of_isProperHom`. -/
theorem lem_triangulated_index_point_nonempty_closed_point [Nonempty (Pts P)] (hf : IsProperHom f) :
    ∃ y : Pts P, IsClosedPt y :=
  FourierMukai.AlgebraicSpace.exists_isClosedPt_of_isProperHom hf

/-- **Lemma 3.8 (2)**, by
`FourierMukai.AlgebraicSpace.isClosedImmersion_and_finite_of_isClosedPt`. -/
theorem lem_triangulated_index_point_nonempty_residue_field (hf : IsProperHom f) {y : Pts P}
    (hy : IsClosedPt y) {x : Representative P} (hx : x.Represents y) [hm : Mono x.hom.hom] :
    IsClosedImmersion B S hS x.hom.hom ∧
      (fieldSpaceRingHom (hL := x.contained) (τ := x.toBase) (x.hom ≫ f)).Finite :=
  FourierMukai.AlgebraicSpace.isClosedImmersion_and_finite_of_isClosedPt hf hy hx

/-- **Lemma 3.8 (2)**, by `FourierMukai.AlgebraicSpace.one_le_eulerIndex`. -/
theorem lem_triangulated_index_point_nonempty [Nonempty (Pts P)]
    (hf : IsProperHom f) : 1 ≤ eulerIndex f :=
  FourierMukai.AlgebraicSpace.one_le_eulerIndex hf

/-- **Lemma 3.8 (3)**, by `FourierMukai.AlgebraicSpace.eulerIndex_eq_one_of_section`. -/
theorem lem_triangulated_index_point_rational (hf : IsProperHom f) (s : fieldSpace hS hk σ ⟶ P)
    (hs : s ≫ f = 𝟙 _) : eulerIndex f = 1 :=
  FourierMukai.AlgebraicSpace.eulerIndex_eq_one_of_section hf s hs

end ClosedPoint

/-- **Lemma 3.10**, by `FourierMukai.AlgebraicSpace.exists_isCoherent_forall_homology_push_iso`. -/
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
  FourierMukai.AlgebraicSpace.exists_isCoherent_forall_homology_push_iso hX hf hi hWi hη hr hF

section DenseImage

attribute [local instance] pointTopology

/-- **Theorem 3.11 (1)**, by
`FourierMukai.DirectImageLocalization.isRetractDense_of_forall_supportedPush`. -/
theorem thm_index_dense
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A)) (hZf : Z ⊆ Set.range (ptsMap f)) :
    P.IsRetractDense :=
  FourierMukai.DirectImageLocalization.isRetractDense_of_forall_supportedPush hX hf hZ P hP hZf

/-- **Theorem 3.11 (1)**, by
`FourierMukai.DirectImageLocalization.eq_top_of_forall_supportedPush_of_isStableUnderRetracts`. -/
theorem thm_index_dense_thick_subcategories
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))
    [P.IsStableUnderRetracts]
    (hZf : Z ⊆ Set.range (ptsMap f)) : P = ⊤ :=
  FourierMukai.DirectImageLocalization.eq_top_of_forall_supportedPush_of_isStableUnderRetracts
    hX hf hZ P hP hZf

/-- **Theorem 3.11 (2)**, by
`FourierMukai.DirectImageLocalization.eq_top_of_forall_hasFibreIndexOne`. -/
theorem thm_index_part2
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) {Z : Set (Pts X)} (hZ : IsClosed Z)
    (P : ObjectProperty (DbCohSupported X Z).FullSubcategory) [P.IsTriangulated]
    (hP : ∀ A, P ((supportedPush f hX hf hZ).obj A))
    [P.IsClosedUnderIsomorphisms]
    (h : ∀ x ∈ Z, HasFibreIndexOne f x) : P = ⊤ :=
  FourierMukai.DirectImageLocalization.eq_top_of_forall_hasFibreIndexOne hX hf hZ P hP h

/-- **Corollary 3.12**, by
`DirectImageLocalization.isTriangulated_essImage_quotientPush_and_hasRetractDenseImage`. -/
theorem cor_image_essential_image
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f) (h : IsStructureUnitIso f)
    {Z : Set (Pts X)} (hZ : IsClosed Z) [(quotientPush f hX hf hZ).Full] :
    (quotientPush f hX hf hZ).essImage.IsTriangulated ∧
      (quotientPush f hX hf hZ).HasRetractDenseImage :=
  FourierMukai.DirectImageLocalization.isTriangulated_essImage_quotientPush_and_hasRetractDenseImage
    hX hf h hZ

/-- **Corollary 3.12**, by
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_forall_hasFibreIndexOne`. -/
theorem cor_image
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    {Z : Set (Pts X)} (hZ : IsClosed Z) [(quotientPush f hX hf hZ).Full]
    (hd : ∀ x ∈ Z, HasFibreIndexOne f x) : (quotientPush f hX hf hZ).IsEquivalence :=
  FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_forall_hasFibreIndexOne hX
    hf hZ hd

/-- **Corollary 3.12**, by
`FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_section`. -/
theorem cor_image_rational_point {f : Y ⟶ X} (hX : IsNoetherianSpace X)
    (hf : IsProperHom f) {x : Pts X} (hx : IsClosedPt x) [(quotientPush f hX hf hx).Full]
    {r : Representative X} (hr : r.Represents x) [Mono r.hom.hom] {s : r.space ⟶ pullback f r.hom}
    (hs : s ≫ pullback.snd f r.hom = 𝟙 _) : (quotientPush f hX hf hx).IsEquivalence :=
  FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_section hX hf hx hr hs

end DenseImage

/-- **Lemma 3.14 (1)**, by `FourierMukai.DirectImageLocalization.dbCohSupported_pull`. -/
theorem lem_triangulated_tor_regular_bounded {V W : AlgebraicSpaces B S hS} {a : V ⟶ W}
    (h : RelativelyPerfect.HasGlobalFiniteTorDimension a)
    (hV : IsNoetherianSpace V) (hW : IsNoetherianSpace W) (T : Set (Pts W)) :
    DbCohSupported W T ≤ (DbCohSupported V (ptsMap a ⁻¹' T)).inverseImage (pull a) :=
  FourierMukai.DirectImageLocalization.dbCohSupported_pull h hV hW T

/-- **Lemma 3.14 (2)**, by
`FourierMukai.DirectImageLocalization.isZero_homology_pull_of_isRegularSpace`. -/
theorem lem_triangulated_tor_regular_regular_bound {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) {F : Space.Modules.{u, u} B S hS W.1 W.2}
    (hF : qcoh W F) {q : ℤ} (hq : q < -e) :
    IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS V.1 V.2) q).obj
      ((pull a).obj ((DerivedCategory.singleFunctor
        (Space.Modules.{u, u} B S hS W.1 W.2) 0).obj F))) :=
  FourierMukai.DirectImageLocalization.isZero_homology_pull_of_isRegularSpace a hW he hF hq

/-- **Lemma 3.14 (2)**, by
`FourierMukai.DirectImageLocalization.hasGlobalFiniteTorDimension_of_isRegularSpace`. -/
theorem lem_triangulated_tor_regular_regular {V W : AlgebraicSpaces B S hS} (a : V ⟶ W)
    (hW : IsRegularSpace W) {e : ℕ}
    (he : dimension B S hS W.1 W.2 ≤ e) : RelativelyPerfect.HasGlobalFiniteTorDimension a :=
  FourierMukai.DirectImageLocalization.hasGlobalFiniteTorDimension_of_isRegularSpace a hW he

section Composition

attribute [local instance] pointTopology

variable {V W : AlgebraicSpaces B S hS}

/-- **Lemma 3.15**, by
`FourierMukai.DirectImageLocalization.IsStructureUnitIso.isEquivalence_quotientPushComp` and
`FourierMukai.DirectImageLocalization.quotientPushCompIso`. -/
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
`FourierMukai.DirectImageLocalization.IsStructureUnitIso.quotientPush_comp_iff`. -/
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
`FourierMukai.DirectImageLocalization.exists_isTriangulated_nonempty_comp_quotientPush_iso`. -/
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
  FourierMukai.DirectImageLocalization.exists_isTriangulated_nonempty_comp_quotientPush_iso hX
    ha hb hT hW

/-- **Lemma 3.16 (2)**, by
`FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_comp`. -/
theorem lem_composition_full_full {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).Full] :
    (quotientPush b hX hb hT).Full ∧ (quotientPush b hX hb hT).Faithful :=
  FourierMukai.DirectImageLocalization.full_and_faithful_quotientPush_of_comp hX ha hb hT h

/-- **Lemma 3.16 (3)**, by `FourierMukai.DirectImageLocalization.essImage_quotientPush_comp_le`. -/
theorem lem_composition_full_image {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T) :
    (quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).essImage ≤
      (quotientPush b hX hb hT).essImage :=
  FourierMukai.DirectImageLocalization.essImage_quotientPush_comp_le hX ha hb hT

/-- **Lemma 3.16**, by `FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_comp`. -/
theorem lem_composition_full_equivalence {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : IsSplitMono (structureUnit a))
    [(quotientPush (a ≫ b) hX (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).IsEquivalence] :
    (quotientPush b hX hb hT).IsEquivalence :=
  FourierMukai.DirectImageLocalization.isEquivalence_quotientPush_of_comp hX ha hb hT h

/-- **Lemma 3.16**, by
`FourierMukai.DirectImageLocalization.hasRetractDenseImage_quotientPush_of_comp`. -/
theorem lem_composition_full_dense_image {a : V ⟶ W} {b : W ⟶ X}
    (hX : IsNoetherianSpace X) (ha : IsProperHom a) (hb : IsProperHom b)
    {T : Set (Pts X)} (hT : IsClosed T)
    (h : (quotientPush (a ≫ b) hX
      (isProper_comp B S hS V.2 W.2 X.2 _ _ ha hb) hT).HasRetractDenseImage) :
    (quotientPush b hX hb hT).HasRetractDenseImage :=
  FourierMukai.DirectImageLocalization.hasRetractDenseImage_quotientPush_of_comp hX ha hb hT h

end Composition

end

end

end Lan26m
