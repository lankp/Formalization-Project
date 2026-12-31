/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.Defs
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.FieldExtension.Defs
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Gorenstein.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.QuasiExcellent.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularLocus.Defs
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.ResidueField.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.ProjectiveBundle.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.Defs
import SchemeTheory.CohomologyOfSchemes.DerivedSections
import SchemeTheory.Varieties.CurveTensorEuler.Basic
import SchemeTheory.AlgebraicCurves.Models.SplitConicModel
import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import SchemeTheory.CohomologyOfSchemes.HypersurfaceCohomology
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import Preliminaries.MoreOnAlgebra.Excellent.Basic
import Preliminaries.CommutativeAlgebra.NodalChart.Regularity
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.ClosedCover
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Coherent.DbCoh
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Localization.EssSurj
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Regularity.RegularGerm
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.DiagonalKernel
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.Examples.ArithmeticConic.Excellent
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.InseparableBaseChange
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.ProjectiveBundleZeroKernel
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.IntegralSpace
import TriangulatedCategories.VerdierLocalization.VerdierQuotientGeneration
import Preliminaries.CommutativeAlgebra.RegularLocalRing.Hypersurface
import TopicsForDerivedCategoriesInGeometry.Perfectness.ClassicalGenerators
import TopicsForDerivedCategoriesInGeometry.Perfectness.ClosedFibre
import TopicsForDerivedCategoriesInGeometry.Perfectness.RegularLocus
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.ProperFiniteTorDimension
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DiagonalIdealSetup
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.DimensionOneBase
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.EtaleBaseChange
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.FieldBase
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GermwiseCriterion
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.GraphKernel
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.LocusOpen
import TopicsForDerivedCategoriesInGeometry.SingularityTheory.SingularityCategory.RegularTotalSpaces

/-!
# The results of `preprints/Full/Lan26g.lean`, proved

The solution module of Lake's comparator for `comparator/Full/Lan26g.json`: each theorem has the
name and the statement it has in the challenge `preprints/Full/Lan26g.lean` and is proved by the
library's tagged theorem.

## References

* [Lan26g] P. Lank, *Germwise singular Fourier–Mukai partnerships*.
-/

namespace Lan26g

section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space
open DCAG DCAG.CategoricalPreliminaries DCAG.IntegralTransform
  DCAG.Openness DCAG.Perfectness DCAG.RelativelyPerfect
open DCAG.IntegralTransform (structureObj)
open DCAG.AlgebraicSpace.Elliptic (IsGorensteinHom)
open DCAG.Examples.Elliptic (isRelativelyPerfect_fst_snd_idealSheaf)
open DCAG.IntegralTransform.Elliptic (idealSheaf structureUnit)
open DCAG.AlgebraicSpace DCAG.SingularityCategory
open DCAG.BaseChange (rightAdjointObjIso)
open DCAG.BaseChange (isNoetherianSpace_of_isProperHom isProperHom_fst isProperHom_snd)

-- Each statement keeps all its hypotheses, also where the proof does not use them.
set_option linter.unusedSectionVars false
set_option linter.unusedVariables false

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
-- AxiomMath proves these properties again; this choice makes the terms independent of imports.
attribute [local instance 10000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
  DerivedCategory.instAdditiveShiftFunctorInt instHasWeakSheafifyOfHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective
-- The statement file does not import these two; without them Lean finds the instances it has there.
attribute [-instance] CategoryTheory.Sheaf.hasSheafifyAddCommGrpCat
  CategoryTheory.Sheaf.wEqualsLocallyBijectiveAddCommGrpCat

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Generators

/-! ### Section 3 -/

/-- **Lemma 3.2**, by the library's tagged theorem. -/
theorem lem_reduced_subscheme_generation
    {Z X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    DbCohSupported X (Set.range (ptsMap i)) = ((DbCoh Z).map (push i)).triangEnvelope :=
  DCAG.AlgebraicSpace.dbCohSupported_range_eq_triangEnvelope hX i hi

/-- **Lemma 3.3**, by the library's tagged theorem. -/
theorem lem_classical_generation_from_irreducible_components
    {n : ℕ} {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    {Z : Fin (n + 1) → AlgebraicSpaces B S hS} (i : ∀ r, Z r ⟶ X)
    (hi : ∀ r, IsClosedImmersion B S hS (i r).hom)
    (hcov : ⋃ r, Set.range (ptsMap (i r)) = Set.univ) (G : ∀ r, D B S hS (Z r))
    (hG : ∀ r, (ObjectProperty.singleton (G r)).triangEnvelope = DbCoh (Z r)) :
    (ObjectProperty.singleton (⨁ fun r ↦ (push (i r)).obj (G r))).triangEnvelope = DbCoh X :=
  DCAG.AlgebraicSpace.triangEnvelope_biproduct_push_eq_dbCoh hX i hi hcov G hG

/-- **Remark 3.5**, by the library's tagged theorem. -/
theorem rmk_regular_locus_by_presentation {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hsurj : Function.Surjective (ptsMap s)) :
    (∀ p : Pts X, [p ∈ DCAG.AlgebraicSpace.regularLocus X, ∃ q, ptsMap s q = p ∧
      q ∈ DCAG.AlgebraicSpace.regularLocus U,
      ∀ q, ptsMap s q = p → q ∈ DCAG.AlgebraicSpace.regularLocus U].TFAE) ∧
      ptsMap s '' DCAG.AlgebraicSpace.regularLocus U =
        DCAG.AlgebraicSpace.regularLocus X :=
  ⟨tfae_mem_regularLocus s hs hsurj, image_ptsMap_regularLocus s hs hsurj⟩

/-- **Lemma 3.6**, by the library's tagged theorem. -/
theorem lem_existence_classical_generator_implies_open_cohomological_regular_locus
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X)
    (h : ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X) :
    IsOpen (DCAG.AlgebraicSpace.regularLocus X) :=
  isOpen_regularLocus_of_exists_triangEnvelope_singleton_eq hX h

/-- **Remark 3.7**, by the library's tagged theorem. -/
theorem remark_3_7 {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) :
    IsIntegralSpace B S hS X.1 ↔
      HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsReduced Y) ∧
        IrreducibleSpace (Pts X) :=
  isIntegralSpace_iff_of_isNoetherian hX

open Pretriangulated in
/-- **Lemma 3.8**, by the library's tagged theorem. -/
theorem lem_generation_verdier_quotient {C D : Type*} [Category* C] [Category* D] [HasZeroObject C]
    [HasShift C ℤ] [Preadditive C] [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]
    [IsTriangulated C] [HasZeroObject D] [HasShift D ℤ] [Preadditive D]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated D] (K : ObjectProperty C)
    [K.IsTriangulated] [K.IsStableUnderRetracts] (q : C ⥤ D) [q.CommShift ℤ] [q.IsTriangulated]
    [q.IsLocalization K.trW] (G : C) {n : ℕ} {E : C}
    (hE : (ObjectProperty.singleton (q.obj G)).triangEnvelopeIter n (q.obj E)) :
    (ObjectProperty.ofObj fun K₀ : K.FullSubcategory ↦ G ⊞ K₀.obj).triangEnvelopeIter (6 * n + 2)
      E :=
  ObjectProperty.triangEnvelopeIter_of_triangEnvelopeIter_map q G hE

/-- **Proposition 3.9**, by the library's tagged theorem. -/
theorem prop_j_condition_stacks {X : AlgebraicSpaces B S hS}
    (hX : IsNoetherianSpace X) :
    ((∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
        IsIntegralSpace B S hS Z.1 → DCAG.AlgebraicSpace.IsJ0 Z) ↔
      ∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
        IsIntegralSpace B S hS Z.1 →
          ∃ G : D B S hS Z, (ObjectProperty.singleton G).triangEnvelope = DbCoh Z) ∧
      ((∀ (Z : AlgebraicSpaces B S hS) (i : Z ⟶ X), IsClosedImmersion B S hS i.hom →
          IsIntegralSpace B S hS Z.1 → DCAG.AlgebraicSpace.IsJ0 Z) →
        ∀ (Y : AlgebraicSpaces B S hS) (i : Y ⟶ X), IsClosedImmersion B S hS i.hom →
          ∃ G : D B S hS Y, (ObjectProperty.singleton G).triangEnvelope = DbCoh Y) :=
  ⟨forall_isJ0_iff_forall_exists_triangEnvelope_singleton_eq hX,
    fun h _ i hi ↦ exists_triangEnvelope_singleton_eq_of_isJ0 hX h i hi⟩

/-- **Corollary 3.10**, by the library's tagged theorem. -/
theorem cor_classical_generator_for_J2
    {X : AlgebraicSpaces B S hS} (hqc : IsQuasiCompactSpace B S hS X.1)
    (hqs : IsQuasiSeparatedSpace X)
    (hN : HasEtaleLocalProperty B S hS X.1 (fun Y : Scheme.{u} ↦ IsLocallyNoetherian Y))
    (h : DCAG.AlgebraicSpace.IsJ2 X) :
    ∃ G : D B S hS X, (ObjectProperty.singleton G).triangEnvelope = DbCoh X :=
  exists_triangEnvelope_singleton_eq_of_isJ2 hqc hqs hN h

/-- **Lemma 3.11**, by the library's tagged theorem. -/
theorem lem_quasi_excellent_etale_local :
    ObjectProperty.IsLocal IsQuasiExcellentScheme.{u} Scheme.etalePrecoverage :=
  isLocal_isQuasiExcellentScheme_etale

/-- **Remark 3.13**, by the library's tagged theorem. -/
theorem rmk_quasi_excellet_is_j_2 (X : AlgebraicSpaces B S hS) :
    (IsQuasiExcellentSpace X ↔ ∀ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ X.1),
      (MorphismProperty.presheaf (MorphismProperty.inverseImage
        (@Etale.{u} : MorphismProperty Scheme.{u}) (BigFppfOver.toScheme B S hS))) g →
      IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj V)) ∧
      (IsQuasiCompactSpace B S hS X.1 → IsQuasiSeparatedSpace X →
        IsQuasiExcellentSpace X → DCAG.AlgebraicSpace.IsJ2 X) :=
  ⟨isQuasiExcellentSpace_iff_forall_etale X, fun hqc hqs h ↦ h.isJ2 hqc hqs⟩

end Generators

section Section4

/-! ### Section 4 -/

open Pretriangulated in
/-- **Lemma 4.1**, by the library's tagged theorem. -/
theorem lem_restrict_adjunction_to_Verdier_quotient {C D C' D' : Type*} [Category* C] [Category* D]
    [Category* C'] [Category* D'] [HasZeroObject C] [HasZeroObject D] [HasShift C ℤ] [HasShift D ℤ]
    [Preadditive C] [Preadditive D] [∀ n : ℤ, (shiftFunctor C n).Additive]
    [∀ n : ℤ, (shiftFunctor D n).Additive] [Pretriangulated C] [Pretriangulated D]
    [IsTriangulated C] [IsTriangulated D] [HasZeroObject C'] [HasZeroObject D'] [HasShift C' ℤ]
    [HasShift D' ℤ] [Preadditive C'] [Preadditive D'] [∀ n : ℤ, (shiftFunctor C' n).Additive]
    [∀ n : ℤ, (shiftFunctor D' n).Additive] [Pretriangulated C'] [Pretriangulated D']
    {F : C ⥤ D} {G : D ⥤ C} [F.CommShift ℤ] [F.IsTriangulated] [G.CommShift ℤ] [G.IsTriangulated]
    (adj : F ⊣ G) (A : ObjectProperty C) (B : ObjectProperty D) [A.IsTriangulated]
    [A.IsStableUnderRetracts] [B.IsTriangulated] [B.IsStableUnderRetracts]
    (hF : A ≤ B.inverseImage F) (hG : B ≤ A.inverseImage G) (q : C ⥤ C') [q.CommShift ℤ]
    [q.IsTriangulated] [q.IsLocalization A.trW] (q' : D ⥤ D') [q'.CommShift ℤ] [q'.IsTriangulated]
    [q'.IsLocalization B.trW] :
    (∃ (F' : C' ⥤ D') (G' : D' ⥤ C') (_ : F'.CommShift ℤ) (_ : G'.CommShift ℤ)
        (e : q ⋙ F' ≅ F ⋙ q') (e' : q' ⋙ G' ≅ G ⋙ q) (adj' : F' ⊣ G'),
      F'.IsTriangulated ∧ G'.IsTriangulated ∧ NatTrans.CommShift e.hom ℤ ∧
        NatTrans.CommShift e'.hom ℤ ∧
        (∀ X, adj'.unit.app (q.obj X) =
          q.map (adj.unit.app X) ≫ e'.inv.app (F.obj X) ≫ G'.map (e.inv.app X)) ∧
        ∀ Y, adj'.counit.app (q'.obj Y) =
          F'.map (e'.hom.app Y) ≫ e.hom.app (G.obj Y) ≫ q'.map (adj.counit.app Y)) ∧
      (ObjectProperty.IsTriangulated (fun X ↦ A.trW (adj.unit.app X)) ∧
        ObjectProperty.IsStableUnderRetracts (fun X ↦ A.trW (adj.unit.app X))) ∧
      ObjectProperty.IsTriangulated (fun Y ↦ B.trW (adj.counit.app Y)) ∧
        ObjectProperty.IsStableUnderRetracts (fun Y ↦ B.trW (adj.counit.app Y)) :=
  ⟨⟨F.mapVerdierQuotient hF q q', G.mapVerdierQuotient hG q' q, inferInstance, inferInstance,
      F.mapVerdierQuotientIso hF q q', G.mapVerdierQuotientIso hG q' q,
      adj.mapVerdierQuotient hF hG q q', inferInstance, inferInstance, inferInstance,
      inferInstance,
      adj.mapVerdierQuotient_unit_app hF hG q q', adj.mapVerdierQuotient_counit_app hF hG q q'⟩,
    adj.isTriangulated_and_isStableUnderRetracts_coneMem_unit A,
    adj.isTriangulated_and_isStableUnderRetracts_coneMem_counit B⟩

/-- **Remark 4.5**, by the library's tagged theorem. -/
theorem rmk_serre_subcategory (X : AlgebraicSpaces B S hS)
    (hX : HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) :
    (cohInQcoh X).IsSerreClass ∧
      ∃ Φ : DerivedCategory (CoherentModules.{u, u} B S hS X.1 X.2) ⥤
          (DerivedCategoryB.derivedCategoryB (isCoherent.{u, u} B S hS X.1 X.2)).FullSubcategory,
        Nonempty (Φ ⋙ ObjectProperty.ι _ ≅
          (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory) :=
  have : Fact (HasEtaleLocalProperty B S hS X.1 fun V : Scheme.{u} ↦ IsLocallyNoetherian V) := ⟨hX⟩
  ⟨inferInstance, coherentDerivedComparison B S hS X.1 X.2,
    ⟨coherentDerivedComparisonCompιIso B S hS X.1 X.2⟩⟩

/-- **Lemma 4.6**, by the library's tagged theorem. -/
theorem lem_enhanced_bounded_above_equivalence
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    IsEquivalenceOn DerivedCategory.TStructure.t.minus
      (DerivedCategoryB.derivedCategoryBMinus (cohInQcoh X)) (cohToQcoh X).mapDerivedCategory :=
  ⟨fun K hK ↦ derivedCategoryBMinus_cohDerivedMinusInclusion_obj X ⟨K, hK⟩,
    isEquivalence_cohToQcohDerivedMinus hX⟩

/-- **Lemma 4.7**, by the library's tagged theorem. -/
theorem lem_enhanced_to_D_coh_equivalences
    {X : AlgebraicSpaces B S hS} (hX : IsNoetherianSpace X) :
    IsEquivalenceOn DerivedCategory.TStructure.t.minus
        (DerivedCategoryB.derivedCategoryBMinus (isCoherent.{u, u} B S hS X.1 X.2))
        (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory ∧
      IsEquivalenceOn DerivedCategory.TStructure.t.bounded (DbCoh X)
        (isCoherent.{u, u} B S hS X.1 X.2).ι.mapDerivedCategory :=
  ⟨⟨fun K hK ↦ derivedCategoryBMinus_cohDerivedMinusι_obj X ⟨K, hK⟩,
      isEquivalence_cohDerivedMinus hX⟩,
    ⟨fun K hK ↦ ((cohDerivedBoundedToDbCoh hX).obj ⟨K, hK⟩).property,
      isEquivalence_cohDerivedBoundedToDbCoh hX⟩⟩

/-- **Lemma 4.8**, by the library's tagged theorem. -/
theorem lem_counit_isomorphism_for_localization
    (T : BigFppfOver B S hS) [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (p : (BigFppfOver.toScheme B S hS).obj T) {Y Y' : AlgebraicSpaces B S hS}
    {f : Y ⟶ yonedaSpace B S hS T} {g : Y' ⟶ Y}
    {f' : Y' ⟶ yonedaSpace B S hS (stalkObject T p)}
    (sq : IsPullback g f' f (stalkHom T p)) (hf : IsFinitePresentation B S hS f.hom) :
    (∀ E : D B S hS Y', Dqc Y' E → IsIso ((pullPushAdj g).counit.app E)) ∧
      (∀ A : D B S hS Y, DbCoh Y A → DbCoh Y' ((pull g).obj A)) ∧
      ∀ E : D B S hS Y', DbCoh Y' E →
        ∃ A : D B S hS Y, DbCoh Y A ∧ Nonempty ((pull g).obj A ≅ E) :=
  have hg : IsFlat B S hS g.hom :=
    (isFlat_isStableUnderBaseChange B S hS).of_isPullback sq.flip (isFlat_stalkHom T p)
  have := essSurj_pullDbCoh_of_isPullback_stalkHom T p sq hf
  ⟨fun E hE ↦ isIso_pullPushAdj_counit_app_of_isPullback_stalkHom T p sq hf.2.1 E hE,
    fun _ hA ↦ dbCoh_pull_of_isFlat g hg hA, fun E hE ↦
      have ⟨A, ⟨e⟩⟩ := Functor.EssSurj.mem_essImage (F := pullDbCoh g hg) ⟨E, hE⟩
      ⟨A.obj, A.property, ⟨(ObjectProperty.ι _).mapIso e⟩⟩⟩

/-- **Lemma 4.9**, by the library's tagged theorem. -/
theorem lem_perfect_over_local_ring_iff_perfect_over_closed_fiber
    {R : Type u} [CommRing R] [IsLocalRing R]
    [IsNoetherianRing R] {T T₀ : BigFppfOver B S hS}
    (e : (BigFppfOver.toScheme B S hS).obj T ≅ Spec (.of R))
    (e₀ : (BigFppfOver.toScheme B S hS).obj T₀ ≅ Spec (.of (IsLocalRing.ResidueField R)))
    (i : T₀ ⟶ T) (hi : (BigFppfOver.toScheme B S hS).map i ≫ e.hom =
      e₀.hom ≫ Spec.map (CommRingCat.ofHom (IsLocalRing.residue R)))
    {Y Y' : AlgebraicSpaces B S hS} {f : Y ⟶ yonedaSpace B S hS T} {i' : Y' ⟶ Y}
    {f' : Y' ⟶ yonedaSpace B S hS T₀} (sq : IsPullback i' f' f (representedSpaceMap B S hS i))
    (hf : IsProperHom f) {E : D B S hS Y} (hE : DbCoh Y E) :
    Perf Y E ↔ Perf Y' ((pull i').obj E) :=
  DCAG.Perfectness.perf_iff_perf_pull_closedFibre e e₀ i hi sq hf hE

/-- **Lemma 5.5**, by the library's tagged theorem. -/
theorem lem_quasi_perfect_morphism {X Y : AlgebraicSpaces B S hS}
    {f : Y ⟶ X} (hX : IsNoetherianSpace X) (hf : IsProperHom f)
    (h : HasGlobalFiniteTorDimension f) : IsQuasiPerfectHom f :=
  DCAG.RelativelyPerfect.isQuasiPerfectHom_of_isProperHom hX hf h

end Section4

section Setup

/-! ### Setup 4.2 -/

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (hqc : IsQuasiCompactSpace B S hS S'.1) (hqs : IsQuasiSeparatedSpace S')
  (hqe : IsQuasiExcellentSpace S') (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : D B S hS (pullback f₁ f₂)) (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E)
  {P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjP : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
  {H : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjH : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj E ⊣ H)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)

include hqc hqs hqe hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ adjP adjH hR₁ hR₂

/-- **Lemma 4.3**, by
`DCAG.SingularityCategory.full_and_faithful_transformSg_iff`. -/
theorem lem_fully_faithfull_left_adjoint_dsg
    {F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    {G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (eF : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ E)
    (eG : G ⋙ (Dqc Y₁).ι ≅ (Dqc Y₂).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (H.obj (P.obj (structureObj Y₂)).obj).obj) (adj : F ⊣ G) :
    IsFullyFaithfulOnDsg (transformOver f₁ f₂ E) ↔ ∀ (A : D B S hS Y₁) (hA : DbCoh Y₁ A),
      (Perf Y₁).trW (adj.unit.app ⟨A, hA.1.2⟩).hom := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  let eG' := eG ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    ((tensor _).flip.mapIso e) _))
  exact (isFullyFaithfulOnDsg_transformOver_iff f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).trans
    (full_and_faithful_transformSg_iff f₁ f₂ hS' hf₁ hf₂ E' hE hE₁ hE₂ adjZ hR₁' hR₂' eF eG' adj)

/-- **Lemma 4.4**, by
`DCAG.SingularityCategory.full_and_faithful_symmTransformSg_iff`. -/
theorem lem_fully_faithfull_right_adjoint_dsg
    {F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    {G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (eF : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ E)
    (eG : G ⋙ (Dqc Y₁).ι ≅ (Dqc Y₂).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (H.obj (P.obj (structureObj Y₂)).obj).obj) (adj : F ⊣ G) :
    IsFullyFaithfulOnDsg (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
        (H.obj (P.obj (structureObj Y₂)).obj).obj) ↔
      ∀ (A : D B S hS Y₂) (hA : DbCoh Y₂ A), (Perf Y₂).trW (adj.counit.app ⟨A, hA.1.2⟩).hom := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  let eG' := eG ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    ((tensor _).flip.mapIso e) _))
  exact (isFullyFaithfulOnDsg_congr (Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight ((tensor _).flip.mapIso e) _))).trans
    ((isFullyFaithfulOnDsg_spanTransform_iff f₁ f₂ hS' hf₁ hf₂
      (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E' hE hE₂ adjZ) hR₁' hR₂').trans
      (full_and_faithful_symmTransformSg_iff f₁ f₂ hS' hf₁ hf₂ E' hE hE₁ hE₂ adjZ hR₁' hR₂' eF eG'
        adj))

/-- **Lemma 4.10**, by
`DCAG.SingularityCategory.full_and_faithful_transformSg_iff_trW_unit_app` and
`…full_and_faithful_symmTransformSg_iff_trW_counit_app`. -/
theorem lem_fully_faithful_iff_cone_of_classical_generator_is_perfect
    {F : (Dqc Y₁).FullSubcategory ⥤ (Dqc Y₂).FullSubcategory}
    {G : (Dqc Y₂).FullSubcategory ⥤ (Dqc Y₁).FullSubcategory}
    (eF : F ⋙ (Dqc Y₂).ι ≅ (Dqc Y₁).ι ⋙ transformOver f₁ f₂ E)
    (eG : G ⋙ (Dqc Y₁).ι ≅ (Dqc Y₂).ι ⋙ spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
      (H.obj (P.obj (structureObj Y₂)).obj).obj) (adj : F ⊣ G)
    {G₁ : D B S hS Y₁} (hG₁ : DbCoh Y₁ G₁)
    (hgen₁ : (ObjectProperty.singleton G₁).triangEnvelope = DbCoh Y₁) {G₂ : D B S hS Y₂}
    (hG₂ : DbCoh Y₂ G₂) (hgen₂ : (ObjectProperty.singleton G₂).triangEnvelope = DbCoh Y₂) :
    (IsFullyFaithfulOnDsg (transformOver f₁ f₂ E) ↔
        (Perf Y₁).trW (adj.unit.app ⟨G₁, hG₁.1.2⟩).hom) ∧
      (IsFullyFaithfulOnDsg (spanTransform (pullback.snd f₁ f₂) (pullback.fst f₁ f₂)
          (H.obj (P.obj (structureObj Y₂)).obj).obj) ↔
        (Perf Y₂).trW (adj.counit.app ⟨G₂, hG₂.1.2⟩).hom) := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  let eG' := eG ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
    ((tensor _).flip.mapIso e) _))
  exact ⟨(isFullyFaithfulOnDsg_transformOver_iff f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂).trans
    (full_and_faithful_transformSg_iff_trW_unit_app f₁ f₂ hS' hf₁ hf₂ E' hE hE₁ hE₂ adjZ hR₁' hR₂'
      eF eG' adj (G₁ := ⟨G₁, hG₁⟩)
      (ObjectProperty.triangEnvelope_singleton_eq_top_of_le _ _ hgen₁.ge)),
    (isFullyFaithfulOnDsg_congr (Functor.isoWhiskerLeft _
      (Functor.isoWhiskerRight ((tensor _).flip.mapIso e) _))).trans
    ((isFullyFaithfulOnDsg_spanTransform_iff f₁ f₂ hS' hf₁ hf₂
      (dbCoh_rightAdjointKernel f₁ f₂ hS' hf₁ hf₂ E' hE hE₂ adjZ) hR₁' hR₂').trans
      (full_and_faithful_symmTransformSg_iff_trW_counit_app f₁ f₂ hS' hf₁ hf₂ E' hE hE₁ hE₂ adjZ
        hR₁' hR₂' eF eG' adj (G₂ := ⟨G₂, hG₂⟩)
        (ObjectProperty.triangEnvelope_singleton_eq_top_of_le _ _ hgen₂.ge)))⟩

/-- **Remark 5.3**, by
`DCAG.SingularityCategory.nonempty_spanTransform_baseChangeKernel_rightAdjointKernel_iso`
and `…isRelPerfOver_baseChangeKernel_localHom`. -/
theorem remark_5_3 {p : Pts S'} (s : EtaleGerm S' p)
    {PT : D B S hS (pullback f₂ s.localHom) ⥤
      (Dqc (pullback (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))).FullSubcategory}
    (adjPT : (Dqc _).ι ⋙ push (pullback.snd (pullback.snd f₁ s.localHom)
      (pullback.snd f₂ s.localHom)) ⊣ PT)
    {HT : D B S hS (pullback (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)) ⥤
      (Dqc (pullback (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))).FullSubcategory}
    (adjHT : (Dqc _).ι ⋙ (tensor _).flip.obj (DCAG.IntegralTransform.baseChangeKernel f₁ f₂
      s.localHom E) ⊣ HT) :
    (IsQuasiExcellentScheme ((BigFppfOver.toScheme B S hS).obj s.U) ∧
        IsQuasiExcellent (((BigFppfOver.toScheme B S hS).obj s.U).presheaf.stalk s.point)) ∧
      (IsRelPerfOverFst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ s.localHom E) ∧
        IsRelPerfOverSnd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ s.localHom E)) ∧
      (IsRelPerfOverFst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ s.localHom
            (H.obj (P.obj (structureObj Y₂)).obj).obj) ∧
        IsRelPerfOverSnd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom)
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ s.localHom
            (H.obj (P.obj (structureObj Y₂)).obj).obj)) ∧
      DCAG.AlgebraicSpace.IsQuasiAffineHom s.localHom ∧
      Nonempty (spanTransform
          (pullback.snd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
          (pullback.fst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
          (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ s.localHom
            (H.obj (P.obj (structureObj Y₂)).obj).obj) ≅
        spanTransform (pullback.snd (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
          (pullback.fst (pullback.snd f₁ s.localHom) (pullback.snd f₂ s.localHom))
          (HT.obj (PT.obj (structureObj (pullback f₂ s.localHom))).obj).obj) := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  have hT := s.isNoetherianSpace_localSpace hS'
  have hWT := isNoetherianSpace_of_isProperHom _
    (isNoetherianSpace_of_isProperHom _ hT (isProperHom_snd hf₁))
    (isProperHom_fst (f₁ := pullback.snd f₁ s.localHom) (f₂ := pullback.snd f₂ s.localHom)
      (isProperHom_snd hf₂))
  let adjZT := coheratorAdj _ hWT.1 hWT.2.1
  let eT := (Dqc _).ι.mapIso (rightAdjointObjIso (pullback.snd f₁ s.localHom)
    (pullback.snd f₂ s.localHom) hT (isProperHom_snd hf₁) (isProperHom_snd hf₂) adjPT adjZT
    ((pullQc (cubeMap f₁ f₂ s.localHom)).obj E') adjHT)
  obtain ⟨i⟩ := nonempty_spanTransform_baseChangeKernel_rightAdjointKernel_iso f₁ f₂ hS' hf₁ hfl₁
    hf₂ s E' hE.2 hE₂ adjZ adjZT
  exact ⟨s.isQuasiExcellentScheme_and_isQuasiExcellent_stalk hqe,
    isRelPerfOver_baseChangeKernel_localHom f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ s hE₁ hE₂,
    isRelPerfOver_baseChangeKernel_localHom f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ s hR₁ hR₂,
    s.isQuasiAffineHom_localHom hS'.2.1,
    ⟨Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight ((tensor _).flip.mapIso
        ((pull (cubeMap f₁ f₂ s.localHom)).mapIso e)) _) ≪≫ i ≪≫
      (Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight ((tensor _).flip.mapIso eT) _)).symm⟩⟩

/-- **Lemma 5.6**, by
`DCAG.SingularityCategory.forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus` and
`…forall_germ_isEquivalence_iff_mem_equivalenceLocus`. -/
theorem lem_singular_FM_locus_independence (p : Pts S') :
    ((∀ s : EtaleGerm S' p, IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁
      f₂ s.localHom E)) ↔
        ∃ s : EtaleGerm S' p, IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁
          f₂ s.localHom E)) ∧
      ((∀ s : EtaleGerm S' p, IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁
        f₂ s.localHom E)) ↔
        ∃ s : EtaleGerm S' p, IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁
          f₂ s.localHom E)) := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  have h₁ := forall_germ_full_and_faithful_iff_mem_fullyFaithfulLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E'
    hE hE₁ hE₂ adjZ hR₁' hR₂' hqe p
  have h₂ := forall_germ_isEquivalence_iff_mem_equivalenceLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E' hE
    hE₁ hE₂ adjZ hR₁' hR₂' hqe p
  have a₁ (s : EtaleGerm S' p) : IsFullyFaithfulOnDsg
    (DCAG.IntegralTransform.fibreTransform f₁ f₂ s.localHom E) ↔
      (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Full ∧
        (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).Faithful :=
    isFullyFaithfulOnDsg_fibreTransform_iff f₁ f₂ s.localHom hS'
      (s.isNoetherianSpace_localSpace hS') (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂
      hE hE₁ hE₂
  have a₂ (s : EtaleGerm S' p) : IsEquivalenceOnDsg
    (DCAG.IntegralTransform.fibreTransform f₁ f₂ s.localHom E) ↔
      (germTransformSg f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ s).IsEquivalence :=
    isEquivalenceOnDsg_fibreTransform_iff f₁ f₂ s.localHom hS'
      (s.isNoetherianSpace_localSpace hS') (s.isQuasiAffineHom_localHom hS'.2.1) hf₁ hfl₁ hf₂ hfl₂
      hE hE₁ hE₂
  exact ⟨(forall_congr' a₁).trans h₁, (forall_congr' a₂).trans h₂⟩

/-- **Theorem 6.1**, by
`DCAG.SingularityCategory.isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace` and
`…isOpen_equivalenceLocus_of_isQuasiExcellentSpace`. -/
theorem thm_openness_singular_fm :
    IsOpen (fullyFaithfulLocus f₁ f₂ E) ∧ IsOpen (equivalenceLocus f₁ f₂ E) := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  exact ⟨isOpen_fullyFaithfulLocus_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁
      hE₂ adjZ hR₁' hR₂' hqe,
    isOpen_equivalenceLocus_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂ adjZ
      hR₁' hR₂' hqe⟩

/-- **Theorem 1.5**, by the statement `thm_openness_singular_fm` of the body of the paper. -/
theorem introthm_openness_singular_fm :
    IsOpen (fullyFaithfulLocus f₁ f₂ E) ∧ IsOpen (equivalenceLocus f₁ f₂ E) :=
  thm_openness_singular_fm hqc hqs hqe f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjP adjH hR₁ hR₂

/-- **Proposition 6.2**, by
`DCAG.SingularityCategory.tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace` and
`…tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace`. -/
theorem prop_germwise_criteria :
    [IsFullyFaithfulOnDsg (transformOver f₁ f₂ E),
        ∀ p : Pts S', p ∈ fullyFaithfulLocus f₁ f₂ E,
        ∀ p : Pts S', IsClosedPt p → p ∈ fullyFaithfulLocus f₁ f₂ E].TFAE ∧
      [IsEquivalenceOnDsg (transformOver f₁ f₂ E),
        ∀ p : Pts S', p ∈ equivalenceLocus f₁ f₂ E,
        ∀ p : Pts S', IsClosedPt p → p ∈ equivalenceLocus f₁ f₂ E].TFAE := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  rw [isFullyFaithfulOnDsg_transformOver_iff f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂,
    isEquivalenceOnDsg_transformOver_iff f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂]
  exact ⟨tfae_full_and_faithful_transformSg_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E'
      hE hE₁ hE₂ adjZ hR₁' hR₂' hqe,
    tfae_isEquivalence_transformSg_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁
      hE₂ adjZ hR₁' hR₂' hqe⟩

/-- **Proposition 1.6**, by the statement `prop_germwise_criteria` of the body of the paper. -/
theorem introprop_germwise_criteria :
    [IsFullyFaithfulOnDsg (transformOver f₁ f₂ E),
        ∀ p : Pts S', p ∈ fullyFaithfulLocus f₁ f₂ E,
        ∀ p : Pts S', IsClosedPt p → p ∈ fullyFaithfulLocus f₁ f₂ E].TFAE ∧
      [IsEquivalenceOnDsg (transformOver f₁ f₂ E),
        ∀ p : Pts S', p ∈ equivalenceLocus f₁ f₂ E,
        ∀ p : Pts S', IsClosedPt p → p ∈ equivalenceLocus f₁ f₂ E].TFAE :=
  prop_germwise_criteria hqc hqs hqe f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjP adjH hR₁ hR₂

/-- **Proposition 6.4**, by
`DCAG.SingularityCategory.preimage_fullyFaithfulLocus_eq` and
`…preimage_equivalenceLocus_eq`. -/
theorem prop_base_change {T : AlgebraicSpaces B S hS}
    (hT : IsNoetherianSpace T) (t : T ⟶ S') (ht : IsEtale B S hS t.hom) :
    ptsMap t ⁻¹' fullyFaithfulLocus f₁ f₂ E = fullyFaithfulLocus (pullback.snd f₁ t)
        (pullback.snd f₂ t) (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t E) ∧
      ptsMap t ⁻¹' equivalenceLocus f₁ f₂ E = equivalenceLocus (pullback.snd f₁ t)
        (pullback.snd f₂ t) (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t E) := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  exact ⟨preimage_fullyFaithfulLocus_eq f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂ adjZ hR₁'
      hR₂' ht hqe,
    preimage_equivalenceLocus_eq f₁ f₂ t hS' hT hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂ adjZ hR₁' hR₂' ht
      hqe⟩

/-- **Proposition 1.8**, by the statement `prop_base_change` of the body of the paper. -/
theorem introprop_base_change {T : AlgebraicSpaces B S hS}
    (hT : IsNoetherianSpace T) (t : T ⟶ S') (ht : IsEtale B S hS t.hom) :
    ptsMap t ⁻¹' fullyFaithfulLocus f₁ f₂ E = fullyFaithfulLocus (pullback.snd f₁ t)
        (pullback.snd f₂ t) (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t E) ∧
      ptsMap t ⁻¹' equivalenceLocus f₁ f₂ E = equivalenceLocus (pullback.snd f₁ t)
        (pullback.snd f₂ t) (DCAG.IntegralTransform.baseChangeKernel f₁ f₂ t E) :=
  prop_base_change hqc hqs hqe f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjP adjH hR₁ hR₂ hT t ht

end Setup

section Field

/-! ### Setup 4.2 over a field -/

variable {k : Type u} [Field k]
  (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S) {Y₁ Y₂ : AlgebraicSpaces B S hS}
  (f₁ : Y₁ ⟶ DCAG.AlgebraicSpace.fieldSpace hS hk σ)
  (f₂ : Y₂ ⟶ DCAG.AlgebraicSpace.fieldSpace hS hk σ)
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : D B S hS (pullback f₁ f₂)) (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E)
  {P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjP : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
  {H : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjH : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj E ⊣ H)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)

include hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ adjP adjH hR₁ hR₂

/-- **Corollary 6.3**, by
`DCAG.SingularityCategory.tfae_full_and_faithful_transformSg_extension` and
`…tfae_isEquivalence_transformSg_extension`. -/
theorem cor_criteria :
    [IsFullyFaithfulOnDsg (transformOver f₁ f₂ E),
        ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
          IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E),
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
          (_ : Algebra.IsSeparable k L),
          IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E)].TFAE ∧
      [IsEquivalenceOnDsg (transformOver f₁ f₂ E),
        ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
          IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E),
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
          (_ : Algebra.IsSeparable k L),
          IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E)].TFAE := by
  have hS' := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  have hT (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] :
      IsNoetherianSpace (extensionSpace (hS := hS) hk σ L) := isNoetherianSpace_fieldSpace
  have h₁ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] :=
    isFullyFaithfulOnDsg_fibreTransform_iff f₁ f₂ (DCAG.AlgebraicSpace.extensionHom hk σ L)
      hS' (hT L)
      (isQuasiAffineHom_extensionHom hk σ L) hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂
  have h₂ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] :=
    isEquivalenceOnDsg_fibreTransform_iff f₁ f₂ (DCAG.AlgebraicSpace.extensionHom hk σ L)
      hS' (hT L)
      (isQuasiAffineHom_extensionHom hk σ L) hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂
  simp only [h₁, h₂, isFullyFaithfulOnDsg_transformOver_iff f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂,
    isEquivalenceOnDsg_transformOver_iff f₁ f₂ hS' hf₁ hf₂ hE hE₁ hE₂]
  exact ⟨tfae_full_and_faithful_transformSg_extension hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂
      adjZ hR₁' hR₂',
    tfae_isEquivalence_transformSg_extension hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂ adjZ hR₁'
      hR₂'⟩

/-- **Corollary 1.7**, by the statement `cor_criteria` of the body of the paper. -/
theorem introcor_criteria :
    [IsFullyFaithfulOnDsg (transformOver f₁ f₂ E),
        ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
          IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E),
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
          (_ : Algebra.IsSeparable k L),
          IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E)].TFAE ∧
      [IsEquivalenceOnDsg (transformOver f₁ f₂ E),
        ∀ (L : Type u) [Field L] [Algebra k L] [Module.Finite k L] [Algebra.IsSeparable k L],
          IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E),
        ∃ (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L)
          (_ : Algebra.IsSeparable k L),
          IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂
            (DCAG.AlgebraicSpace.extensionHom hk σ L) E)].TFAE :=
  cor_criteria hk σ f₁ f₂ hf₁ hfl₁ hf₂ hfl₂ E hE hE₁ hE₂ adjP adjH hR₁ hR₂

end Field

section FieldExtensions

open DCAG.Examples
open DCAG.Curves.InseparableGenus (isRegular_negPlaneCubicCurve
  not_isRegular_of_isPullback_negPlaneCubicCurve)

/-- **Example 1.3**, by
`DCAG.Examples.forall_isZero_dsg_negPlaneCubic_and_not` for the plane cubic
`y²z + x³ - tz³ = 0` over `𝔽₃(t)`. -/
theorem ex_kollar :
    ∃ (p : ℕ) (_ : Fact p.Prime) (k : Type u) (_ : Field k) (_ : CharP k p) (C : Scheme.{u})
      (c : C ⟶ Spec (.of k)) (_ : IsProper c) (L : Type u) (_ : Field L) (_ : Algebra k L)
      (_ : Module.Finite k L),
      (IsProjectiveMorphism c ∧ IsIntegral C ∧ topologicalKrullDim C = 1 ∧
        AlgebraicGeometry.IsRegular C) ∧
      (IsPurelyInseparable k L ∧ ¬ AlgebraicGeometry.IsRegular
        (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k L))))) ∧
      ∀ {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
        (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S),
        (∀ A : Dsg (yonedaSpace B S hS (overFieldObject hS hk σ c)), IsZero A) ∧
          ¬ ∀ A : Dsg (pullback (overFieldHom hS hk σ c)
            (DCAG.AlgebraicSpace.extensionHom hk σ L)), IsZero A := by
  obtain ⟨L, _, _, hfin, hL, b, hb⟩ :=
    exists_isPurelyInseparable_pow_three_eq RatFuncThree.{u} RatFuncThree.t
  have ht := RatFuncThree.pow_three_ne_t.{u}
  have h := isIntegral_and_topologicalKrullDim_negPlaneCubicCurve ht
  exact ⟨3, inferInstance, RatFuncThree, inferInstance, inferInstance, _,
    negPlaneCubicHom RatFuncThree.t, inferInstance, L, inferInstance, inferInstance, hfin,
    ⟨isProjectiveMorphism_negPlaneCubicHom _ _, h.1, h.2, isRegular_negPlaneCubicCurve _ _ ht⟩,
    ⟨hL, not_isRegular_of_isPullback_negPlaneCubicCurve _ _ hb (IsPullback.of_hasPullback _ _)⟩,
    fun hS hk σ ↦ have h := forall_isZero_dsg_negPlaneCubic_and_not (hS := hS) hk σ ht hb
      ⟨h.1.2, h.2.2⟩⟩

/-- **Remark 5.4**, by `isEquivalence_transformSg_iff_of_isZero` and
`isEquivalence_fibreTransformSg_iff_of_isZero` in `DCAG.SingularityCategory`, for the plane
cubic `y²z + x³ - tz³ = 0` over `𝔽₃(t)`. -/
theorem rmk_kollar_curve :
    ∃ (k : Type u) (_ : Field k) (X : Scheme.{u}) (c : X ⟶ Spec (.of k)) (_ : IsProper c)
      (L : Type u) (_ : Field L) (_ : Algebra k L) (_ : Module.Finite k L),
      IsProjectiveMorphism c ∧ AlgebraicGeometry.IsRegular X ∧
      ¬ AlgebraicGeometry.IsRegular
        (pullback c (Spec.map (CommRingCat.ofHom (algebraMap k L)))) ∧
      ∀ {B : BigFppfSite.{u}} {S : Scheme.{u}} (hS : B.Contains S)
        (hk : B.Contains (Spec (.of k))) (σ : Spec (.of k) ⟶ S),
        let f := overFieldHom hS hk σ c
        let g := DCAG.AlgebraicSpace.extensionHom hk σ L
        (∀ A : Dsg (yonedaSpace B S hS (overFieldObject hS hk σ c)), IsZero A) ∧
          (¬ ∀ A : Dsg (pullback f g), IsZero A) ∧
          ∀ E : D B S hS (pullback f f), IsZero E →
            IsEquivalenceOnDsg (transformOver f f E) ∧
              ∃ G : Dsg (pullback f g) ⥤ Dsg (pullback f g),
                IsInducedOnDsg (DCAG.IntegralTransform.fibreTransform f f g E) G ∧
                  ¬ G.IsEquivalence := by
  obtain ⟨L, _, _, hfin, hL, b, hb⟩ :=
    exists_isPurelyInseparable_pow_three_eq RatFuncThree.{u} RatFuncThree.t
  have ht := RatFuncThree.pow_three_ne_t.{u}
  refine ⟨RatFuncThree, inferInstance, _, negPlaneCubicHom RatFuncThree.t, inferInstance, L,
    inferInstance, inferInstance, hfin, isProjectiveMorphism_negPlaneCubicHom _ _,
    isRegular_negPlaneCubicCurve _ _ ht,
    not_isRegular_of_isPullback_negPlaneCubicCurve _ _ hb (IsPullback.of_hasPullback _ _), ?_⟩
  intro B S hS hk σ f g
  have h := forall_isZero_dsg_negPlaneCubic_and_not (hS := hS) hk σ ht hb
  refine ⟨h.1.2, h.2.2, fun E hE ↦ ?_⟩
  have hT := isNoetherianSpace_fieldSpace (hS := hS) (hk := hk) (σ := σ)
  have hf : IsProperHom f := isProperHom_overFieldHom hk σ _
  have hfl : IsFlatHom f := isFlatHom_overFieldHom hk σ _
  have hL' := isNoetherianSpace_of_isProperHom g hT
    (isProperHom_overFieldHom hk σ (Spec.map (CommRingCat.ofHom (algebraMap RatFuncThree.{u} L))))
  have hg : DCAG.AlgebraicSpace.IsQuasiAffineHom g := isQuasiAffineHom_overFieldHom_specMap
    hk σ L
  have hD := DbCoh_of_isZero hE
  have h₁ : IsRelPerfOverFst f f E := isRelativelyPerfect_of_isZero _ hE
  have h₂ : IsRelPerfOverSnd f f E := isRelativelyPerfect_of_isZero _ hE
  exact ⟨(isEquivalenceOnDsg_transformOver_iff f f hT hf hf hD h₁ h₂).2
      ((isEquivalence_transformSg_iff_of_isZero f f hT hf hf hD h₁ h₂ hE).2 ⟨h.1.1, h.1.1⟩),
    fibreTransformSg f f g hT hL' hg hf hfl hf hfl hD h₁ h₂,
    isInducedOnDsg_fibreTransformSg f f g hT hL' hg hf hfl hf hfl hD h₁ h₂,
    fun e ↦ h.2.1 ((isEquivalence_fibreTransformSg_iff_of_isZero f f hT hf hf hD h₁ h₂ g hL' hg hfl
      hfl hE).1 e).1⟩

end FieldExtensions

section ProjectiveBundle

open DCAG.Examples

/-- **Example 1.2**, by the results of
`FourierMukaiTheory/Examples/ProjectiveBundleZeroKernel.lean` on the fibres of the projective
bundle. -/
theorem example_1_2 (T : BigFppfOver B S hS)
    [AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj T)]
    (hT : ¬ AlgebraicGeometry.IsRegular ((BigFppfOver.toScheme B S hS).obj T))
    (ℰ : ((BigFppfOver.toScheme B S hS).obj T).Modules)
    [SheafOfModules.IsFiniteLocallyFree.{u, u, u} ℰ] (hℰ : ∀ y, ℰ.fiberRank y ≠ 0)
    (E : D B S hS (pullback (projectiveBundleHom T ℰ) (projectiveBundleHom T ℰ)))
    (hE : IsZero E) :
    let f := projectiveBundleHom T ℰ
    ¬ IsRegularSpace (yonedaSpace B S hS (projectiveBundleObject T ℰ)) ∧
      (∃ G : Dsg (yonedaSpace B S hS (projectiveBundleObject T ℰ)) ⥤
          Dsg (yonedaSpace B S hS (projectiveBundleObject T ℰ)),
        IsInducedOnDsg (transformOver f f E) G ∧ ¬ G.IsEquivalence) ∧
      ∀ y : (BigFppfOver.toScheme B S hS).obj T,
        IsRegularSpace (pullback f (DCAG.AlgebraicSpace.residueFieldHom T y)) ∧
          (∀ A : Dsg (pullback f (DCAG.AlgebraicSpace.residueFieldHom T y)), IsZero A) ∧
          IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f f
            (DCAG.AlgebraicSpace.residueFieldHom T y) E) := by
  intro f
  have hN : IsNoetherianSpace (yonedaSpace B S hS T) :=
    isNoetherian_yoneda_of_isNoetherian T
  have hf : IsProperHom f := isProperHom_projectiveBundleHom T ℰ
  have hfl : IsFlatHom f := isFlatHom_projectiveBundleHom T ℰ hℰ
  have hD := DbCoh_of_isZero hE
  have h₁ : IsRelPerfOverFst f f E := isRelativelyPerfect_of_isZero _ hE
  have h₂ : IsRelPerfOverSnd f f E := isRelativelyPerfect_of_isZero _ hE
  have hP := not_isRegularSpace_projectiveBundleObject T ℰ hℰ hT
  refine ⟨hP, ⟨transformSg f f hN hf hf hD h₁ h₂,
      isInducedOnDsg_transformSg f f hN hf hf hD h₁ h₂,
    fun e ↦ hP ((isEquivalence_transformSg_iff_of_isZero f f hN hf hf hD h₁ h₂ hE).1 e).1⟩,
    fun y ↦ ?_⟩
  have hreg := isRegularSpace_pullback_projectiveBundleHom T ℰ hℰ y
  have hy := isNoetherianSpace_residueFieldObject (hS := hS) y
  have ha := isQuasiAffineHom_residueFieldHom T hN y
  exact ⟨hreg, (isRegularSpace_iff_forall_isZero_dsg
      (isNoetherianSpace_of_isProperHom _ hy (isProperHom_snd hf))).1 hreg,
    (isEquivalenceOnDsg_fibreTransform_iff f f (DCAG.AlgebraicSpace.residueFieldHom T y) hN
      hy ha hf hfl hf hfl hD h₁
      h₂).2 ((isEquivalence_fibreTransformSg_iff_of_isZero f f hN hf hf hD h₁ h₂ _ hy ha hfl hfl
        hE).2 ⟨hreg, hreg⟩)⟩

end ProjectiveBundle

section DiagonalIdeal

/-! ### Section 7: examples -/

variable {S' Y Y₁ Y₂ W : AlgebraicSpaces B S hS}

/-- **Example 7.1**, by `DCAG.SingularityCategory.perf_of_isSmoothHom`. -/
theorem ex_kernels_for_smooth (hS' : IsNoetherianSpace S') (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
    (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂) (hs₁ : IsSmoothHom f₁) (hs₂ : IsSmoothHom f₂)
    (E : D B S hS (pullback f₁ f₂)) (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E)
    (hE₂ : IsRelPerfOverSnd f₁ f₂ E) : Perf _ E :=
  perf_of_isSmoothHom f₁ f₂ hS' hf₁ hf₂ hs₁ hs₂ hE hE₁

/-- **Example 7.2**, by `DCAG.SingularityCategory.isRelPerfOver_of_perf` and
`…perf_properRightAdjointKernel`. -/
theorem ex_perfect_kernels (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsQuasiSeparatedSpace S') (hqe : IsQuasiExcellentSpace S')
    (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S') (hf₁ : IsProperHom f₁) (hf₂ : IsProperHom f₂)
    (hg₁ : IsGorensteinHom f₁) (hg₂ : IsGorensteinHom f₂) (Q : D B S hS (pullback f₁ f₂))
    (hQ : Perf _ Q) :
    IsFlatHom f₁ ∧ IsFlatHom f₂ ∧ DbCoh _ Q ∧ IsRelPerfOverFst f₁ f₂ Q ∧ IsRelPerfOverSnd f₁ f₂ Q ∧
      ∀ (P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory)
        (_ : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
        (H : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory)
        (_ : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj Q ⊣ H),
        Perf _ (H.obj (P.obj (structureObj Y₂)).obj).obj ∧
          IsRelPerfOverFst f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj ∧
          IsRelPerfOverSnd f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  have hQ' := Perfectness.perf_le_dbCoh hW.1 _ hQ
  have h := isRelPerfOver_of_perf f₁ f₂ hS' hf₁ hf₂ hg₁ hg₂ hQ
  refine ⟨isFlatHom_of_isGorensteinHom f₁ hg₁, isFlatHom_of_isGorensteinHom f₂ hg₂, hQ', h.1, h.2,
    fun P adjP H adjH ↦ ?_⟩
  let Q' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨Q, hQ'.1.2⟩
  have hR := (Perf _).prop_of_iso
    ((Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ Q' adjH)).symm
    (perf_properRightAdjointKernel f₁ f₂ hS' hf₁ hf₂ hg₁ adjZ Q' hQ)
  exact ⟨hR, isRelPerfOver_of_perf f₁ f₂ hS' hf₁ hf₂ hg₁ hg₂ hR⟩

/-- **Proposition 7.3**, by `DCAG.SingularityCategory.isRelPerfOver_graphKernel`,
`…isRelPerfOver_properRightAdjointKernel_graphKernel`, `…nonempty_transformOver_graphKernel_iso`,
`…isOpen_fullyFaithfulLocus_graphKernel` and `…isOpen_equivalenceLocus_graphKernel`. -/
theorem prop_compare_dsg_for_smooth (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsQuasiSeparatedSpace S') (hqe : IsQuasiExcellentSpace S')
    (f : Y ⟶ S') (g : W ⟶ Y) (hf : IsProperHom f) (hfl : IsFlatHom f) (hg : IsProperHom g)
    (hgor : IsGorensteinHom g) (K : D B S hS (pullback (g ≫ f) f))
    (hK : K = (push (pullback.lift (𝟙 W) g (Category.id_comp _))).obj (structureObj W)) :
    (IsProperHom (g ≫ f) ∧ IsFlatHom (g ≫ f) ∧ DbCoh _ K ∧ IsRelPerfOverFst (g ≫ f) f K ∧
      IsRelPerfOverSnd (g ≫ f) f K ∧
      ∀ (P : D B S hS Y ⥤ (Dqc (pullback (g ≫ f) f)).FullSubcategory)
        (_ : (Dqc (pullback (g ≫ f) f)).ι ⋙ push (pullback.snd (g ≫ f) f) ⊣ P)
        (H : D B S hS (pullback (g ≫ f) f) ⥤ (Dqc (pullback (g ≫ f) f)).FullSubcategory)
        (_ : (Dqc (pullback (g ≫ f) f)).ι ⋙ (tensor (pullback (g ≫ f) f)).flip.obj K ⊣ H),
        IsRelPerfOverFst (g ≫ f) f (H.obj (P.obj (structureObj Y)).obj).obj ∧
          IsRelPerfOverSnd (g ≫ f) f (H.obj (P.obj (structureObj Y)).obj).obj) ∧
      Nonempty ((Dqc W).ι ⋙ transformOver (g ≫ f) f K ≅ (Dqc W).ι ⋙ push g) ∧
      IsOpen (fullyFaithfulLocus (g ≫ f) f K) ∧ IsOpen (equivalenceLocus (g ≫ f) f K) := by
  subst hK
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hgf := isProperHom_comp f g hf hg
  have hP := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom _ hS' hgf)
    (isProperHom_fst (f₁ := g ≫ f) hf)
  let adjZ := coheratorAdj _ hP.1 hP.2.1
  have h := isRelPerfOver_graphKernel f g hS' hf hg hgor
  refine ⟨⟨hgf, isFlatHom_comp f g hfl (isFlatHom_of_isGorensteinHom g hgor), h.1, h.2.1, h.2.2,
    fun P adjP H adjH ↦ ?_⟩, nonempty_transformOver_graphKernel_iso f g hf,
    isOpen_fullyFaithfulLocus_graphKernel f g hS' hf hfl hg hgor hqe h.1 h.2.1 h.2.2,
    isOpen_equivalenceLocus_graphKernel f g hS' hf hfl hg hgor hqe h.1 h.2.1 h.2.2⟩
  let e := ((Dqc _).ι.mapIso (rightAdjointObjIso (g ≫ f) f hS' hgf hf adjP adjZ
    (graphKernelQc f g hS' hf hg hgor) adjH)).symm
  have hR := isRelPerfOver_properRightAdjointKernel_graphKernel f g hS' hf hg hgor adjZ
  exact ⟨isRelativelyPerfect_of_iso e hR.1, isRelativelyPerfect_of_iso e hR.2⟩

/-- **Lemma 7.4**, by
`DCAG.SingularityCategory.exists_distinguished_counit_idealSheaf` and
`…isZero_transformOver_idealSheaf_pull`. -/
theorem lem_diagonal_ideal_kills_pullbacks (hS' : IsNoetherianSpace S') (f : Y ⟶ S')
    (hf : IsProperHom f) (hfl : IsFlatHom f) :
    (∀ A : D B S hS Y, Dqc Y A →
      ∃ (a : (transformOver f f (idealSheaf f)).obj A ⟶ (pull f).obj ((push f).obj A))
        (b : A ⟶ ((transformOver f f (idealSheaf f)).obj A)⟦(1 : ℤ)⟧),
        Pretriangulated.Triangle.mk a ((pullPushAdj f).counit.app A) b ∈
          Pretriangulated.distinguishedTriangles) ∧
      (IsIso (structureUnit f) → ∀ A : D B S hS S', Dqc S' A →
        IsZero ((transformOver f f (idealSheaf f)).obj ((pull f).obj A))) :=
  ⟨fun _ hA ↦ exists_distinguished_counit_idealSheaf f hf hfl hA,
    fun hu _ hA ↦ isZero_transformOver_idealSheaf_pull f hf hfl hu hA⟩

/-- **Proposition 1.9**, by
`DCAG.SingularityCategory.isEquivalence_transformSg_idealSheaf`. -/
theorem prop_ideal_sheaf_diagonal (hS' : IsNoetherianSpace S') (hreg : IsRegularSpace S')
    (f : Y ⟶ S') (hf : IsProperHom f) (hfl : IsFlatHom f) :
    IsEquivalenceOnDsg (transformOver f f (idealSheaf f)) := by
  have hI := dbCoh_idealSheaf f hS' hf
  have hrel := isRelativelyPerfect_fst_snd_idealSheaf f hf hfl
  exact (isEquivalenceOnDsg_transformOver_iff f f hS' hf hf hI hrel.1 hrel.2).2
    (isEquivalence_transformSg_idealSheaf f hS' hf hI hrel.1 hrel.2 hfl hreg)

/-- **Proposition 7.5**, by
`DCAG.SingularityCategory.isRelPerfOver_properRightAdjointKernel_idealSheaf`,
`…fullyFaithfulLocus_idealSheaf` and `…equivalenceLocus_idealSheaf`. -/
theorem prop_explicit_loci_diagonal (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsQuasiSeparatedSpace S') (hqe : IsQuasiExcellentSpace S')
    (f : Y ⟶ S') (hf : IsProperHom f) (hg : IsGorensteinHom f) (hu : IsIso (structureUnit f)) :
    (IsFlatHom f ∧ DbCoh _ (idealSheaf f) ∧ IsRelPerfOverFst f f (idealSheaf f) ∧
      IsRelPerfOverSnd f f (idealSheaf f) ∧
      ∀ (P : D B S hS Y ⥤ (Dqc (pullback f f)).FullSubcategory)
        (_ : (Dqc (pullback f f)).ι ⋙ push (pullback.snd f f) ⊣ P)
        (H : D B S hS (pullback f f) ⥤ (Dqc (pullback f f)).FullSubcategory)
        (_ : (Dqc (pullback f f)).ι ⋙ (tensor (pullback f f)).flip.obj (idealSheaf f) ⊣ H),
        IsRelPerfOverFst f f (H.obj (P.obj (structureObj Y)).obj).obj ∧
          IsRelPerfOverSnd f f (H.obj (P.obj (structureObj Y)).obj).obj) ∧
      fullyFaithfulLocus f f (idealSheaf f) = DCAG.AlgebraicSpace.regularLocus S' ∧
      equivalenceLocus f f (idealSheaf f) = DCAG.AlgebraicSpace.regularLocus S' := by
  have hS' := hqe.isNoetherianSpace hqc hqs
  have hfl := isFlatHom_of_isGorensteinHom f hg
  have hP := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f hS' hf)
    (isProperHom_fst (f₁ := f) hf)
  let adjZ := coheratorAdj _ hP.1 hP.2.1
  have hI := dbCoh_idealSheaf f hS' hf
  have hrel := isRelativelyPerfect_fst_snd_idealSheaf f hf hfl
  refine ⟨⟨hfl, hI, hrel.1, hrel.2, fun P adjP H adjH ↦ ?_⟩,
    fullyFaithfulLocus_idealSheaf f hS' hf hfl hI hrel.1 hrel.2 hu,
    equivalenceLocus_idealSheaf f hS' hf hfl hI hrel.1 hrel.2 hu⟩
  let e := ((Dqc _).ι.mapIso (rightAdjointObjIso f f hS' hf hf adjP adjZ ⟨idealSheaf f, hI.1.2⟩
    adjH)).symm
  have hR := isRelPerfOver_properRightAdjointKernel_idealSheaf f hS' hf adjZ hg hI.1.2
  exact ⟨isRelativelyPerfect_of_iso e hR.1, isRelativelyPerfect_of_iso e hR.2⟩

/-- **Proposition 1.10**, by the statement `prop_explicit_loci_diagonal` of the body. -/
theorem introprop_explicit_loci_diagonal (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsQuasiSeparatedSpace S') (hqe : IsQuasiExcellentSpace S')
    (f : Y ⟶ S') (hf : IsProperHom f) (hg : IsGorensteinHom f) (hu : IsIso (structureUnit f)) :
    fullyFaithfulLocus f f (idealSheaf f) = DCAG.AlgebraicSpace.regularLocus S' ∧
      equivalenceLocus f f (idealSheaf f) = DCAG.AlgebraicSpace.regularLocus S' :=
  (prop_explicit_loci_diagonal hqc hqs hqe f hf hg hu).2

/-- **Corollary 1.11**, by
`DCAG.SingularityCategory.isRegularSpace_iff_exists_isEquivalence_transformSg_idealSheaf`.
-/
theorem cor_autoequivalence_detects_regularity (hqc : IsQuasiCompactSpace B S hS S'.1)
    (hqs : IsQuasiSeparatedSpace S') (hqe : IsQuasiExcellentSpace S') :
    IsRegularSpace S' ↔ ∃ (Y : AlgebraicSpaces B S hS) (f : Y ⟶ S'),
      IsProperHom f ∧ IsGorensteinHom f ∧ IsIso (structureUnit f) ∧
        IsEquivalenceOnDsg (transformOver f f (idealSheaf f)) := by
  refine (isRegularSpace_iff_exists_isEquivalence_transformSg_idealSheaf hqc hqs hqe).trans
    (exists₂_congr fun Y f ↦ ⟨?_, ?_⟩)
  · rintro ⟨hf, hg, hu, h⟩
    exact ⟨hf, hg, hu, (isEquivalenceOnDsg_transformOver_iff f f _ hf hf _ _ _).2 h⟩
  · rintro ⟨hf, hg, hu, h⟩
    exact ⟨hf, hg, hu, (isEquivalenceOnDsg_transformOver_iff f f _ hf hf _ _ _).1 h⟩

end DiagonalIdeal

section Families

/-! ### Section 8: arithmetic families -/

/-- **Lemma 8.1**, by
`DCAG.AlgebraicSpace.EtaleGerm.isRegularSpace_pullback_localHom_iff`,
`DCAG.AlgebraicSpace.setOf_isRegularSpace_pullback_localHom_eq` and
`DCAG.AlgebraicSpace.isOpen_compl_image_compl_regularLocus`. -/
theorem lem_germ_regular_locus {S' Y : AlgebraicSpaces B S hS} (hS' : IsNoetherianSpace S')
    (f : Y ⟶ S') (hf : IsProperHom f) :
    (∀ (p : Pts S') (s : EtaleGerm S' p), IsRegularSpace (pullback f s.localHom) ↔
        ∀ y : Pts Y, ptsMap f y = p → y ∈ DCAG.AlgebraicSpace.regularLocus Y) ∧
      (IsOpen (DCAG.AlgebraicSpace.regularLocus Y) →
        {p | ∃ s : EtaleGerm S' p, IsRegularSpace (pullback f s.localHom)} =
            (ptsMap f '' (DCAG.AlgebraicSpace.regularLocus Y)ᶜ)ᶜ ∧
          {p | ∀ s : EtaleGerm S' p, IsRegularSpace (pullback f s.localHom)} =
            (ptsMap f '' (DCAG.AlgebraicSpace.regularLocus Y)ᶜ)ᶜ ∧
          IsOpen (ptsMap f '' (DCAG.AlgebraicSpace.regularLocus Y)ᶜ)ᶜ) :=
  ⟨fun _ s ↦ s.isRegularSpace_pullback_localHom_iff hS' hf, fun h ↦
    ⟨(setOf_isRegularSpace_pullback_localHom_eq hS' hf).1,
      (setOf_isRegularSpace_pullback_localHom_eq hS' hf).2,
      isOpen_compl_image_compl_regularLocus hf h⟩⟩

section Setup

variable {S' Y₁ Y₂ : AlgebraicSpaces B S hS}
  (hqc : IsQuasiCompactSpace B S hS S'.1) (hqs : IsQuasiSeparatedSpace S')
  (hqe : IsQuasiExcellentSpace S') (f₁ : Y₁ ⟶ S') (f₂ : Y₂ ⟶ S')
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : D B S hS (pullback f₁ f₂)) (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E)
  {P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjP : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
  {H : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjH : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj E ⊣ H)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)

include hqc hqs hqe hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ adjP adjH hR₁ hR₂

/-- **Corollary 8.2**, by
`DCAG.SingularityCategory.compl_image_compl_regularLocus_subset_equivalenceLocus` and
`…isOpen_compl_image_compl_regularLocus_union_of_isQuasiExcellentSpace`. -/
theorem cor_regular_total_spaces :
    IsOpen (ptsMap f₁ '' (DCAG.AlgebraicSpace.regularLocus Y₁)ᶜ ∪ ptsMap f₂ ''
      (DCAG.AlgebraicSpace.regularLocus Y₂)ᶜ)ᶜ ∧
      (ptsMap f₁ '' (DCAG.AlgebraicSpace.regularLocus Y₁)ᶜ ∪ ptsMap f₂ ''
        (DCAG.AlgebraicSpace.regularLocus Y₂)ᶜ)ᶜ ⊆
        equivalenceLocus f₁ f₂ E :=
  have hS' := hqe.isNoetherianSpace hqc hqs
  ⟨isOpen_compl_image_compl_regularLocus_union_of_isQuasiExcellentSpace f₁ f₂ hS' hf₁ hf₂ hqe,
    compl_image_compl_regularLocus_subset_equivalenceLocus f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂⟩

end Setup

section DimensionOne

variable (X : BigFppfOver B S hS) [IsIntegral ((BigFppfOver.toScheme B S hS).obj X)]
  [_root_.AlgebraicGeometry.IsNoetherian ((BigFppfOver.toScheme B S hS).obj X)]
  (hdim : topologicalKrullDim ((BigFppfOver.toScheme B S hS).obj X) = 1)
  {Y₁ Y₂ : AlgebraicSpaces B S hS}
  (hqs : IsQuasiSeparatedSpace (yonedaSpace B S hS X))
  (hqe : IsQuasiExcellentSpace (yonedaSpace B S hS X))
  (f₁ : Y₁ ⟶ yonedaSpace B S hS X) (f₂ : Y₂ ⟶ yonedaSpace B S hS X)
  (hf₁ : IsProperHom f₁) (hfl₁ : IsFlatHom f₁) (hf₂ : IsProperHom f₂) (hfl₂ : IsFlatHom f₂)
  (E : D B S hS (pullback f₁ f₂)) (hE : DbCoh _ E) (hE₁ : IsRelPerfOverFst f₁ f₂ E)
  (hE₂ : IsRelPerfOverSnd f₁ f₂ E)
  {P : D B S hS Y₂ ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjP : (Dqc (pullback f₁ f₂)).ι ⋙ push (pullback.snd f₁ f₂) ⊣ P)
  {H : D B S hS (pullback f₁ f₂) ⥤ (Dqc (pullback f₁ f₂)).FullSubcategory}
  (adjH : (Dqc (pullback f₁ f₂)).ι ⋙ (tensor (pullback f₁ f₂)).flip.obj E ⊣ H)
  (hR₁ : IsRelPerfOverFst f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)
  (hR₂ : IsRelPerfOverSnd f₁ f₂ (H.obj (P.obj (structureObj Y₂)).obj).obj)

include hdim hqs hqe hf₁ hfl₁ hf₂ hfl₂ hE hE₁ hE₂ adjP adjH hR₁ hR₂

/-- **Corollary 8.3**, by
`DCAG.SingularityCategory.finite_compl_fullyFaithfulLocus`,
`…finite_compl_equivalenceLocus`, `…full_and_faithful_transformSg_of_range_subset` and
`…isEquivalence_transformSg_of_range_subset`. -/
theorem cor_dimension_one_base
    (t : yonedaSpace B S hS (DCAG.AlgebraicSpace.residueFieldObject X
      (genericPoint ((BigFppfOver.toScheme B S hS).obj X))) ⟶ yonedaSpace B S hS X)
    (ht : t = representedSpaceMap B S hS (residueFieldObjectHom X _) ≫ stalkHom X _) :
    (IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂ t E) →
        {p | IsClosedPt p ∧ p ∉ fullyFaithfulLocus f₁ f₂ E}.Finite ∧
          ∀ {V : AlgebraicSpaces B S hS} (v : V ⟶ yonedaSpace B S hS X),
            IsOpenImmersion B S hS v.hom →
              Set.range (ptsMap v) = fullyFaithfulLocus f₁ f₂ E →
                IsFullyFaithfulOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂ v E)) ∧
      (IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂ t E) →
        {p | IsClosedPt p ∧ p ∉ equivalenceLocus f₁ f₂ E}.Finite ∧
          ∀ {V : AlgebraicSpaces B S hS} (v : V ⟶ yonedaSpace B S hS X),
            IsOpenImmersion B S hS v.hom →
              Set.range (ptsMap v) = equivalenceLocus f₁ f₂ E →
                IsEquivalenceOnDsg (DCAG.IntegralTransform.fibreTransform f₁ f₂ v E)) := by
  subst ht
  have hS' : IsNoetherianSpace (yonedaSpace B S hS X) :=
    DCAG.AlgebraicSpace.isNoetherian_yoneda_of_isNoetherian X
  have hW := isNoetherianSpace_of_isProperHom _ (isNoetherianSpace_of_isProperHom f₁ hS' hf₁)
    (isProperHom_fst (f₁ := f₁) hf₂)
  let adjZ := coheratorAdj _ hW.1 hW.2.1
  let E' : (Dqc (pullback f₁ f₂)).FullSubcategory := ⟨E, hE.1.2⟩
  let e := (Dqc _).ι.mapIso (rightAdjointObjIso f₁ f₂ hS' hf₁ hf₂ adjP adjZ E' adjH)
  have hR₁' := isRelativelyPerfect_of_iso e hR₁
  have hR₂' := isRelativelyPerfect_of_iso e hR₂
  have hξ := isNoetherianSpace_residueFieldObject (P := X)
    (genericPoint ((BigFppfOver.toScheme B S hS).obj X))
  have hq := isQuasiAffineHom_genericHom X hS'
  refine ⟨fun h ↦ ⟨?_, fun {V} v hv hV ↦ ?_⟩, fun h ↦ ⟨?_, fun {V} v hv hV ↦ ?_⟩⟩
  · exact (finite_compl_fullyFaithfulLocus X f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂ adjZ hR₁'
      hR₂' hqe hdim.le ((isFullyFaithfulOnDsg_fibreTransform_iff f₁ f₂ _ hS' hξ hq hf₁ hfl₁ hf₂
        hfl₂ hE hE₁ hE₂).1 h)).subset fun p hp ↦ hp.2
  · have hVN := isNoetherianSpace_of_isOpenImmersion hS' v hv
    exact (isFullyFaithfulOnDsg_transformOver_iff _ _ hVN _ _ _ _ _).2
      (full_and_faithful_transformSg_of_range_subset f₁ f₂ v hS' hVN hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁
        hE₂ adjZ hR₁' hR₂' hqe (isEtale_of_isOpenImmersion B S hS hv) hV.subset)
  · exact (finite_compl_equivalenceLocus X f₁ f₂ hS' hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁ hE₂ adjZ hR₁'
      hR₂' hqe hdim.le ((isEquivalenceOnDsg_fibreTransform_iff f₁ f₂ _ hS' hξ hq hf₁ hfl₁ hf₂
        hfl₂ hE hE₁ hE₂).1 h)).subset fun p hp ↦ hp.2
  · have hVN := isNoetherianSpace_of_isOpenImmersion hS' v hv
    exact (isEquivalenceOnDsg_transformOver_iff _ _ hVN _ _ _ _ _).2
      (isEquivalence_transformSg_of_range_subset f₁ f₂ v hS' hVN hf₁ hfl₁ hf₂ hfl₂ E' hE hE₁
        hE₂ adjZ hR₁' hR₂' hqe (isEtale_of_isOpenImmersion B S hS hv) hV.subset)

end DimensionOne

/-- **Lemma 8.4**, by `IsRegularLocalRing.quotient_span_singleton_iff`. -/
theorem lem_hypersurface_regular {A : Type u} [CommRing A] [IsRegularLocalRing A] {h : A}
    (hm : h ∈ IsLocalRing.maximalIdeal A) (h0 : h ≠ 0) :
    IsRegularLocalRing (A ⧸ Ideal.span {h}) ↔ h ∉ IsLocalRing.maximalIdeal A ^ 2 :=
  IsRegularLocalRing.quotient_span_singleton_iff hm h0

section ArithmeticConic

open DCAG.Examples.ArithmeticConic DCAG.Models.GenusZero DCAG.Models

/-- **Example 8.5**, by
`DCAG.Examples.ArithmeticConic.fullyFaithfulLocus_and_equivalenceLocus_conic`,
`…nonempty_germTransformSg_conic_iso_shiftFunctor`, `…exists_not_isZero_dsg_conic`,
`…isPullback_conic_primeTwo`, `…notMem_regularLocus_of_ptsMap_conic_eq_pointTwo`,
`…pointFive_mem_image_compl_regularLocus`, `…isZero_fibreTransform_structureObj_conic`,
`…fmLocus_eq_empty_and_FMLocus_eq_empty_conic` and
`DCAG.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso`. -/
theorem ex_arithmetic_conic_bundle (hR : B.Contains (Spec (.of BaseRing.{u}))) :
    (∃ p₂ : Pts (DCAG.Examples.ArithmeticConic.base hR), (basePointsEquiv hR p₂).asIdeal =
      basePrimeTwo ∧
        fullyFaithfulLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = {p₂}ᶜ ∧
        equivalenceLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = {p₂}ᶜ ∧
        (∃ (F : Scheme.{u}) (i : F ⟶ conicOverBase) (q : F ⟶ Spec (.of (BaseRing ⧸ basePrimeTwo))),
          IsPullback i q conicMap (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk basePrimeTwo))) ∧
            AlgebraicGeometry.IsRegular F) ∧
        ∀ w : Pts (total hR), ptsMap (conic hR) w = p₂ →
          w ∉ DCAG.AlgebraicSpace.regularLocus (total hR)) ∧
      (∃ p₅ : Pts (DCAG.Examples.ArithmeticConic.base hR), (basePointsEquiv hR p₅).asIdeal =
        Ideal.span {5} ∧
        (∃ v : Pts (total hR), ptsMap (conic hR) v = p₅ ∧
          v ∉ DCAG.AlgebraicSpace.regularLocus (total hR)) ∧
        ∀ s : EtaleGerm (DCAG.Examples.ArithmeticConic.base hR) p₅,
          (∃ G : Dsg (pullback (conic hR) s.localHom) ⥤ Dsg (pullback (conic hR) s.localHom),
              IsInducedOnDsg
                (DCAG.IntegralTransform.fibreTransform (conic hR) (conic hR) s.localHom
                  (idealSheaf (conic hR))) G ∧
              IsInducedOnDsg (shiftFunctor (D B _ hR _) (-1 : ℤ)) G) ∧
            ∃ A : Dsg (pullback (conic hR) s.localHom), ¬ IsZero A) ∧
      (∀ x : Representative (DCAG.Examples.ArithmeticConic.base hR),
        Nonempty (DCAG.IntegralTransform.baseChangeKernel (conic hR) (conic hR) x.hom
            (idealSheaf (conic hR)) ≅ idealSheaf (pullback.snd (conic hR) x.hom)) ∧
          DbCoh _ (structureObj (pullback (conic hR) x.hom)) ∧
          ¬ IsZero (structureObj (pullback (conic hR) x.hom)) ∧
          IsZero ((DCAG.IntegralTransform.fibreTransform (conic hR) (conic hR) x.hom
            (idealSheaf (conic hR))).obj
            (structureObj (pullback (conic hR) x.hom))) ∧
          ¬ ((DbCoh (pullback (conic hR) x.hom)).ι ⋙
            DCAG.IntegralTransform.fibreTransform (conic hR) (conic hR) x.hom
              (idealSheaf (conic hR))).Faithful) ∧
      IsRelPerfOverFst (conic hR) (conic hR) (idealSheaf (conic hR)) ∧
      IsRelPerfOverSnd (conic hR) (conic hR) (idealSheaf (conic hR)) ∧
      fmLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = ∅ ∧
      FMLocus (conic hR) (conic hR) (idealSheaf (conic hR)) = ∅ := by
  have h : hR = Space.contains_spec_of_countable B BaseRing := rfl
  subst h
  have h2 := isPullback_conic_primeTwo.{u}
  have h5 := pointFive_mem_image_compl_regularLocus B
  obtain ⟨-, -, ⟨g, hg⟩, hreg⟩ := h2
  obtain ⟨v, hv, hv5⟩ := h5
  have hloc := fullyFaithfulLocus_and_equivalenceLocus_conic B
  refine ⟨⟨pointTwo B, (eq_pointTwo_iff B).1 rfl, hloc.1, hloc.2, ⟨_, g, _, hg, hreg⟩,
      notMem_regularLocus_of_ptsMap_conic_eq_pointTwo B⟩,
    ⟨pointFive B, (eq_pointFive_iff B).1 rfl, ⟨v, hv5, hv⟩,
      fun s ↦ ⟨?_, exists_not_isZero_dsg_conic B s⟩⟩,
    fun x ↦ ⟨DCAG.Examples.Elliptic.nonempty_baseChangeKernel_idealSheaf_iso (conic _)
        x.hom (isProperHom_conic B) (isFlatHom_conic B),
      DCAG.Examples.Elliptic.dbCoh_structureObj _,
      (isZero_fibreTransform_structureObj_conic B x).2,
      (isZero_fibreTransform_structureObj_conic B x).1,
      not_faithful_fibreTransform_conic B x (DCAG.Examples.Elliptic.dbCoh_structureObj _)⟩,
    (isRelPerfOver_idealSheaf_conic B).1, (isRelPerfOver_idealSheaf_conic B).2,
    fmLocus_eq_empty_and_FMLocus_eq_empty_conic B⟩
  · have he := nonempty_germTransformSg_conic_iso_shiftFunctor B s
    obtain ⟨e⟩ := he
    exact ⟨_, (isInducedOnDsg_fibreTransformSg (conic _) (conic _) s.localHom _ _ _ _ _ _ _ _ _
      _).of_iso_right e, isInducedOnDsg_shiftFunctor _ _⟩

/-- **Example 8.5**, the ring `ℤ[√-3]`. -/
theorem ex_arithmetic_conic_bundle_ring (hR : B.Contains (Spec (.of BaseRing.{u}))) :
    IsExcellent BaseRing.{u} ∧
      (∀ x : Spec (.of BaseRing.{u}),
        x ∈ AlgebraicGeometry.regularLocus (Spec (.of BaseRing.{u})) ↔ x.asIdeal ≠ basePrimeTwo) ∧
      (∃ p₂ : Pts (DCAG.Examples.ArithmeticConic.base hR), (basePointsEquiv hR p₂).asIdeal =
        basePrimeTwo ∧
        (DCAG.AlgebraicSpace.regularLocus (DCAG.Examples.ArithmeticConic.base hR))ᶜ
          = {p₂}) ∧
      (∀ q : Ideal BaseRing.{u}, q.IsPrime → (2 ∈ q ↔ q = basePrimeTwo)) ∧
      Nat.card (BaseRing.{u} ⧸ basePrimeTwo.{u}) = 2 ∧
      ∃ _ : (Ideal.span {(5 : BaseRing.{u})}).IsMaximal,
        Nat.card (BaseRing.{u} ⧸ Ideal.span {(5 : BaseRing.{u})}) = 25 ∧
          IsRegularLocalRing (Localization.AtPrime (Ideal.span {(5 : BaseRing.{u})})) ∧
          ringKrullDim (Localization.AtPrime (Ideal.span {(5 : BaseRing.{u})})) = 1 ∧
          IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span {(5 : BaseRing.{u})})) =
            Ideal.span {5} := by
  let e : BaseRing.{u} ≃+* ℤ√(-3) := ULift.ringEquiv
  have hloc := Localization.localRingEquiv (Ideal.span {(5 : BaseRing.{u})})
    (Ideal.span {(5 : ℤ√(-3))}) e span_five_eq_comap
  have h5 := isRegularLocalRing_atPrime_span_five
  have := h5.1
  refine ⟨isExcellent_baseRing, mem_regularLocus_spec_iff,
    ⟨pointTwo B, (eq_pointTwo_iff B).1 rfl, by rw [regularLocus_base, compl_compl]⟩,
    fun q hq ↦ ⟨fun h ↦ ?_, ?_⟩, isPullback_conic_primeTwo.1, isMaximal_span_five_baseRing,
    isPullback_conic_five.1, .of_ringEquiv hloc.symm,
    (ringKrullDim_eq_of_ringEquiv hloc).trans h5.2.2, ?_⟩
  · have hc : (q.comap e.symm).comap e = q := Ideal.comap_of_equiv _
    have : (q.comap e.symm).IsPrime := Ideal.comap_isPrime _ _
    rw [← hc, eq_primeTwo_of_two_mem (p := q.comap e.symm) (by rwa [Ideal.mem_comap, map_ofNat])]
    rfl
  · rintro rfl
    exact Ideal.mem_comap.2 (Ideal.subset_span (Or.inl (map_ofNat _ 2)))
  · rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton, map_ofNat]

/-- **Example 8.5**, the conic and the cohomology of its structure sheaf. -/
theorem ex_arithmetic_conic_bundle_family (hR : B.Contains (Spec (.of BaseRing.{u}))) :
    IsProperHom (conic hR) ∧ IsFlatHom (conic hR) ∧ IsGorensteinHom (conic hR) ∧
      IsIso ((Scheme.ΓSpecIso (.of BaseRing.{u})).inv ≫ conicMap.appTop) ∧
      (∀ j, 0 < j → IsZero (((DCAG.Cohomology.sectionsFunctor conicOverBase.{u}
        ⊤).rightDerived j).obj (SheafOfModules.unit conicOverBase.{u}.ringCatSheaf))) ∧
      IsIso (structureUnit (conic hR)) ∧
      ∀ x : Representative (DCAG.Examples.ArithmeticConic.base hR),
        IsIso (structureUnit (pullback.snd (conic hR) x.hom)) := by
  obtain ⟨h0, h1⟩ := isIso_constants_and_isZero_cohomology_conic.{u}
  refine ⟨isProperHom_conic B, isFlatHom_conic B, isGorensteinHom_conic B, h0, h1,
    isIso_structureUnit_conic B, fun x ↦ ?_⟩
  have : IsAffine ((BigFppfOver.toScheme B _ hR).obj
    (x.siteObject B _ hR (DCAG.Examples.ArithmeticConic.base hR).1)) :=
    inferInstanceAs (IsAffine (Spec (.of x.carrier)))
  have : AlgebraicGeometry.IsIntegral
      ((BigFppfOver.toScheme B _ hR).obj
        (x.siteObject B _ hR (DCAG.Examples.ArithmeticConic.base hR).1)) :=
    inferInstanceAs (AlgebraicGeometry.IsIntegral (Spec (.of x.carrier)))
  have : IsLocallyNoetherian
      ((BigFppfOver.toScheme B _ hR).obj
        (x.siteObject B _ hR (DCAG.Examples.ArithmeticConic.base hR).1)) :=
    inferInstanceAs (IsLocallyNoetherian (Spec (.of x.carrier)))
  exact isIso_structureUnit_of_isPullback_conic B (IsPullback.of_hasPullback (conic hR) x.hom)

/-- **Example 8.5**, the fibres over `(5)` and `𝔭₂`. -/
theorem ex_arithmetic_conic_bundle_fibers :
    (conicEquation (0 : BaseRing.{u} ⧸ Ideal.span {(5 : BaseRing.{u})}) =
        MvPolynomial.X 1 * MvPolynomial.X 2 ∧
      ∃ i : conicScheme (0 : BaseRing.{u} ⧸ Ideal.span {(5 : BaseRing.{u})}) ⟶ conicOverBase,
        IsPullback i (conicToSpec 0) conicMap
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (Ideal.span {(5 : BaseRing.{u})}))))) ∧
      (∃ (_ : (DCAG.nodalOriginIdeal BaseRing.{u} 5).IsPrime)
        (j : Spec (.of (MvPolynomial (Fin 2) BaseRing.{u} ⧸ Ideal.span
          {MvPolynomial.X 0 * MvPolynomial.X 1 - 25})) ⟶ conicOverBase.{u}) (_ : IsOpenImmersion j)
        (q : Spec (.of (MvPolynomial (Fin 2) BaseRing.{u} ⧸ Ideal.span
          {MvPolynomial.X 0 * MvPolynomial.X 1 - 25}))),
        j.opensRange = PlaneCurveModel.chart _ (isHomogeneous_conicEquation _) 0 ∧
          j ≫ conicMap =
            Spec.map (CommRingCat.ofHom ((Ideal.Quotient.mk _).comp MvPolynomial.C)) ∧
          q.asIdeal = (DCAG.nodalOriginIdeal BaseRing.{u} 5).map (Ideal.Quotient.mk _) ∧
          j q ∉ PlaneCurveModel.chart _ (isHomogeneous_conicEquation _) 1 ∧
          j q ∉ PlaneCurveModel.chart _ (isHomogeneous_conicEquation _) 2 ∧
          (conicMap (j q)).asIdeal = Ideal.span {5} ∧
          Nonempty (conicOverBase.presheaf.stalk (j q) ≃+*
            Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5) ⧸ Ideal.span
              {(algebraMap (MvPolynomial (Fin 2) BaseRing.{u}) _
                (MvPolynomial.X 0 * MvPolynomial.X 1 - 25) :
                Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5))}) ∧
          IsRegularLocalRing (Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5)) ∧
          algebraMap _ (Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5))
              (MvPolynomial.X 0 * MvPolynomial.X 1 - 25 : MvPolynomial (Fin 2) BaseRing.{u}) ∈
            IsLocalRing.maximalIdeal
              (Localization.AtPrime (DCAG.nodalOriginIdeal BaseRing.{u} 5)) ^ 2 ∧
          ¬ IsRegularLocalRing (conicOverBase.presheaf.stalk (j q))) ∧
      conicEquation (1 : BaseRing.{u} ⧸ basePrimeTwo.{u}) =
        MvPolynomial.X 1 * MvPolynomial.X 2 + MvPolynomial.X 0 ^ 2 ∧
      (∃ i : conicScheme (1 : BaseRing.{u} ⧸ basePrimeTwo.{u}) ⟶ conicOverBase,
        IsPullback i (conicToSpec 1) conicMap
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk basePrimeTwo.{u})))) ∧
      Nonempty ((PlaneCurveModel.chart _
        (isHomogeneous_conicEquation (1 : BaseRing.{u} ⧸ basePrimeTwo.{u})) 1).toScheme ≅
          Spec (.of (Polynomial (BaseRing.{u} ⧸ basePrimeTwo.{u})))) ∧
      Nonempty ((PlaneCurveModel.chart _
        (isHomogeneous_conicEquation (1 : BaseRing.{u} ⧸ basePrimeTwo.{u})) 2).toScheme ≅
          Spec (.of (Polynomial (BaseRing.{u} ⧸ basePrimeTwo.{u})))) ∧
      Nonempty ((PlaneCurveModel.chart _
        (isHomogeneous_conicEquation (1 : BaseRing.{u} ⧸ basePrimeTwo.{u})) 0).toScheme ≅
          Spec (.of (LaurentPolynomial (BaseRing.{u} ⧸ basePrimeTwo.{u})))) := by
  let _ : Field (BaseRing.{u} ⧸ basePrimeTwo.{u}) := Ideal.Quotient.field _
  exact ⟨isPullback_conic_five.2, ⟨inferInstance, exists_stalk_conic_over_five⟩,
    isPullback_conic_primeTwo.2.1, isPullback_conic_primeTwo.2.2.1,
    nonempty_chart_iso_spec 1⟩

section ExactSequence

open MonoidalCategory AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.ProjPolyChart (polyGrading)

attribute [local instance] MvPolynomial.gradedAlgebra
attribute [local instance] DCAG.ProjectiveSpace.Cohomology.hypersurfaceModulesMonoidal

/-- **Example 8.5**, the exact sequence of the conic. -/
theorem ex_arithmetic_conic_bundle_sequence :
    ∃ (s : (twistingSheafModule (polyGrading BaseRing.{u} 2) (2 : ℕ)).sections)
      (f : twistingSheafModule (polyGrading BaseRing.{u} 2) (-(2 : ℕ)) ⟶
        SheafOfModules.unit (AlgebraicGeometry.Proj (polyGrading BaseRing.{u} 2)).ringCatSheaf)
      (g : SheafOfModules.unit
          (AlgebraicGeometry.Proj (polyGrading BaseRing.{u} 2)).ringCatSheaf ⟶
        (Scheme.Modules.pushforward (PlaneCurveModel.embedding (conicEquation (25 : BaseRing.{u}))
          (isHomogeneous_conicEquation _))).obj
          (SheafOfModules.unit conicOverBase.{u}.ringCatSheaf))
      (w : f ≫ g = 0),
      s.eval (.op ⊤) = degreeSection (polyGrading BaseRing.{u} 2) 2
        ⟨conicEquation 25,
          (MvPolynomial.mem_homogeneousSubmodule _ _).2 (isHomogeneous_conicEquation 25)⟩ ∧
      f = ((ρ_ (twistingSheafModule (polyGrading BaseRing.{u} 2) (-(2 : ℕ)))).inv ≫
          twistingSheafModule (polyGrading BaseRing.{u} 2) (-(2 : ℕ)) ◁
            (twistingSheafModule (polyGrading BaseRing.{u} 2) (2 : ℕ)).unitHomEquiv.symm s) ≫
        (twistNegTensorIsoUnit (polyGrading BaseRing.{u} 2)
          (MvPolynomial.adjoin_homogeneousSubmodule_one_eq_top (Fin 3) BaseRing.{u}) (2 : ℕ)).hom ∧
      g = SheafOfModules.unitToPushforwardObjUnit
        (PlaneCurveModel.embedding (conicEquation (25 : BaseRing.{u}))
          (isHomogeneous_conicEquation _)).toRingCatSheafHom ∧
      (ShortComplex.mk f g w).ShortExact :=
  exists_shortExact_conic 25

end ExactSequence

end ArithmeticConic

end Families

end

end Lan26g
