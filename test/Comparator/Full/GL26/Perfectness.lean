/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Triangulated.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DqcFunctors.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.Defs
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Cube.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.BaseChange.Defs
import TriangulatedCategories.Defs
import TopicsForDerivedCategoriesInGeometry.Duality.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Examples.EllipticFibration.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Kernels.Induced.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.Monoidal.Defs
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.PullPush.Defs
import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Defs
import TopicsForDerivedCategoriesInGeometry.Perfectness.Defs
import TopicsForDerivedCategoriesInGeometry.Reflexivity.Defs
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.Defs
import TriangulatedCategories.WeakApproximability.Defs
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.Curves.VanishingResults.DualizingSheafDuality
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Descent.AssociatedModule.SmallEtaleDerivedPushforward
import SchemeTheory.Descent.AssociatedModule.SmallEtaleLocalBijectivity
import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall
import SchemeTheory.Descent.AssociatedModule.SmallEtaleOpenCoverQuasicoherence
import SchemeTheory.Descent.AssociatedModule.SmallEtaleRestrictModuleVanishing
import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
import Preliminaries.CohomologyOfSheaves.CohomologyAffineReduction.Basic
import Preliminaries.Categories.Abelian.RightDerivedPostcompose
import Preliminaries.HomologicalAlgebra.Preadditive.Injective.Adjunction
import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Composition
import SchemeTheory.MorphismsOfSchemes.Proper.Projective
import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedClassicalGenerator
import SchemeTheory.PropertiesOfSchemes.Regular
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineLineDirectImageFree
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineQuasicoherentDerivedEquivalence
import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DualityRightAdjoint
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSubmodulePushforward
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.RingTheory.Algebraic.Cardinality
import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactImageFlatBaseChange
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InverseImageSliceTensor
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.PerfectRetract
import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Perfect.RelativeSubcategory
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SupportedQuasicoherentDerived
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
import Preliminaries.ModulesOnSites.Sheaf.PullbackInvertible.RingedTopos
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartAtPoint
import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.CoveringComparisonTopologies
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.RelativeAmple
import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SchemeAsSpace
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModuleAdjunction
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedProjectionFormula
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRepresentableBaseChange
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
import SchemeTheory.Varieties.Curve.Defs
import Preliminaries.MoreOnAlgebra.DerivedCategory.ZeroDifferentialCoproduct
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Conservative.QuasiAffine
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.InternalHom.CoheratorIndependence
import TopicsForDerivedCategoriesInGeometry.Perfectness.AffineThickSubcategory
import TopicsForDerivedCategoriesInGeometry.Perfectness.CharacterizationTfae
import TopicsForDerivedCategoriesInGeometry.Perfectness.ClosedPoints
import TopicsForDerivedCategoriesInGeometry.Perfectness.Locality.FlatDescent
import TopicsForDerivedCategoriesInGeometry.Perfectness.PointHomVanishing
import TopicsForDerivedCategoriesInGeometry.Perfectness.Regular

/-!
# Perfect complexes and their fibres: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on perfect complexes and their fibres (Example 2.1
and Section 3), proved from the library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 2.1**, the first claim, by
`DCAG.Perfectness.triangEnvelope_structureObj_eq_dbCoh_yonedaSpace`. -/
theorem ex_regular_ring (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsRegularRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)] :
    (ObjectProperty.singleton
        (IntegralTransform.structureObj (AlgebraicGeometry.yonedaSpace B S hS T))).triangEnvelope =
      DbCoh (AlgebraicGeometry.yonedaSpace B S hS T) :=
  Perfectness.triangEnvelope_structureObj_eq_dbCoh_yonedaSpace T

attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Example 2.1**, the second claim, by
`triangEnvelope_singleton_eq_perf_inf_dbCohSupported_yonedaSpace`. -/
theorem ex_regular_ring_supported (T : BigFppfOver B S hS)
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    [IsNoetherianRing Γ((BigFppfOver.toScheme B S hS).obj T, ⊤)]
    {Z : Set (Pts (AlgebraicGeometry.yonedaSpace B S hS T))}
    (P : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)) (hP : Perf _ P) (hPZ : supp _ P = Z)
    (E : D B S hS (AlgebraicGeometry.yonedaSpace B S hS T)) :
    (ObjectProperty.singleton P).triangEnvelope E ↔ Perf _ E ∧ DbCoh _ E ∧ supp _ E ⊆ Z :=
  iff_of_eq (congrFun
    (Perfectness.triangEnvelope_singleton_eq_perf_inf_dbCohSupported_yonedaSpace T hP hPZ) E)

/-- **Lemma 3.1**, by `DCAG.Perfectness.dbqc_push_representative`. -/
theorem lem_23 {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X)
    (i : Representative X) (E : D B S hS i.space) (hE : Dbqc i.space E) :
    Dbqc X ((push i.hom).obj E) :=
  Perfectness.dbqc_push_representative hX i hE

/-- **Lemma 3.2**, by `DCAG.AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom`. -/
theorem lem_quasi_affine_is_conservative {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hf : AlgebraicSpace.IsQuasiAffineHom f) (hYqc : IsQuasiCompactSpace B S hS Y.1)
    (hYqs : IsQuasiSeparatedSpace Y)
    (hXqs : IsQuasiSeparatedSpace X) (E : D B S hS Y) (hE : Dqc Y E)
    (h : IsZero ((push f).obj E)) : IsZero E :=
  AlgebraicSpace.isZero_of_isZero_push_of_isQuasiAffineHom f hf hYqc hYqs hXqs E hE h

/-- **Lemma 3.3**, by
`DCAG.Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push`. -/
theorem lem_34 {X : AlgebraicSpaces B S hS} (hX : IsQuasiSeparatedSpace X)
    (i : Representative X) (E : D B S hS X) (hE : Dqc X E)
    (h : Dbqc X (tensorObj E ((push i.hom).obj (IntegralTransform.structureObj i.space)))) :
    Dbqc i.space ((pull i.hom).obj E) :=
  Perfectness.dbqc_pull_representative_of_dbqc_tensorObj_push hX i hE h

/-- **Lemma 3.4**, by `DCAG.Perfectness.homBounded_of_fibreBounded`. -/
theorem lem_45 {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Dbqc X E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R)
    (h : ∀ i : Representative X, Dbqc i.space ((pull i.hom).obj E.obj))
    (A : (Dqc X).FullSubcategory) (hA : Dbqc X A.obj) : Dbqc X (R.obj A).obj :=
  Perfectness.dbqc_of_iso
    (AlgebraicSpace.qcHomIsoSheafHomObjOfIsPseudoCoherent (coheratorAdj X hXqc hXqs) E adjR hE'
      A ⟨hA.1.1, hA.2⟩).symm
    (Perfectness.homBounded_of_fibreBounded hXqc hE hE' h A.obj hA)

/-- **Lemma 3.5**, by
`DCAG.Perfectness.perf_iff_exists_isEtalePresentation_perf_pull`. -/
theorem lem_perf_pullback_characterize {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS X) :
    Perf X E ↔
      ∃ (U : AlgebraicSpaces B S hS) (s : U ⟶ X),
        (∃ T : BigFppfOver B S hS, Nonempty (U ≅ AlgebraicGeometry.yonedaSpace B S hS T)) ∧
          IsEtale B S hS s.hom ∧ IsFinitePresentation B S hS s.hom ∧ IsSurjective B S hS s.hom ∧
            Perf U ((pull s).obj E) :=
  (Perfectness.perf_iff_exists_isEtalePresentation_perf_pull hXqc hXqs E).trans
    ⟨fun ⟨U, s, hs, h⟩ ↦ ⟨U, s, hs.isScheme, hs.etale, hs.finitePresentation, hs.surjective, h⟩,
      fun ⟨U, s, hU, het, hfp, hsurj, h⟩ ↦ ⟨U, s, ⟨hU, het, hfp, hsurj⟩, h⟩⟩

/-- **Lemma 3.5**, by `DCAG.Perfectness.perf_of_perf_pull_of_etale_surjective`. -/
theorem lem_perf_pullback_characterize_of_surjective {U X : AlgebraicSpaces B S hS} (s : U ⟶ X)
    (hs : IsEtale B S hS s.hom) (hs' : IsSurjective B S hS s.hom) (E : D B S hS X)
    (h : Perf U ((pull s).obj E)) : Perf X E :=
  Perfectness.perf_of_perf_pull_of_etale_surjective s hs hs' E h

/-- **Lemma 3.6**, by `DCAG.Perfectness.perf_of_homPointBounded`. -/
theorem lem_61 {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Dbqc X E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R)
    (h : ∀ (i : Representative X)
      (hi : Dqc X ((push i.hom).obj (IntegralTransform.structureObj i.space))),
        Dbqc X (R.obj ⟨_, hi⟩).obj) : Perf X E.obj :=
  Perfectness.perf_of_homPointBounded hXqc hXqs hE hE' fun i ↦
    have hi := Perfectness.dbqc_push_representative hXqs i
      (Perfectness.dbqc_structureDerived i.space)
    Perfectness.dbqc_of_iso
      (AlgebraicSpace.qcHomIsoSheafHomObjOfIsPseudoCoherent (coheratorAdj X hXqc hXqs) E adjR
        hE' ⟨_, hi.2⟩ ⟨hi.1.1, hi.2⟩)
      (h i hi.2)

/-- **Lemma 3.7**, by `DCAG.Perfectness.isPseudoCoherent_of_pull_of_flat_surjective`. -/
theorem lem_pseudocoherence_affine_faithfully_flat_cover {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (E : D B S hS X) :
    (DCAG.AlgebraicSpace.IsPseudoCoherent X E → DCAG.AlgebraicSpace.IsPseudoCoherent
      Y ((pull f).obj E)) ∧
      (Perf X E → Perf Y ((pull f).obj E)) ∧
      (Dqc X E → IsFlatHom f → IsSurjective B S hS f.hom → IsQuasiCompact B S hS f.hom →
        DCAG.AlgebraicSpace.IsPseudoCoherent Y ((pull f).obj E) →
          DCAG.AlgebraicSpace.IsPseudoCoherent X E) :=
  ⟨Perfectness.isPseudoCoherent_pull f, Perfectness.perf_pull f, fun hE hf hs hqc h ↦
    Perfectness.isPseudoCoherent_of_pull_of_flat_surjective f hf hs hqc E hE h⟩

/-- **Lemma 3.8**, by
`DCAG.Perfectness.exists_dbCoh_pull_iff_forall_dbCoh_pull`. -/
theorem lem_pullback_is_perfect_iff_for_some_or_all_in_equivalence_class
    {X : AlgebraicSpaces B S hS} (p : Pts X) (E : D B S hS X)
    (hE : DCAG.AlgebraicSpace.IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ t : Representative X, t.Represents p → DbCoh t.space ((pull t.hom).obj E) :=
  Perfectness.exists_dbCoh_pull_iff_forall_dbCoh_pull p E hE

/-- **Lemma 3.9**, by
`DCAG.Perfectness.exists_dbCoh_pull_iff_forall_generalization`. -/
theorem lem_pullback_is_perfect_iff_closed_pt {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (p : Pts X) (E : D B S hS X)
    (hE : Dbqc X E) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E) :
    (∃ i : Representative X, i.Represents p ∧ DbCoh i.space ((pull i.hom).obj E)) ↔
      ∀ q : Pts X, p ∈ closure ({q} : Set (Pts X)) → ∀ t : Representative X, t.Represents q →
        DbCoh t.space ((pull t.hom).obj E) :=
  DCAG.Perfectness.exists_dbCoh_pull_iff_forall_generalization hXqc hXqs p E hE hE'

/-- **Proposition 3.12**, by `DCAG.Perfectness.perf_tfae`. -/
theorem prop_perfectness {X : AlgebraicSpaces B S hS} (hXqc : IsQuasiCompactSpace B S hS X.1)
    (hXqs : IsQuasiSeparatedSpace X) (E : (Dqc X).FullSubcategory)
    (hE : Dbqc X E.obj) (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E.obj)
    {R : (Dqc X).FullSubcategory ⥤ (Dqc X).FullSubcategory} (adjR : tensorQcRight E ⊣ R) :
    List.TFAE
      [Perf X E.obj,
        Perfectness.HasFiniteFlatDimension X E.obj,
        ∀ i : Representative X,
          Dbqc X (tensorObj E.obj ((push i.hom).obj (IntegralTransform.structureObj i.space))),
        ∀ i : Representative X, Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ p : Pts X, ∃ i : Representative X, i.Represents p ∧
          Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ i : Representative X, IsClosedPt i.point → Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ p : Pts X, IsClosedPt p → ∃ i : Representative X, i.Represents p ∧
          Dbqc i.space ((pull i.hom).obj E.obj),
        ∀ A : (Dqc X).FullSubcategory, Dbqc X A.obj → Dbqc X (R.obj A).obj,
        ∀ (i : Representative X)
          (hi : Dqc X ((push i.hom).obj (IntegralTransform.structureObj i.space))),
            Dbqc X (R.obj ⟨_, hi⟩).obj] := by
  have e (A : (Dqc X).FullSubcategory) (hA : Dbqc X A.obj) :
      Dbqc X (sheafHomObj E.obj A.obj) ↔ Dbqc X (R.obj A).obj :=
    have i := AlgebraicSpace.qcHomIsoSheafHomObjOfIsPseudoCoherent (coheratorAdj X hXqc hXqs) E
      adjR hE' A ⟨hA.1.1, hA.2⟩
    ⟨Perfectness.dbqc_of_iso i.symm, Perfectness.dbqc_of_iso i⟩
  have hi (i : Representative X) :=
    Perfectness.dbqc_push_representative hXqs i (Perfectness.dbqc_structureDerived i.space)
  have h₈ : Perfectness.HomBounded X E.obj ↔
      ∀ A : (Dqc X).FullSubcategory, Dbqc X A.obj → Dbqc X (R.obj A).obj :=
    ⟨fun h A hA ↦ (e A hA).1 (h A.obj hA), fun h A hA ↦ (e ⟨A, hA.2⟩ hA).2 (h ⟨A, hA.2⟩ hA)⟩
  have h₉ : Perfectness.HomPointBounded X E.obj ↔ ∀ (i : Representative X)
      (hi : Dqc X ((push i.hom).obj (IntegralTransform.structureObj i.space))),
        Dbqc X (R.obj ⟨_, hi⟩).obj :=
    ⟨fun h i hq ↦ (e ⟨_, hq⟩ (hi i)).1 (h i), fun h i ↦ (e ⟨_, (hi i).2⟩ (hi i)).2 (h i (hi i).2)⟩
  have h := Perfectness.perf_tfae hXqc hXqs hE hE'
  rw [propext h₈, propext h₉] at h
  exact h

/-- **Proposition 3.12**, by `DCAG.Perfectness.perf_of_fibreBounded`. -/
theorem prop_perfectness_of_fibres {X : AlgebraicSpaces B S hS}
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS X) (hE : Dbqc X E)
    (hE' : DCAG.AlgebraicSpace.IsPseudoCoherent X E)
    (h : ∀ i : Representative X, Dbqc i.space ((pull i.hom).obj E)) : Perf X E :=
  Perfectness.perf_of_fibreBounded hXqc hE hE' h

/-- **Proposition 3.12**, by `DCAG.Perfectness.perf_of_perf_pull_of_flat_surjective`. -/
theorem prop_perfectness_descent {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hX : IsNoetherianSpace X) (hY : IsNoetherianSpace Y) (hf : IsFlatHom f)
    (hs : IsSurjective B S hS f.hom) (E : D B S hS X) (hE : Dqc X E)
    (h : Perf Y ((pull f).obj E)) : Perf X E :=
  Perfectness.perf_of_perf_pull_of_flat_surjective hX hY f hf hs E hE h

end GL26
