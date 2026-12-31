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
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.EtaleLocality
import TopicsForDerivedCategoriesInGeometry.RelativelyPerfect.FiniteTorDimension

/-!
# Relatively perfect complexes: the solution of the comparator for [GL26]

The statements of `preprints/Full/GL26.lean` on relatively perfect complexes (Section 4), proved
from the library's tagged theorems.  This is a part of the solution module
`Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG DCAG.AlgebraicSpace DCAG.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 4.2 (1)**, by `DCAG.RelativelyPerfect.dbqc_of_isRelativelyPerfect`. -/
theorem rmk_relative_perfects1 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E) : Dbqc Y E :=
  RelativelyPerfect.dbqc_of_isRelativelyPerfect f hE

/-- **Remark 4.2 (3)**, by `DCAG.RelativelyPerfect.isRelativelyPerfect_iff_exists_bounds`.
-/
theorem rmk_relative_perfects3 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)
    (hE : Dqc Y E) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect f E ↔
      ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M → ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
          (tensorObj E ((pull f).obj
            ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)))) :=
  isRelativelyPerfect_iff_exists_bounds f hE

/-- **Remark 4.2 (4)**, by `DCAG.RelativelyPerfect.hasGlobalFiniteTorDimension_tfae`. -/
theorem rmk_relative_perfects4 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    List.TFAE
      [HasGlobalFiniteTorDimension f, DCAG.RelativelyPerfect.IsRelativelyPerfect f
        (IntegralTransform.structureObj Y),
        ∀ P : D B S hS Y, Perf Y P → DCAG.RelativelyPerfect.IsRelativelyPerfect f P] :=
  hasGlobalFiniteTorDimension_tfae f hYqc

/-- **Lemma 4.3**, by
`DCAG.RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`. -/
theorem lem_finite_coh_dim_implies_restriction_to_bounded {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS Y) (hE : Dbqc Y E) :
    Dbqc X ((push f).obj E) :=
  RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hfqc hfqs hXqc hE

/-- **Lemma 4.4**, by `DCAG.RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`. -/
theorem lem_quasi_affine_reflects_boundedness {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hf : DCAG.AlgebraicSpace.IsQuasiAffineHom f) (E : D B S hS Y)
    (hE : Dqc Y E) (hE' : Dbqc X ((push f).obj E)) :
    Dbqc Y E :=
  RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom f
    ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXqs
      hYqc f.hom,
      isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2 hYqs
        f.hom⟩
    hXqc hf E hE hE'

/-- **Proposition 4.5**, by
`DCAG.RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`. -/
theorem prop_relative_perfect_smooth_locality_ascent {X Y U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsQuasiSeparatedSpace U)
    (hs : IsFlatHom s) (hs' : DCAG.AlgebraicSpace.IsQuasiAffineHom s) (E : D B S hS Y)
    (hE : DCAG.RelativelyPerfect.IsRelativelyPerfect f E) :
      DCAG.RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E) :=
  RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom f s sq hYqc hYqs hXqc
    hXqs hUqc hUqs hs hs' hE

/-- **Proposition 4.6**, by
`DCAG.RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback`. -/
theorem prop_relative_perfect_smooth_locality_descent {X Y U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s) (hs : IsFlatHom s)
    (hs' : IsSurjective B S hS s.hom) (E : D B S hS Y) (hE : Dqc Y E)
    (h : DCAG.RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E)) :
      DCAG.RelativelyPerfect.IsRelativelyPerfect f E :=
  RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback f s sq hs hs' hE h

/-- **Corollary 4.7**, by `DCAG.RelativelyPerfect.isRelativelyPerfect_of_flatLocally`. -/
theorem cor_smooth_locally_f_perfect_implies_f_perfect {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (E : D B S hS Y) (hE : Dqc Y E)
    (h : ∀ (U V : BigFppfOver B S hS) (p : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)
      (q : AlgebraicGeometry.yonedaSpace B S hS V ⟶ Y)
      (g : AlgebraicGeometry.yonedaSpace B S hS V ⟶ AlgebraicGeometry.yonedaSpace B S hS U),
      q ≫ f = g ≫ p →
      CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) →
      CompactSpace ((BigFppfOver.toScheme B S hS).obj V) →
      QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj V) →
      IsFlatHom p → IsSurjective B S hS p.hom → IsFlatHom q → IsSurjective B S hS q.hom →
      DCAG.RelativelyPerfect.IsRelativelyPerfect g ((pull q).obj E)) :
    DCAG.RelativelyPerfect.IsRelativelyPerfect f E :=
  RelativelyPerfect.isRelativelyPerfect_of_flatLocally f hXqc hXqs hYqc hE fun U V p q g w hU
    hV ↦
    h U V p q g w hU.1 hU.2 hV.1 hV.2

/-- **Theorem 4.8**, by
`DCAG.RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally` and
`DCAG.RelativelyPerfect.isRelativelyPerfect_of_etaleLocallyRelativelyPerfect`. -/
theorem thm_relative_perf_iff_smooth_locally {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (E : D B S hS Y) (hE : Dqc Y E) :
    letI étaleLocally : Prop :=
      ∀ (U V : BigFppfOver B S hS) (p : AlgebraicGeometry.yonedaSpace B S hS U ⟶ X)
        (q : AlgebraicGeometry.yonedaSpace B S hS V ⟶ Y)
        (g : AlgebraicGeometry.yonedaSpace B S hS V ⟶ AlgebraicGeometry.yonedaSpace B S hS U),
        q ≫ f = g ≫ p →
        CompactSpace ((BigFppfOver.toScheme B S hS).obj U) →
        QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj U) →
        CompactSpace ((BigFppfOver.toScheme B S hS).obj V) →
        QuasiSeparatedSpace ((BigFppfOver.toScheme B S hS).obj V) →
        IsEtale B S hS p.hom → IsSurjective B S hS p.hom → IsEtale B S hS q.hom →
        IsSurjective B S hS q.hom → DCAG.RelativelyPerfect.IsRelativelyPerfect g
          ((pull q).obj E)
    (IsQuasiCompact B S hS f.hom → IsQuasiSeparated B S hS f.hom →
        (DCAG.RelativelyPerfect.IsRelativelyPerfect f E ↔ étaleLocally)) ∧
      (IsQuasiCompactSpace B S hS Y.1 → étaleLocally →
        DCAG.RelativelyPerfect.IsRelativelyPerfect f E) :=
  ⟨fun hqc hqs ↦ (RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally f hXqc hXqs
      hqc hqs hE).trans
      ⟨fun h U V p q g w hU hU' hV hV' ↦ h U V p q g w ⟨hU, hU'⟩ ⟨hV, hV'⟩,
        fun h U V p q g w hU hV ↦ h U V p q g w hU.1 hU.2 hV.1 hV.2⟩,
    fun hYqc h ↦ RelativelyPerfect.isRelativelyPerfect_of_etaleLocallyRelativelyPerfect f hXqc
      hXqs
      hYqc hE fun U V p q g w hU hV ↦ h U V p q g w hU.1 hU.2 hV.1 hV.2⟩

end GL26
