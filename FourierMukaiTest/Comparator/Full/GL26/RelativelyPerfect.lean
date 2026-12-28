/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.AlgebraicSpace.DerivedCategory.Triangulated.Defs
import FourierMukai.AlgebraicSpace.DqcFunctors.Defs
import FourierMukai.AlgebraicSpace.InternalHom.Defs
import FourierMukai.BaseChange.Adjoints.Defs
import FourierMukai.BaseChange.Cube.Defs
import FourierMukai.BaseChange.Defs
import FourierMukai.CategoricalPreliminaries.Defs
import FourierMukai.Duality.Defs
import FourierMukai.Examples.Defs
import FourierMukai.Examples.EllipticFibration.Defs
import FourierMukai.IntegralTransform.Defs
import FourierMukai.IntegralTransform.Kernels.Defs
import FourierMukai.IntegralTransform.Kernels.Induced.Defs
import FourierMukai.Mates.Defs
import FourierMukai.Mates.Monoidal.Defs
import FourierMukai.Mates.PullPush.Defs
import FourierMukai.Openness.Defs
import FourierMukai.Perfectness.Defs
import FourierMukai.Reflexivity.Defs
import FourierMukai.RelativelyPerfect.Defs
import FourierMukai.WeakApproximability.Defs
import StacksFrontier.AlgebraicGeometry.Curves.VanishingResults.DualizingSheafDuality
import StacksFrontier.AlgebraicGeometry.Descent.AssociatedModule.SmallEtaleHigherDirectImageRestriction
import StacksFrontier.AlgebraicGeometry.Duality.GorensteinSchemes.Basic
import StacksFrontier.AlgebraicGeometry.Duality.TwistedInverseImageFTS.Composition
import StacksFrontier.AlgebraicGeometry.Morphisms.Proper.Projective
import StacksFrontier.AlgebraicGeometry.Perfect.SupportedClassicalGenerator
import StacksFrontier.AlgebraicGeometry.Properties.Regular
import StacksFrontier.AlgebraicGeometry.Spaces.AffineLineDirectImageFree
import StacksFrontier.AlgebraicGeometry.Spaces.AffineQuasicoherentDerivedEquivalence
import StacksFrontier.AlgebraicGeometry.Spaces.DualityBaseChangeMap
import StacksFrontier.AlgebraicGeometry.Spaces.DualityRightAdjoint
import StacksFrontier.AlgebraicGeometry.Spaces.EtaleSubmodulePushforward
import StacksFrontier.AlgebraicGeometry.Spaces.FieldExtensionDescent.AlgebraicClosureSite
import StacksFrontier.AlgebraicGeometry.Spaces.Morphisms.QuasiCompactImageFlatBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.InverseImageSliceTensor
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.PerfectRetract
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.RelativeSubcategory
import StacksFrontier.AlgebraicGeometry.Spaces.Perfect.SupportedQuasicoherentDerived
import StacksFrontier.AlgebraicGeometry.Spaces.PointsRepresented
import StacksFrontier.AlgebraicGeometry.Spaces.RelativeAmpleOpenLocus
import StacksFrontier.AlgebraicGeometry.Spaces.SchemeAsSpace
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedModuleAdjunction
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedProjectionFormula
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleDerivedPullbackTensorCoherence
import StacksFrontier.AlgebraicGeometry.Spaces.SmallEtaleRepresentableBaseChange
import StacksFrontier.AlgebraicGeometry.Spaces.SurjectiveOnPoints
import StacksFrontier.AlgebraicGeometry.Variety.Curve.Defs
import StacksFrontier.Homology.DerivedCategory.ZeroDifferentialCoproduct
import FourierMukai.RelativelyPerfect.EtaleLocality
import FourierMukai.RelativelyPerfect.FiniteTorDimension

/-!
# Relatively perfect complexes: the solution of the comparator for [GL26]

The statements of `Preprints/Full/GL26.lean` on relatively perfect complexes (Section 4), proved
from the library's tagged theorems.  This is a part of the solution module
`FourierMukaiTest.Comparator.Full.GL26`.

## References

* [GL26] E. Guisado Villalgordo, P. Lank, *Relative Fourier–Mukai theory for algebraic spaces*.
-/

namespace GL26

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open FourierMukai FourierMukai.AlgebraicSpace FourierMukai.RelativelyPerfect

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- **Remark 4.2 (1)**, by `FourierMukai.RelativelyPerfect.dbqc_of_isRelativelyPerfect`. -/
theorem rmk_relative_perfects1 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)
    (hE : FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E) : Dbqc Y E :=
  RelativelyPerfect.dbqc_of_isRelativelyPerfect f hE

/-- **Remark 4.2 (3)**, by `FourierMukai.RelativelyPerfect.isRelativelyPerfect_iff_exists_bounds`.
-/
theorem rmk_relative_perfects3 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X) (E : D B S hS Y)
    (hE : Dqc Y E) :
    FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E ↔
      ∃ a b : ℤ, ∀ M : Space.Modules.{u, u} B S hS X.1 X.2, qcoh X M → ∀ j ∉ Set.Icc a b,
        IsZero ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS Y.1 Y.2) j).obj
          (tensorObj E ((pull f).obj
            ((DerivedCategory.singleFunctor (Space.Modules.{u, u} B S hS X.1 X.2) 0).obj M)))) :=
  isRelativelyPerfect_iff_exists_bounds f hE

/-- **Remark 4.2 (4)**, by `FourierMukai.RelativelyPerfect.hasGlobalFiniteTorDimension_tfae`. -/
theorem rmk_relative_perfects4 {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) :
    List.TFAE
      [HasGlobalFiniteTorDimension f, FourierMukai.RelativelyPerfect.IsRelativelyPerfect f
        (IntegralTransform.structureObj Y),
        ∀ P : D B S hS Y, Perf Y P → FourierMukai.RelativelyPerfect.IsRelativelyPerfect f P] :=
  hasGlobalFiniteTorDimension_tfae f hYqc

/-- **Lemma 4.3**, by
`FourierMukai.RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated`. -/
theorem lem_finite_coh_dim_implies_restriction_to_bounded {X Y : AlgebraicSpaces B S hS}
    (f : Y ⟶ X) (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (E : D B S hS Y) (hE : Dbqc Y E) :
    Dbqc X ((push f).obj E) :=
  RelativelyPerfect.dbqc_push_of_isQuasiCompact_of_isQuasiSeparated f hfqc hfqs hXqc hE

/-- **Lemma 4.4**, by `FourierMukai.RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom`. -/
theorem lem_quasi_affine_reflects_boundedness {X Y : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hf : FourierMukai.AlgebraicSpace.IsQuasiAffineHom f) (E : D B S hS Y)
    (hE : Dqc Y E) (hE' : Dbqc X ((push f).obj E)) :
    Dbqc Y E :=
  RelativelyPerfect.pushReflectsBounded_of_isQuasiAffineHom f
    ⟨hYqc, hYqs, hXqs, isQuasiCompact_of_isQuasiCompactSpace B S hS B.contains_terminal X.2 hXqs
      hYqc f.hom,
      isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS B.contains_terminal Y.2 hYqs
        f.hom⟩
    hXqc hf E hE hE'

/-- **Proposition 4.5**, by
`FourierMukai.RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom`. -/
theorem prop_relative_perfect_smooth_locality_ascent {X Y U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s)
    (hYqc : IsQuasiCompactSpace B S hS Y.1) (hYqs : IsQuasiSeparatedSpace Y)
    (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsQuasiSeparatedSpace X)
    (hUqc : IsQuasiCompactSpace B S hS U.1) (hUqs : IsQuasiSeparatedSpace U)
    (hs : IsFlatHom s) (hs' : FourierMukai.AlgebraicSpace.IsQuasiAffineHom s) (E : D B S hS Y)
    (hE : FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E) :
      FourierMukai.RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E) :=
  RelativelyPerfect.isRelativelyPerfect_pull_of_isQuasiAffineHom f s sq hYqc hYqs hXqc
    hXqs hUqc hUqs hs hs' hE

/-- **Proposition 4.6**, by
`FourierMukai.RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback`. -/
theorem prop_relative_perfect_smooth_locality_descent {X Y U W : AlgebraicSpaces B S hS} (f : Y ⟶ X)
    (s : U ⟶ X) {s' : W ⟶ Y} {f' : W ⟶ U} (sq : IsPullback s' f' f s) (hs : IsFlatHom s)
    (hs' : IsSurjective B S hS s.hom) (E : D B S hS Y) (hE : Dqc Y E)
    (h : FourierMukai.RelativelyPerfect.IsRelativelyPerfect f' ((pull s').obj E)) :
      FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E :=
  RelativelyPerfect.isRelativelyPerfect_of_pull_of_isPullback f s sq hs hs' hE h

/-- **Corollary 4.7**, by `FourierMukai.RelativelyPerfect.isRelativelyPerfect_of_flatLocally`. -/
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
      FourierMukai.RelativelyPerfect.IsRelativelyPerfect g ((pull q).obj E)) :
    FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E :=
  RelativelyPerfect.isRelativelyPerfect_of_flatLocally f hXqc hXqs hYqc hE fun U V p q g w hU
    hV ↦
    h U V p q g w hU.1 hU.2 hV.1 hV.2

/-- **Theorem 4.8**, by
`FourierMukai.RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally` and
`FourierMukai.RelativelyPerfect.isRelativelyPerfect_of_etaleLocallyRelativelyPerfect`. -/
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
        IsSurjective B S hS q.hom → FourierMukai.RelativelyPerfect.IsRelativelyPerfect g
          ((pull q).obj E)
    (IsQuasiCompact B S hS f.hom → IsQuasiSeparated B S hS f.hom →
        (FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E ↔ étaleLocally)) ∧
      (IsQuasiCompactSpace B S hS Y.1 → étaleLocally →
        FourierMukai.RelativelyPerfect.IsRelativelyPerfect f E) :=
  ⟨fun hqc hqs ↦ (RelativelyPerfect.isRelativelyPerfect_iff_etaleLocally f hXqc hXqs
      hqc hqs hE).trans
      ⟨fun h U V p q g w hU hU' hV hV' ↦ h U V p q g w ⟨hU, hU'⟩ ⟨hV, hV'⟩,
        fun h U V p q g w hU hV ↦ h U V p q g w hU.1 hU.2 hV.1 hV.2⟩,
    fun hYqc h ↦ RelativelyPerfect.isRelativelyPerfect_of_etaleLocallyRelativelyPerfect f hXqc
      hXqs
      hYqc hE fun U V p q g w hU hV ↦ h U V p q g w hU.1 hU.2 hV.1 hV.2⟩

end GL26
