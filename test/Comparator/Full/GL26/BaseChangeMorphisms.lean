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
import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.BetaBaseChangeMap
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.AdjointTripleQc
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AdjointTriple
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.BaseChangeMorphisms
import TopicsForDerivedCategoriesInGeometry.Reflexivity.EssentiallyDenseCharts
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Mates.ThetaBaseChange

/-!
# The solution of the third-tier comparator for [GL26]: Section 7

The statements of `preprints/Full/GL26.lean` on the base change morphisms on `D_qc`, proved from the
library's tagged theorems.
-/

namespace GL26

section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated AlgebraicGeometry
  AlgebraicGeometry.Space Opposite
open DCAG.AlgebraicSpace

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Section 7.2: the base change morphisms on `D_qc` -/

section BaseChangeMorphisms

open CategoryTheory.Functor DCAG.Mates
open DCAG

section Square

variable {X' X Z' Z : Sp B S hS} {p : X ⟶ Z} {q : Z' ⟶ Z} {p' : X' ⟶ Z'} {q' : X' ⟶ X}

/-- **Lemma 7.12** on `D_qc`, by `PullPushData.conjugateEquiv_lam`. -/
theorem lem_pseudofunctoriality_isos_are_conjugate_dqc (sq : CommSq p' q' q p) :
    conjugateEquiv ((adjQc p).comp (adjQc q')) ((adjQc q).comp (adjQc p')) (lamQc sq).hom =
      (rhoQc sq).hom :=
  dqcPullPushData.conjugateEquiv_lam sq

/-- **Lemma-Definition 7.13**, by `PullPushData.thetaLeftMate_eq_theta`. -/
theorem def_upper_star_lower_star_bc (sq : CommSq p' q' q p) :
    (mateEquiv (adjQc q') (adjQc q)).symm (rhoQc sq).hom =
      mateEquiv (adjQc p) (adjQc p') (lamQc sq).hom :=
  dqcPullPushData.thetaLeftMate_eq_theta sq

/-- **Lemma-Definition 7.13**, the comparison with Stacks 07A7, by
`dqcPullPushData_theta_eq_dqcBaseChange`. -/
theorem def_upper_star_lower_star_bc_components (sq : CommSq p' q' q p)
    (w : q'.hom ≫ p.hom = p'.hom ≫ q.hom) (E : (Dqc X.obj).FullSubcategory) :
    ((thetaQc sq).app E).hom =
      smallEtaleDerivedModuleBaseChangeMap B S hS p.hom q.hom p'.hom q'.hom w E.obj :=
  congrArg (fun t : pushSp p ⋙ pullQc q.hom ⟶ pullQc q'.hom ⋙ pushSp p' ↦ (NatTrans.app t E).hom)
    ((thetaQc_eq sq).trans (dqcPullPushData_theta_eq_dqcBaseChange sq w))

/-- **Lemma-Definition 7.15**, the equivalence in its hypothesis, by
`isIso_theta_iff_isIso_upperTimesXi`. -/
theorem def_upper_star_upper_cross_bc_iff (sq : CommSq p' q' q p) :
    IsIso (thetaQc sq) ↔ IsIso (xiQc sq) :=
  isIso_theta_iff_isIso_upperTimesXi sq

/-- **Lemma-Definition 7.15**, by `PullPushData.betaLeftMate_eq_beta`. -/
theorem def_upper_star_upper_cross_bc (sq : CommSq p' q' q p) [IsIso (thetaQc sq)] :
    ∃ _ : IsIso (xiQc sq), (mateEquiv (adjQc q) (adjQc q')).symm (inv (xiQc sq)) = betaQc sq := by
  have h : IsIso (dqcPullPushData.theta sq) := ‹_›
  exact ⟨dqcPullPushData.isIso_xi sq _ _, dqcPullPushData.betaLeftMate_eq_beta sq _ _⟩

/-- **Remark 7.16**, the composite, by Lemma-Definition 7.15 and the formula for the left mate. -/
theorem remark_7_16_composite (sq : CommSq p' q' q p) [IsIso (thetaQc sq)] :
    ∃ _ : IsIso (xiQc sq), ∀ E, (betaQc sq).app E =
      (pullQc q'.hom).map ((upperTimes p).map ((adjQc q).unit.app E)) ≫
        (pullQc q'.hom).map ((inv (xiQc sq)).app ((pullQc q.hom).obj E)) ≫
          (adjQc q').counit.app ((upperTimes p').obj ((pullQc q.hom).obj E)) := by
  obtain ⟨h, hβ⟩ := def_upper_star_upper_cross_bc sq
  refine ⟨h, fun E ↦ ?_⟩
  rw [← hβ]
  simp [mateEquiv]

/-- **Remark 7.16**, the comparison with Stacks 0E5D, by
`upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap`. -/
theorem remark_7_16_stacks (sq : CommSq p' q' q p)
    (hsq : IsPullback q'.hom p'.hom p.hom q.hom)
    (h : Space.TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom) :
    ∃ _ : IsIso (thetaQc sq), betaQc sq =
      quasicoherentDerivedRightAdjointBaseChangeMap B.contains_terminal hsq X.property.1
        X.property.2 Z.property.2
        Z'.property.1 Z'.property.2 h :=
  ⟨isIso_theta_of_torIndep hsq h,
    BaseChange.upperTimesBeta_eq_quasicoherentDerivedRightAdjointBaseChangeMap
      hsq (isIso_theta_of_torIndep hsq h) h⟩

/-- **Lemma 7.19**, by `isIso_theta_of_isEtale`. -/
theorem lem_etale_presen_bc (sq : CommSq p' q' q p) (hsq : IsPullback q'.hom p'.hom p.hom q.hom)
    (hq : IsEtale B S hS q.hom.hom) : IsIso (thetaQc sq) :=
  isIso_theta_of_isEtale hsq hq

/-- **Lemma 7.20**, by `tfae_isIso_theta_isIso_upperTimesXi_torIndep`. -/
theorem lem_characterize_tor_independence (sq : CommSq p' q' q p)
    (hsq : IsPullback q'.hom p'.hom p.hom q.hom) :
    List.TFAE [IsIso (thetaQc sq), IsIso (xiQc sq),
      Space.TorIndependent X.obj.2 Z'.obj.2 Z.obj.2 p.hom.hom q.hom.hom] :=
  Mates.tfae_isIso_theta_isIso_upperTimesXi_torIndep hsq

end Square

section Pasting

variable {X'' X' X Y'' Y' Y : Sp B S hS} {g' : X'' ⟶ X'} {g : X' ⟶ X} {h' : Y'' ⟶ Y'}
  {h : Y' ⟶ Y} {f'' : X'' ⟶ Y''} {f' : X' ⟶ Y'} {f : X ⟶ Y}

/-- **Lemma 7.17 (1)** on `D_qc`, by `PullPushData.theta_vert_comp`. -/
theorem lem_upper_star_lower_star_pastes_horizontally_dqc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    thetaQc (sl.vert_comp sr) =
      whiskerLeft (pushSp f) (pullCompQc h' h).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (thetaQc sr) (pullQc h'.hom) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (pullQc g.hom) (thetaQc sl) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (pullCompQc g' g).inv (pushSp f'') :=
  dqcPullPushData.theta_vert_comp sl sr

/-- **Lemma 7.17 (2)** on `D_qc`, by `PullPushData.xi_vert_comp`. -/
theorem lem_lower_star_upper_cross_pastes_horizontally_dqc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) :
    xiQc (sl.vert_comp sr) =
      whiskerLeft (upperTimes f'') (pushCompQc g' g).hom ≫ (Functor.associator _ _ _).inv ≫
        whiskerRight (xiQc sl) (pushSp g) ≫ (Functor.associator _ _ _).hom ≫
          whiskerLeft (pushSp h') (xiQc sr) ≫ (Functor.associator _ _ _).inv ≫
            whiskerRight (pushCompQc h' h).inv (upperTimes f) :=
  dqcPullPushData.xi_vert_comp sl sr _ _ _

/-- **Lemma 7.21 (1)**, by `isPullback_and_torIndep_vert_comp`. -/
theorem lem_tor_independence_pastes (sl : IsPullback g'.hom f''.hom f'.hom h'.hom)
    (sr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : Space.TorIndependent X'.obj.2 Y''.obj.2 Y'.obj.2 f'.hom.hom h'.hom.hom)
    (hr : Space.TorIndependent X.obj.2 Y'.obj.2 Y.obj.2 f.hom.hom h.hom.hom) :
    IsPullback (g' ≫ g).hom f''.hom f.hom (h' ≫ h).hom ∧
      Space.TorIndependent X.obj.2 Y''.obj.2 Y.obj.2 f.hom.hom (h' ≫ h).hom.hom :=
  isPullback_and_torIndep_vert_comp sl sr hl hr

/-- **Lemma 7.21 (2)** on `D_qc`, by `isPullback_and_torIndep_and_beta_vert_comp`. -/
theorem lem_upper_star_upper_cross_pastes_horizontally_dqc (sl : CommSq f'' g' h' f')
    (sr : CommSq f' g h f) (hsl : IsPullback g'.hom f''.hom f'.hom h'.hom)
    (hsr : IsPullback g.hom f'.hom f.hom h.hom)
    (hl : Space.TorIndependent X'.obj.2 Y''.obj.2 Y'.obj.2 f'.hom.hom h'.hom.hom)
    (hr : Space.TorIndependent X.obj.2 Y'.obj.2 Y.obj.2 f.hom.hom h.hom.hom) :
    ∃ (_ : IsIso (thetaQc sl)) (_ : IsIso (thetaQc sr)) (_ : IsIso (thetaQc (sl.vert_comp sr))),
      betaQc (sl.vert_comp sr) =
        whiskerLeft (upperTimes f) (pullCompQc g' g).hom ≫ (Functor.associator _ _ _).inv ≫
          whiskerRight (betaQc sr) (pullQc g'.hom) ≫ (Functor.associator _ _ _).hom ≫
            whiskerLeft (pullQc h.hom) (betaQc sl) ≫ (Functor.associator _ _ _).inv ≫
              whiskerRight (pullCompQc h' h).inv (upperTimes f'') :=
  (isPullback_and_torIndep_and_beta_vert_comp hsl hsr hl hr).2

end Pasting

section VerticalPasting

variable {X₁' X₁ Z₁' Z₁ Z₂' Z₂ : Sp B S hS} {p'₁ : X₁' ⟶ Z₁'} {q'₁ : X₁' ⟶ X₁}
  {q₁ : Z₁' ⟶ Z₁} {p₁ : X₁ ⟶ Z₁} {p'₂ : Z₁' ⟶ Z₂'} {q₂ : Z₂' ⟶ Z₂} {p₂ : Z₁ ⟶ Z₂}

/-- **Remark 7.18 (2)** on `D_qc`, by `PullPushData.theta_horiz_comp`. -/
theorem rem_hor_pasting_bc2_dqc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂) :
    thetaQc (s.horiz_comp t) =
      whiskerRight (pushCompQc p₁ p₂).hom (pullQc q₂.hom) ≫
        TwoSquare.hComp (thetaQc s) (thetaQc t) ≫
          whiskerLeft (pullQc q'₁.hom) (pushCompQc p'₁ p'₂).inv :=
  dqcPullPushData.theta_horiz_comp s t

/-- **Remark 7.22 (2)** on `D_qc`, by Lemma 7.20, `PullPushData.isIso_theta_horiz_comp` and
`beta_horiz_comp_qc`. -/
theorem rem_hor_pasting_beta2_dqc (s : CommSq p'₁ q'₁ q₁ p₁) (t : CommSq p'₂ q₁ q₂ p₂)
    (hs : IsPullback q'₁.hom p'₁.hom p₁.hom q₁.hom) (ht : IsPullback q₁.hom p'₂.hom p₂.hom q₂.hom)
    (hs' : Space.TorIndependent X₁.obj.2 Z₁'.obj.2 Z₁.obj.2 p₁.hom.hom q₁.hom.hom)
    (ht' : Space.TorIndependent Z₁.obj.2 Z₂'.obj.2 Z₂.obj.2 p₂.hom.hom q₂.hom.hom) :
    (IsPullback q'₁.hom (p'₁ ≫ p'₂).hom (p₁ ≫ p₂).hom q₂.hom ∧
      Space.TorIndependent X₁.obj.2 Z₂'.obj.2 Z₂.obj.2 (p₁ ≫ p₂).hom.hom q₂.hom.hom) ∧
    ∃ (_ : IsIso (thetaQc s)) (_ : IsIso (thetaQc t)) (_ : IsIso (thetaQc (s.horiz_comp t))),
      betaQc (s.horiz_comp t) =
        whiskerRight (conjugateIsoEquiv ((upperTimesAdj p₁).comp (upperTimesAdj p₂))
            (upperTimesAdj (p₁ ≫ p₂)) (pushCompQc p₁ p₂)).inv (pullQc q'₁.hom) ≫
          TwoSquare.hComp (betaQc t) (betaQc s) ≫
            whiskerLeft (pullQc q₂.hom)
              (conjugateIsoEquiv ((upperTimesAdj p'₁).comp (upperTimesAdj p'₂))
                (upperTimesAdj (p'₁ ≫ p'₂)) (pushCompQc p'₁ p'₂)).hom := by
  have h₁ : IsIso (dqcPullPushData.theta s) :=
    (lem_characterize_tor_independence s hs |>.out 3 1).1 hs'
  have h₂ : IsIso (dqcPullPushData.theta t) :=
    (lem_characterize_tor_independence t ht |>.out 3 1).1 ht'
  have h₃ := dqcPullPushData.isIso_theta_horiz_comp s t
  have hp : IsPullback q'₁.hom (p'₁ ≫ p'₂).hom (p₁ ≫ p₂).hom q₂.hom := hs.paste_vert ht
  exact ⟨⟨hp, (lem_characterize_tor_independence (s.horiz_comp t) hp |>.out 1 3).1 h₃⟩, h₁, h₂, h₃,
    beta_horiz_comp_qc s t⟩

end VerticalPasting

open DCAG.CategoricalPreliminaries in
-- AxiomMath proves these properties again; this choice makes the terms independent of imports.
attribute [local instance 10000] AlgebraicGeometry.Space.SmallEtale.instHasSheafify
  AlgebraicGeometry.Space.SmallEtale.instWEqualsLocallyBijective in
/-- **Remark 7.23 (3)** for `D_qc` of algebraic spaces, by
`DCAG.Mates.existsUnique_isAdjointTriple_dqc`. -/
theorem rem_abstract_nonsense_for_base_change3_dqc :
    ∃! d : (∀ X : Sp B S hS, pushSp (𝟙 X) ≅ 𝟭 (Dqc X.obj).FullSubcategory) ×
        (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
          pushSp (f ≫ g) ≅ pushSp f ⋙ pushSp g) ×
        (∀ X : Sp B S hS, DCAG.Mates.upperTimes (𝟙 X) ≅
          𝟭 (Dqc X.obj).FullSubcategory) ×
        (∀ {X Y Z : Sp B S hS} (f : X ⟶ Y) (g : Y ⟶ Z),
          DCAG.Mates.upperTimes (f ≫ g) ≅
            DCAG.Mates.upperTimes g ⋙ DCAG.Mates.upperTimes f),
      IsAdjointTriple (fun X : Sp B S hS ↦ (Dqc X.obj).FullSubcategory)
        (fun {X Y} (f : X ⟶ Y) ↦ pullQc f.hom) (fun {X Y} (f : X ⟶ Y) ↦ pushSp f)
        (fun {X Y} (f : X ⟶ Y) ↦ DCAG.Mates.upperTimes f)
        (fun {X Y} (f : X ⟶ Y) ↦ adjQc f)
        (fun {X Y} (f : X ⟶ Y) ↦ DCAG.Mates.upperTimesAdj f) (fun X ↦ pullIdQc X)
        (fun {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) ↦ pullCompQc f g) d.1 d.2.1 d.2.2.1 d.2.2.2 :=
  existsUnique_isAdjointTriple_dqc

end BaseChangeMorphisms

section SchemePseudofunctor

open DCAG.Duality DCAG.CategoricalPreliminaries

attribute [local instance 20000] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory
-- AxiomMath proves this property again for closed immersions; this choice makes the terms
-- independent of imports.
attribute [local instance 10000]
  DerivedPushforward.isLeftAdjoint_quasiCoherentDerivedPushforward_of_qcqs

variable (P : ObjectProperty Scheme.{u}) [∀ X : P.FullSubcategory, CompactSpace X.obj]
  [∀ X : P.FullSubcategory, QuasiSeparatedSpace X.obj]

/-- **Remark 7.23 (3)** for `D_qc` of schemes, by
`DCAG.Mates.existsUnique_isAdjointTriple_schemeDqc`. -/
theorem rem_abstract_nonsense_for_base_change3_scheme :
    ∃! d : (∀ X : P.FullSubcategory, quasiCoherentDerivedPushforward (𝟙 X : X ⟶ X).hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            𝟭 (quasiCoherentDerivedCategory X.obj)) ×
        (∀ {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
          quasiCoherentDerivedPushforward (f ≫ g).hom
              (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            quasiCoherentDerivedPushforward f.hom
                (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
              quasiCoherentDerivedPushforward g.hom
                (isQuasicoherent_homology_derivedPushforward_of_qcqs _)) ×
        (∀ X : P.FullSubcategory, twistedInverseImage (𝟙 X : X ⟶ X).hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            𝟭 (quasiCoherentDerivedCategory X.obj)) ×
        (∀ {X Y Z : P.FullSubcategory} (f : X ⟶ Y) (g : Y ⟶ Z),
          twistedInverseImage (f ≫ g).hom
              (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ≅
            twistedInverseImage g.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs _) ⋙
              twistedInverseImage f.hom (isQuasicoherent_homology_derivedPushforward_of_qcqs _)),
      IsAdjointTriple (fun X : P.FullSubcategory ↦ quasiCoherentDerivedCategory X.obj)
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedPullback' f.hom)
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedPushforward f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ twistedInverseImage f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ quasiCoherentDerivedAdjunction f.hom
          (isQuasicoherent_homology_derivedPullback' _)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun {X Y} (f : X ⟶ Y) ↦ twistedInverseImageAdjunction f.hom
          (isQuasicoherent_homology_derivedPushforward_of_qcqs _))
        (fun X ↦ quasiCoherentDerivedPullbackIdIso X.obj
          (isQuasicoherent_homology_derivedPullback' _))
        (fun {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z) ↦
          (quasiCoherentDerivedPullbackCompIso f.hom g.hom).symm)
        d.1 d.2.1 d.2.2.1 d.2.2.2 :=
  DCAG.Mates.existsUnique_isAdjointTriple_schemeDqc P

end SchemePseudofunctor

end

end GL26
