/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.RepresentedInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProjectiveSpace.TwistedInverseImageStructureSheaf
public import Preliminaries.DerivedCategories.SingleDegree
public import Preliminaries.DerivedCategories.SingleHomology
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjTwistTensorPow
public import SchemeTheory.ConstructionsOfSchemes.ProjPolyChart.Smooth
public import SchemeTheory.MoreOnMorphisms.FiniteOverSmooth.AffineSpaceSmooth
public import SchemeTheory.Varieties.ProjectiveSpace.SmoothProjectiveVariety
public import SchemeTheory.Varieties.ProjectiveSpaceBaseChange.Basic
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProjectiveFactorization
public import TopicsForDerivedCategoriesInGeometry.Duality.TorLocus.ProperFlatSupport

/-!
# The right adjoint of the direct image for projective space, on the small étale site

Let `T` be an affine scheme of the site and `p : ℙⁿ_T ⟶ T` the projection of projective space,
regarded as a morphism of algebraic spaces.  Then `p^×𝒪_T` is the invertible sheaf `𝒪(-n-1)`, placed
in degree `-n`: this is [Stacks, Tag 0A9W] for the Zariski sites, carried over by the comparison of
the two right adjoints, [Stacks, Tag 0E6E].  In particular tensoring with `p^×𝒪_T` reflects zero
objects.  By an affine étale chart the same holds for every base change to a Noetherian algebraic
space of the projection of projective space over a quasi-compact scheme.

## Main definitions

* `projectiveSpaceSite`, `projectiveSpaceSiteHom`: projective space as an object of the site, and
  its projection.
* `projectiveSpaceSiteMap`: its base change map.

## Main results

* `nonempty_upperTimes_structure_iso`: the value `p^×𝒪_T`.
* `isZero_of_isZero_tensorObj_upperTimes_of_isPullback_projectiveSpace`: tensoring with `p^×𝒪_Y`
  reflects zero objects.

## References

* [Nee23], Lemma 6.5.
* [Stacks Project, Tag 0A9W](https://stacks.math.columbia.edu/tag/0A9W),
  [Tag 0E6E](https://stacks.math.columbia.edu/tag/0E6E)

## Tags

projective space, Grothendieck duality, relative dualizing complex
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.Duality

open DCAG.AlgebraicSpace
open DCAG.AlgebraicGeometry.ProjTwistTensorPow (twistOver)
open DCAG.Duality

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

section Scheme

variable (n : ℕ)

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

variable (Y : Scheme.{u}) [IsAffine Y]

/-- The cohomology of `p^×𝒪_Y`, for `p : ℙⁿ_Y ⟶ Y` over an affine scheme `Y`, is that of
`𝒪(-n-1)`, placed in degree `-n` ([Stacks, Tag 0A9W], AxiomMath's
`DCAG.Duality.ProjectiveSpace.nonempty_twistedInverseImage_derivedStructureSheaf_obj_iso_single`).
-/
theorem nonempty_homology_twistedInverseImage_iso (i : ℤ) :
    Nonempty ((DerivedCategory.homologyFunctor _ i).obj
        ((twistedInverseImage (projectiveSpaceOver n Y ↘ Y)
          (isQuasicoherent_homology_derivedPushforward_of_qcqs (projectiveSpaceOver n Y ↘ Y))).obj
            (DerivedPushforward.derivedStructureSheaf Y)).obj ≅
      (DerivedCategory.homologyFunctor _ i).obj ((DerivedCategory.singleFunctor
        (projectiveSpaceOver n Y).Modules (-n)).obj (twistOver n Y (-(n : ℤ) - 1)))) := by
  obtain ⟨e⟩ :=
    ProjectiveSpace.nonempty_twistedInverseImage_derivedStructureSheaf_obj_iso_single n Y
  exact ⟨(DerivedCategory.homologyFunctor _ i).mapIso e⟩

/-- `p^×𝒪_Y` has no cohomology in the degrees other than `-n`. -/
theorem isZero_homology_twistedInverseImage {i : ℤ} (hi : i ≠ -n) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((twistedInverseImage (projectiveSpaceOver n Y ↘ Y)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (projectiveSpaceOver n Y ↘ Y))).obj
          (DerivedPushforward.derivedStructureSheaf Y)).obj) := by
  obtain ⟨e⟩ := nonempty_homology_twistedInverseImage_iso n Y i
  exact (DerivedCategory.isZero_homology_singleFunctor_obj_of_ne _ hi.symm).of_iso e

/-- The cohomology of `p^×𝒪_Y` in degree `-n` is `𝒪(-n-1)`. -/
theorem nonempty_homology_twistedInverseImage_iso_twistOver :
    Nonempty ((DerivedCategory.homologyFunctor _ (-n)).obj
      ((twistedInverseImage (projectiveSpaceOver n Y ↘ Y)
        (isQuasicoherent_homology_derivedPushforward_of_qcqs (projectiveSpaceOver n Y ↘ Y))).obj
          (DerivedPushforward.derivedStructureSheaf Y)).obj ≅ twistOver n Y (-(n : ℤ) - 1)) := by
  obtain ⟨e⟩ := nonempty_homology_twistedInverseImage_iso n Y (-n)
  exact ⟨e ≪≫ (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-n)).app _⟩

end Scheme

attribute [local instance 10000] HasDerivedCategory.standard

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  (n : ℕ) (T : BigFppfOver B S hS)
  [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)]

/-- Projective space over a scheme of the site is in the site. -/
theorem contains_projectiveSpaceOver :
    B.Contains (projectiveSpaceOver n ((BigFppfOver.toScheme B S hS).obj T)) :=
  have := isProper_projectiveSpaceOver n ((BigFppfOver.toScheme B S hS).obj T)
  have := QuasiCompact.compactSpace_of_compactSpace (projectiveSpaceOver n
    ((BigFppfOver.toScheme B S hS).obj T) ↘ (BigFppfOver.toScheme B S hS).obj T)
  (Scheme.size_le_of_locallyOfFiniteType (projectiveSpaceOver n
    ((BigFppfOver.toScheme B S hS).obj T) ↘ (BigFppfOver.toScheme B S hS).obj T)).trans_lt
      T.left.property

/-- Projective space `ℙⁿ_T` as an object of the site.  An abbreviation, so that its underlying
scheme is seen to be `projectiveSpaceOver`. -/
abbrev projectiveSpaceSite : BigFppfOver B S hS :=
  siteObject B S hS (contains_projectiveSpaceOver n T)
    ((projectiveSpaceOver n ((BigFppfOver.toScheme B S hS).obj T) ↘
      (BigFppfOver.toScheme B S hS).obj T) ≫ T.hom.hom)

/-- The projection `ℙⁿ_T ⟶ T` in the site. -/
def projectiveSpaceSiteHom : projectiveSpaceSite n T ⟶ T :=
  Over.homMk (ObjectProperty.homMk (projectiveSpaceOver n
    ((BigFppfOver.toScheme B S hS).obj T) ↘ (BigFppfOver.toScheme B S hS).obj T)) rfl

/-- For `T` quasi-compact, the morphism of schemes underlying the projection `ℙⁿ_T ⟶ T` in the site
is the structure morphism of projective space over the scheme `T`. -/
@[simp]
theorem projectiveSpaceSiteHom_left_hom :
    (projectiveSpaceSiteHom n T).left.hom =
      projectiveSpaceOver n ((BigFppfOver.toScheme B S hS).obj T) ↘
        (BigFppfOver.toScheme B S hS).obj T := rfl

omit [CompactSpace ((BigFppfOver.toScheme B S hS).obj T)] in
/-- The exact functor `ε^*` from the Zariski to the small étale site sends zero to zero. -/
private theorem isZero_representedZariskiPullback_obj
    {F : (representedSchemeRepresentedZariskiRingedToposHom B S hS T).Modules} (h : IsZero F) :
    IsZero ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T).obj F) :=
  (representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS T).map_isZero h

/-- **The right adjoint of the direct image for projective space** ([Stacks, Tag 0A9W]), on the
small étale site: for `T` affine, `p^×𝒪_T` is the pullback of `𝒪(-n-1)` to the small étale site,
placed in degree `-n`. -/
theorem nonempty_upperTimes_structure_iso
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (hp : IsQcqsHom (representedSpaceMap B S hS (projectiveSpaceSiteHom n T))) :
    Nonempty (((upperTimes (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) hp).obj
        (derivedStructureSheaf B S hS (representedSpace T).1 (representedSpace T).2)).obj ≅
      (DerivedCategory.singleFunctor _ (-n)).obj
          ((representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS
            (projectiveSpaceSite n T)).obj (twistOver n ((BigFppfOver.toScheme B S hS).obj T)
              (-(n : ℤ) - 1)))) := by
  have hYqc : IsQuasiCompactSpace B S hS (yoneda.obj T) :=
    isQuasiCompactSpace_yoneda_obj B S hS inferInstance
  let ω := (upperTimes (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) hp).obj
    (derivedStructureSheaf B S hS (representedSpace T).1 (representedSpace T).2)
  let e (i : ℤ) := C1764Prereq.homologyRightAdjointStructureSheafIso B.contains_terminal
    (projectiveSpaceSiteHom n T) hp.srcQc hp.srcQs hYqc hp.tgtQs i
  have hz (i : ℤ) (hi : i ≠ -n) : IsZero ((DerivedCategory.homologyFunctor _ i).obj ω.obj) :=
    (isZero_representedZariskiPullback_obj _ (isZero_homology_twistedInverseImage n
      ((BigFppfOver.toScheme B S hS).obj T) hi)).of_iso (e i)
  have : ω.obj.IsGE (-n) := (DerivedCategory.isGE_iff _ _).2 fun i hi ↦ hz i hi.ne
  have : ω.obj.IsLE (-n) := (DerivedCategory.isLE_iff _ _).2 fun i hi ↦ hz i hi.ne'
  obtain ⟨e₀⟩ := nonempty_homology_twistedInverseImage_iso_twistOver n
    ((BigFppfOver.toScheme B S hS).obj T)
  exact ⟨DerivedCategory.isoSingleFunctorOfHomologyIso _ (-n) (e (-n) ≪≫
    (representedZariskiModulePullbackRepresentedZariskiPullbackExact B S hS _).mapIso e₀)⟩

/-- Tensoring with `p^×𝒪_T` reflects zero objects, for the projection `p` of projective space over
an affine scheme `T`. -/
theorem isZero_of_isZero_tensorObj_upperTimes_projectiveSpace
    [IsAffine ((BigFppfOver.toScheme B S hS).obj T)]
    (hp : IsQcqsHom (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)))
    {F : D B S hS (representedSpace (projectiveSpaceSite n T))} (h : IsZero (tensorObj F
      ((upperTimes (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) hp).obj
        (derivedStructureSheaf B S hS (representedSpace T).1 (representedSpace T).2)).obj)) :
    IsZero F := by
  obtain ⟨e⟩ := nonempty_upperTimes_structure_iso n T hp
  have := DCAG.AlgebraicGeometry.ProjTwistTensorPow.isInvertibleModule_twistOver n
    ((BigFppfOver.toScheme B S hS).obj T) (-(n : ℤ) - 1)
  exact isZero_of_isZero_tensorObj_representedZariskiPullback (projectiveSpaceSite n T)
    (twistOver n ((BigFppfOver.toScheme B S hS).obj T) (-(n : ℤ) - 1)) (-n)
      (h.of_iso (((tensor _).obj F).mapIso e.symm))

/-- The projection of projective space is smooth and proper, on the small étale site. -/
theorem isSmooth_isProper_projectiveSpaceSiteHom :
    IsSmooth B S hS (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)).hom ∧
      IsProper B S hS (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)).hom :=
  ⟨(holdsOnEveryEtaleChart_yoneda_map_iff B S hS Smooth.isEtaleLocalOnSourceAndTarget
      (projectiveSpaceSiteHom n T)).2 (inferInstanceAs (Smooth (projectiveSpaceOver n
        ((BigFppfOver.toScheme B S hS).obj T) ↘ (BigFppfOver.toScheme B S hS).obj T))),
    isProper_yoneda_map B S hS (projectiveSpaceSiteHom n T) (isProper_projectiveSpaceOver n _)⟩

/-- The base change map `ℙⁿ_{T'} ⟶ ℙⁿ_T` along `t : T' ⟶ T`, in the site. -/
def projectiveSpaceSiteMap {T' : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T')] (t : T' ⟶ T) :
    projectiveSpaceSite n T' ⟶ projectiveSpaceSite n T :=
  Over.homMk
    (ObjectProperty.homMk (projectiveSpaceOverMap n ((BigFppfOver.toScheme B S hS).map t)))
    (by
      refine ObjectProperty.hom_ext _ ?_
      have h : (BigFppfOver.toScheme B S hS).map t ≫ T.hom.hom = T'.hom.hom :=
        congrArg (·.hom) (Over.w t)
      exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ T.hom.hom)
        (isPullback_projectiveSpaceOverMap n ((BigFppfOver.toScheme B S hS).map t)).w).trans
          ((Category.assoc _ _ _).trans (congrArg _ h))))

/-- For `T` and `T'` quasi-compact, the morphism of schemes underlying the base change map
`ℙⁿ_{T'} ⟶ ℙⁿ_T` in the site is the map of projective spaces induced by the morphism of schemes
underlying `t : T' ⟶ T`. -/
@[simp]
theorem projectiveSpaceSiteMap_left_hom {T' : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T')] (t : T' ⟶ T) :
    (projectiveSpaceSiteMap n T t).left.hom =
      projectiveSpaceOverMap n ((BigFppfOver.toScheme B S hS).map t) := rfl

/-- Projective space commutes with base change, in the site. -/
theorem isPullback_projectiveSpaceSiteMap {T' : BigFppfOver B S hS}
    [CompactSpace ((BigFppfOver.toScheme B S hS).obj T')] (t : T' ⟶ T) :
    IsPullback (projectiveSpaceSiteMap n T t) (projectiveSpaceSiteHom n T')
      (projectiveSpaceSiteHom n T) t :=
  IsPullback.of_map_of_faithful (BigFppfOver.toScheme B S hS)
    (isPullback_projectiveSpaceOverMap n ((BigFppfOver.toScheme B S hS).map t))

/-- Let `p : Q ⟶ Y` be the base change of the projection of projective space over a scheme `T` along
`h : Y ⟶ T`, with `Y` a Noetherian algebraic space.  Then tensoring with `p^×𝒪_Y` reflects zero
objects of `D_qc(Q)`. -/
theorem isZero_of_isZero_tensorObj_upperTimes_of_isPullback_projectiveSpace
    {Q Y : AlgebraicSpaces B S hS} {w : Q ⟶ representedSpace (projectiveSpaceSite n T)} {p : Q ⟶ Y}
    {h : Y ⟶ representedSpace T}
    (sq : IsPullback w p (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) h)
    (hYN : IsNoetherian B S hS B.contains_terminal Y.1) (hp : IsQcqsHom p) {F : D B S hS Q}
    (hF : AlgebraicSpace.Dqc Q F) (h₀ : IsZero (tensorObj F
      ((upperTimes p hp).obj (derivedStructureSheaf B S hS Y.1 Y.2)).obj)) : IsZero F := by
  obtain ⟨W, hsurj, haff, hN, hWN, -⟩ := exists_noetherian_chart Y hYN
  let T' := W.1.left
  let c : representedSpace T' ⟶ Y := ObjectProperty.homMk W.1.hom
  let t : T' ⟶ T := yoneda.preimage (c ≫ h).hom
  have ht : representedSpaceMap B S hS t = c ≫ h :=
    ObjectProperty.hom_ext _ (yoneda.map_preimage _)
  have : CompactSpace ((BigFppfOver.toScheme B S hS).obj T') := inferInstance
  let π' := representedSpaceMap B S hS (projectiveSpaceSiteHom n T')
  have hbig : IsPullback (representedSpaceMap B S hS (projectiveSpaceSiteMap n T t)) π'
      (representedSpaceMap B S hS (projectiveSpaceSiteHom n T)) (c ≫ h) := by
    rw [← ht]
    exact IsPullback.of_map_of_faithful (ObjectProperty.ι _)
      ((isPullback_projectiveSpaceSiteMap n T t).map yoneda)
  let k := sq.lift (representedSpaceMap B S hS (projectiveSpaceSiteMap n T t)) (π' ≫ c)
    (by rw [Category.assoc]; exact hbig.w)
  have hsq : IsPullback k π' p c := by
    refine IsPullback.of_right ?_ (sq.lift_snd _ _ _) sq
    rwa [sq.lift_fst]
  have hpp : IsProper B S hS p.hom := (isProper_isStableUnderBaseChange B S hS).of_isPullback sq
    (isSmooth_isProper_projectiveSpaceSiteHom n T).2
  have hπ' := isSmooth_isProper_projectiveSpaceSiteHom n T'
  have hQN := BaseChange.isNoetherianSpace_of_isProperHom p hYN hpp
  have hπ'q := isQcqsHom_of_isPullback hsq hp hWN.1 hWN.2.1
  exact isZero_of_isZero_tensorObj_upperTimes_of_isPullback hsq hp hπ'q hpp
    (isPerfect_of_isFlat_of_isLocallyOfFinitePresentation π' (isFlat_of_isSmooth B S hS _ hπ'.1)
      (isLocallyOfFinitePresentation_of_isSmooth B S hS hπ'.1)) hQN hYN hWN
    (isFlat_of_isEtale B S hS (isEtale_chartToSpace B S hS Y W)) hsurj
    (fun F _ hF ↦ isZero_of_isZero_tensorObj_upperTimes_projectiveSpace n T' hπ'q hF) hF h₀

end DCAG.Duality
