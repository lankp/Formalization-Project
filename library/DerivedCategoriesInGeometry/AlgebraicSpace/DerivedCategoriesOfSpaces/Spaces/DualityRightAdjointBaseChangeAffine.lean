/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityRightAdjointBaseChangeAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedPullbackTensorComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedPullback
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.GlobalDerivedHomBaseChangeIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.QcqsCompactGeneration
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.SmallEtaleDerivedPullbackSheafHomMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.QuasicoherentDerivedPushforwardGenerator
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityBaseChangeMap
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPullbackComparisonCanonical
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityPushforwardTraceCriterion
public import Preliminaries.Categories.Adjunction.InternalHomTraceBaseChange
public import Preliminaries.DerivedCategories.CompactGenerationAdjunction
public import Preliminaries.DerivedCategories.CompactObjects.WeakGeneratorIso
public import Preliminaries.HomologicalAlgebra.HEqCongr

/-!
# The derived pullback of derived internal Homs along an affine morphism

For an affine morphism `g : X' ⟶ X` the functor `Rg_*` reflects isomorphisms of `D_QCoh`. So
`Lg^* RHom(M, K) ⟶ RHom(Lg^* M, Lg^* K)` is an isomorphism if its direct image is.

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom`: the map is an
  isomorphism if `M` is perfect and `K` in `D_QCoh`.
* `isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent`: the map is an
  isomorphism if `M` is pseudo-coherent, `K` in `D^+_QCoh`, `Lg^* K` bounded below and
  `Rg_* 𝒪_{X'}` of finite Tor dimension.
* `AlgebraicGeometry.Space.smallEtalePushforwardTrace_baseChange`: the trace map on derived internal
  Homs is compatible with base change.

## References

* [Stacks Project, Tag 0E5I](https://stacks.math.columbia.edu/tag/0E5I)
* [Stacks Project, Tag 0E4R](https://stacks.math.columbia.edu/tag/0E4R)
* [Stacks Project, Tag 0E57](https://stacks.math.columbia.edu/tag/0E57)
* [Stacks Project, Tag 08JF](https://stacks.math.columbia.edu/tag/08JF)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

/- `SheafOfModules.hasBinBiprod`, imported on the base, makes instance search for the binary
biproducts of these categories of modules stall on a universe constraint. -/
attribute [-instance] SheafOfModules.hasBinBiprod

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- The functor `Rf_*` on `D_QCoh` reflects isomorphisms for an affine morphism `f`. -/
theorem reflectsIsomorphisms_quasicoherentDerivedPushforward_of_isAffineHom
    {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y) (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom) (hf : IsAffineHom B S hS f.hom) :
    (quasicoherentDerivedPushforward B S hS f hfqc hfqs).ReflectsIsomorphisms := by
  refine ⟨fun {A A'} φ hφ => ?_⟩
  obtain ⟨Z, g, k, mem⟩ := Pretriangulated.distinguished_cocone_triangle φ
  have hT := (quasicoherentDerivedPushforward B S hS f hfqc hfqs).map_distinguished _ mem
  have h₃ : IsZero ((quasicoherentDerivedPushforward B S hS f hfqc hfqs).obj Z) :=
    (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ hT).2 hφ
  exact (Pretriangulated.Triangle.isZero₃_iff_isIso₁ _ mem).1
    ((isZero_quasicoherentDerivedPushforward_obj_iff_of_isAffineHom f hfqc hfqs hf Z).1 h₃)

/-- Let `g` be affine. If `Rg_*` of the map `Lg^* RHom(M, K) ⟶ RHom(Lg^* M, Lg^* K)` is an
isomorphism, then so is the map. -/
private theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_derivedPushforward_map
    {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (hg : IsAffineHom B S hS g.hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hH : QcohDerived B S hS X (((smallEtaleDerivedSheafHom B S hS X).obj (op M)).obj K))
    (ht : QcohDerived B S hS X' (((smallEtaleDerivedSheafHom B S hS X').obj
      (op ((smallEtaleDerivedModulePullback B S hS g).obj M))).obj
      ((smallEtaleDerivedModulePullback B S hS g).obj K)))
    (h : IsIso ((derivedPushforward (X := smallEtaleRingedTopos B S hS X')
      (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS g)).map
        (smallEtaleDerivedPullbackSheafHomMap g M K))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap g M K) := by
  have hgqc := isQuasiCompact_of_isAffineHom_hom g hg
  have hgqs := isQuasiSeparated_of_isAffineHom_hom g hg
  have hs : QcohDerived B S hS X' ((smallEtaleDerivedModulePullback B S hS g).obj
      (((smallEtaleDerivedSheafHom B S hS X).obj (op M)).obj K)) :=
    derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g _ hH
  let φ : (⟨_, hs⟩ : QuasicoherentDerivedCategory.{u, u} B S hS X'.1 X'.2) ⟶ ⟨_, ht⟩ :=
    ObjectProperty.homMk (smallEtaleDerivedPullbackSheafHomMap g M K)
  have : IsIso ((QcohDerived B S hS X).ι.map
      ((quasicoherentDerivedPushforward B S hS g hgqc hgqs).map φ)) := h
  have := isIso_of_reflects_iso ((quasicoherentDerivedPushforward B S hS g hgqc hgqs).map φ)
    (QcohDerived B S hS X).ι
  have := reflectsIsomorphisms_quasicoherentDerivedPushforward_of_isAffineHom g hgqc hgqs hg
  have := isIso_of_reflects_iso φ (quasicoherentDerivedPushforward B S hS g hgqc hgqs)
  exact (inferInstance : IsIso ((QcohDerived B S hS X').ι.map φ))

/-- Let `g : X' ⟶ X` be affine, `M` perfect and `K` in `D_QCoh(𝒪_X)`. Then `Lg^* RHom(M, K) ⟶
RHom(Lg^* M, Lg^* K)` is an isomorphism. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom {X X' : AlgebraicSpaces B S hS}
    (g : X' ⟶ X) (hg : IsAffineHom B S hS g.hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hM : RingedSite.IsPerfect (smallEtaleRingedSite B S hS X.1 X.2) M)
    (hK : QcohDerived B S hS X K) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap g M K) := by
  have hgqc := isQuasiCompact_of_isAffineHom_hom g hg
  have hgqs := isQuasiSeparated_of_isAffineHom_hom g hg
  have hH := qcohDerived_smallEtaleDerivedSheafHom X M K (Or.inr ⟨hM, hK⟩)
  have h := isIso_derivedPushforward_map_smallEtaleDerivedPullbackSheafHomMap g hgqc hgqs M K hH hK
    (isIso_leftTensorHomDiagonal_of_model X _ M K (by
      rw [← RingedSite.derivedTensorHomDiagonal_eq_leftTensorHomDiagonal]
      exact isIso_derivedTensorHomDiagonal_of_isPerfect B S hS X.1 X.2 _ _ _
        (isPerfect_smallEtaleModelDerivedEquivalence_functor_obj B S hS X M hM)))
  have ht : QcohDerived B S hS X' (((smallEtaleDerivedSheafHom B S hS X').obj
      (op ((smallEtaleDerivedModulePullback B S hS g).obj M))).obj
      ((smallEtaleDerivedModulePullback B S hS g).obj K)) :=
    qcohDerived_smallEtaleDerivedSheafHom X' _ _
      (Or.inr ⟨isPerfect_smallEtaleDerivedModulePullback g M hM,
        derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g K hK⟩)
  exact isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_derivedPushforward_map g hg M K hH ht h

/-- Let `g : X' ⟶ X` be affine with `Rg_* 𝒪_{X'}` of finite Tor dimension, `M` pseudo-coherent, `K`
in `D^+_QCoh(𝒪_X)` and `Lg^* K` bounded below. Then `Lg^* RHom(M, K) ⟶ RHom(Lg^* M, Lg^* K)` is an
isomorphism. -/
theorem isIso_smallEtaleDerivedPullbackSheafHomMap_of_isAffineHom_of_isPseudoCoherent
    {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X) (hg : IsAffineHom B S hS g.hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hM : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) M)
    (hK : DerivedCategoryB.derivedCategoryBPlus
          (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) K)
    (hgK : DerivedCategoryB.IsBoundedBelow ((smallEtaleDerivedModulePullback B S hS g).obj K))
    (hfin : DCAG.SheafOfModules.DerivedTensorProduct.HasFiniteTorDimension
      (DCAG.SheafOfModules.canonicalDerivedTensorProduct
        (smallEtaleModelRingedSite B S hS X.1 X.2))
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS X')
          (Y := smallEtaleRingedTopos B S hS X) (smallEtaleRingedToposHom B S hS g)).obj
            (structureDerived X')))) :
    IsIso (smallEtaleDerivedPullbackSheafHomMap g M K) := by
  have hgqc := isQuasiCompact_of_isAffineHom_hom g hg
  have hgqs := isQuasiSeparated_of_isAffineHom_hom g hg
  have hH := qcohDerived_smallEtaleDerivedSheafHom X M K (Or.inl ⟨hM, hK⟩)
  have h := isIso_derivedPushforward_map_smallEtaleDerivedPullbackSheafHomMap g hgqc hgqs M K hH
    hK.2 (isIso_leftTensorHomDiagonal_of_model X _ M K (by
      rw [← RingedSite.derivedTensorHomDiagonal_eq_leftTensorHomDiagonal]
      exact isIso_derivedTensorHomDiagonal_of_isPseudoCoherent B S hS X.1 X.2 _ _ _
        (isPseudoCoherent_smallEtaleModelDerivedEquivalence_functor_obj B S hS X M hM)
        (isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj B S hS X K hK.1) hfin))
  have ht : QcohDerived B S hS X' (((smallEtaleDerivedSheafHom B S hS X').obj
      (op ((smallEtaleDerivedModulePullback B S hS g).obj M))).obj
      ((smallEtaleDerivedModulePullback B S hS g).obj K)) :=
    qcohDerived_smallEtaleDerivedSheafHom X' _ _
      (Or.inl ⟨isPseudoCoherent_smallEtaleDerivedModulePullback g M hM,
        ⟨hgK, derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g K hK.2⟩⟩)
  exact isIso_smallEtaleDerivedPullbackSheafHomMap_of_isIso_derivedPushforward_map g hg M K hH ht h

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X} (sq : IsPullback g' f' f g)
  (hXqc : IsQuasiCompactSpace B S hS X.1) (hXqs : IsAbsolutelyQuasiSeparated B S hS X.1)
  (hYqs : IsAbsolutelyQuasiSeparated B S hS Y.1)
  (hY'qc : IsQuasiCompactSpace B S hS Y'.1) (hY'qs : IsAbsolutelyQuasiSeparated B S hS Y'.1)
  (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)

/-- The map `Lg^* RHom(M, K) ⟶ RHom(Lg^* M, Lg^* K)` is the general map for a monoidal functor
between closed categories. -/
theorem smallEtaleDerivedPullbackSheafHomMap_eq {X X' : AlgebraicSpaces B S hS} (g : X' ⟶ X)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    smallEtaleDerivedPullbackSheafHomMap g M K =
      PullbackInternalHom.pullbackHomMap (smallEtaleDerivedTensor B S hS X)
        (smallEtaleDerivedTensor B S hS X') (smallEtaleDerivedPullbackTensorIso g)
        (smallEtaleDerivedSheafHom B S hS X) (smallEtaleDerivedSheafHom B S hS X')
        (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
        (smallEtaleDerivedTensorSheafHomAdjunction B S hS X') M K := by
  rw [smallEtaleDerivedPullbackSheafHomMap_eq_homEquiv_counit]
  unfold PullbackInternalHom.pullbackHomMap
  congr 1

include sq hXqc hXqs hYqs hTor in
/-- The base change map `Lg^* Rf_* M ⟶ Rf'_* Lg'^* M` of a Tor independent cartesian square is an
isomorphism for `M` in `D_QCoh(𝒪_X)`. -/
theorem isIso_smallEtaleDerivedModuleBaseChangeMap_of_torIndependent
    (M : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w M.obj) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent B S hS f g f' g' sq
    (isQuasiCompact_of_isQuasiCompactSpace B S hS Y.2 hYqs hXqc f.hom)
    (isQuasiSeparated_of_isAbsolutelyQuasiSeparated_source B S hS X.2 hXqs f.hom) hTor M.obj
    M.property

/-- The trace map `Rf_* RHom(M, a(K)) ⟶ RHom(Rf_* M, K)` is compatible with the base change maps of
a Tor independent cartesian square. -/
theorem smallEtalePushforwardTrace_baseChange
    (M : QuasicoherentDerivedCategory.{u, u} B S hS X.1 X.2)
    (K : QuasicoherentDerivedCategory.{u, u} B S hS Y.1 Y.2) :
    haveI := isIso_smallEtaleDerivedModuleBaseChangeMap_of_torIndependent sq hXqc hXqs hYqs
      hTor M
    DCAG.CategoryTheory.BaseChange.map (smallEtaleDerivedModuleAdjunction B S hS f)
        (smallEtaleDerivedModuleAdjunction B S hS f')
        (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
        (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
        (((smallEtaleDerivedSheafHom B S hS X).obj (op M.obj)).obj
          ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj) ≫
      (derivedModulePushforward B S hS f').map
        (PullbackInternalHom.pullbackHomMap (smallEtaleDerivedTensor B S hS X)
            (smallEtaleDerivedTensor B S hS X') (smallEtaleDerivedPullbackTensorIso g')
            (smallEtaleDerivedSheafHom B S hS X) (smallEtaleDerivedSheafHom B S hS X')
            (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
            (smallEtaleDerivedTensorSheafHomAdjunction B S hS X') M.obj
            ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj) ≫
      (derivedModulePushforward B S hS f').map
          (((smallEtaleDerivedSheafHom B S hS X').obj
            (op ((smallEtaleDerivedModulePullback B S hS g').obj M.obj))).map
            (((quasicoherentDerivedRightAdjointBaseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs
              hTor).app K).hom : (smallEtaleDerivedModulePullback B S hS g').obj
                ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj ⟶ _)) ≫
      InternalHomTrace.pushforwardTrace (smallEtaleDerivedModuleAdjunction B S hS f')
        (smallEtaleDerivedTensor B S hS X') (smallEtaleDerivedTensor B S hS Y')
        (smallEtaleDerivedPullbackTensorIso f').hom (smallEtaleDerivedSheafHom B S hS X')
        (smallEtaleDerivedSheafHom B S hS Y') (smallEtaleDerivedTensorSheafHomAdjunction B S hS X')
        (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y')
        ((smallEtaleDerivedModulePullback B S hS g').obj M.obj)
        (((squareAdjF' sq hXqc hXqs hYqs hY'qc hY'qs).counit.app
          ((quasicoherentDerivedModulePullback g).obj K)).hom :
            _ ⟶ (smallEtaleDerivedModulePullback B S hS g).obj K.obj) ≫
      (InternalHomTrace.internalHomPrecompIso (smallEtaleDerivedTensor B S hS Y')
        (smallEtaleDerivedSheafHom B S hS Y') (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y')
        (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w M.obj))).hom.app
          ((smallEtaleDerivedModulePullback B S hS g).obj K.obj) =
      (smallEtaleDerivedModulePullback B S hS g).map
          (InternalHomTrace.pushforwardTrace (smallEtaleDerivedModuleAdjunction B S hS f)
            (smallEtaleDerivedTensor B S hS X) (smallEtaleDerivedTensor B S hS Y)
            (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedSheafHom B S hS X)
            (smallEtaleDerivedSheafHom B S hS Y)
            (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
            (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y) M.obj
            ((squareAdjF hXqc hXqs hYqs).counit.app K).hom) ≫
        PullbackInternalHom.pullbackHomMap (smallEtaleDerivedTensor B S hS Y)
          (smallEtaleDerivedTensor B S hS Y') (smallEtaleDerivedPullbackTensorIso g)
          (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedSheafHom B S hS Y')
          (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y)
          (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y')
          ((derivedModulePushforward B S hS f).obj M.obj) K.obj := by
  have := isIso_smallEtaleDerivedModuleBaseChangeMap_of_torIndependent sq hXqc hXqs hYqs hTor M
  have hL := congrArg InducedCategory.Hom.hom
    (quasicoherentDerivedRightAdjointBaseChangeMap_trace sq hXqc hXqs hYqs hY'qc hY'qs hTor K)
  rw [ObjectProperty.FullSubcategory.comp_hom, ObjectProperty.FullSubcategory.comp_hom] at hL
  have h := InternalHomTrace.pushforwardTrace_baseChange
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    (smallEtaleDerivedTensor B S hS Y) (smallEtaleDerivedTensor B S hS X)
    (smallEtaleDerivedTensor B S hS Y') (smallEtaleDerivedTensor B S hS X')
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
    (smallEtaleDerivedPullbackTensorIso g) (smallEtaleDerivedPullbackTensorIso g')
    (smallEtaleDerivedSheafHom B S hS Y) (smallEtaleDerivedSheafHom B S hS X)
    (smallEtaleDerivedSheafHom B S hS Y') (smallEtaleDerivedSheafHom B S hS X')
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y)
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X)
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS Y')
    (smallEtaleDerivedTensorSheafHomAdjunction B S hS X') M.obj
    ((quasicoherentDerivedRightAdjoint f hXqc hXqs hYqs).obj K).obj
    ((squareAdjF hXqc hXqs hYqs).counit.app K).hom
    ((quasicoherentDerivedRightAdjointBaseChangeMap sq hXqc hXqs hYqs hY'qc hY'qs
      hTor).app K).hom
    ((squareAdjF' sq hXqc hXqs hYqs hY'qc hY'qs).counit.app
      ((quasicoherentDerivedModulePullback g).obj K)).hom hL
    (asIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w M.obj)) rfl
    (tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w _ _)
  refine Eq.trans ?_ (h.trans ?_)
  · exact eq_of_heq (by heq_congr)
  · rfl

end Square

end AlgebraicGeometry.Space

end
