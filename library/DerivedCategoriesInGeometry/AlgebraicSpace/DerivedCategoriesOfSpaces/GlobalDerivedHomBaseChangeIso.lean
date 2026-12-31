/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/GlobalDerivedHomBaseChangeIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompactYoneda
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparatedTfae
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedSheafHomQuasicoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedTensorHomDiagonal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.GlobalDerivedHomBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleLeftTensorHomDiagonal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelPseudoCoherent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtalePushforwardStructureFiniteTorDimension
public import Preliminaries.CohomologyOfSheaves.InternalHom.DerivedTensorDualGlobalFunctoriality
public import Preliminaries.CohomologyOnSites.InternalHom.DerivedTensorHomDiagonalLeftTensor

/-!
# Base change of the derived Hom of a pseudo-coherent complex

Let `g : S' ⟶ S` be a morphism of affine schemes with rings `R ⟶ R'` and `X` a quasi-compact
quasi-separated algebraic space over `S` that is Tor independent of `S'`. There is a map
`RHom(M, K) ⊗ R' ⟶ RHom(L(g')^* M, L(g')^* K)`.

## Main results

* `AlgebraicGeometry.Space.isIso_globalDerivedHomBaseChangeMap_of_isPseudoCoherent`: the map is an
  isomorphism if `M` is pseudo-coherent, `K` bounded below with quasi-coherent cohomology and `R'`
  of finite Tor dimension over `R`.

## References

* [Stacks Project, Tag 0E4S](https://stacks.math.columbia.edu/tag/0E4S)
* [Stacks Project, Tag 0E4Q](https://stacks.math.columbia.edu/tag/0E4Q)
* [Stacks Project, Tag 0A8A](https://stacks.math.columbia.edu/tag/0A8A)
-/

/- Instances that come into scope here only through the base versions of imported modules,
and that would change the elaboration below (universe joins, the small model of `D(R)`). -/
attribute [-instance] SheafOfModules.hasBinBiprod

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U' U : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]

variable {X X' : AlgebraicSpaces B S hS} (g : U' ⟶ U)
  (f : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)
  (f' : X' ⟶ ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩) (g' : X' ⟶ X)

/-- The base change of a morphism of affine schemes is quasi-compact and quasi-separated. -/
theorem isQuasiCompact_isQuasiSeparated_of_isPullback_affine
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g)) :
    IsQuasiCompact B S hS g'.hom ∧ IsQuasiSeparated B S hS g'.hom := by
  have sqh := AlgebraicSpaces.isPullback_hom B S hS sq
  have hgqc : IsQuasiCompact B S hS (representedSpaceMap B S hS g).hom :=
    isQuasiCompact_yoneda_map B S hS g inferInstance
  have hgqs : IsQuasiSeparated B S hS (representedSpaceMap B S hS g).hom :=
    isQuasiSeparated_of_isSeparated B S hS ((isSeparated_yoneda_map_iff B S hS g).2
      (_root_.AlgebraicGeometry.IsSeparated.of_isAffineHom _))
  exact ⟨isQuasiCompact_of_isPullback B S hS sqh.flip hgqc,
    isQuasiSeparated_of_isPullback B S hS sqh.flip hgqs⟩

/-- Let `g : S' ⟶ S` be a morphism of affine schemes with rings `R ⟶ R'` of finite Tor dimension,
and `X` quasi-compact and quasi-separated over `S` and Tor independent of `S'`. For `M` in `D(𝒪_X)`
pseudo-coherent and `K` in `D^+_QCoh(𝒪_X)`, the map `RHom(M, K) ⊗ R' ⟶ RHom(L(g')^* M, L(g')^* K)`
is an isomorphism. -/
@[stacks 0E4S "case (2): M pseudo-coherent, K in D^+_QCoh, R' of finite tor dimension over R"]
theorem isIso_globalDerivedHomBaseChangeMap_of_isPseudoCoherent
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g))
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hTor : TorIndependent X.2 (isAlgebraicSpace_yoneda B S hS U')
      (isAlgebraicSpace_yoneda B S hS U) f.hom (representedSpaceMap B S hS g).hom)
    (hR' : AlgebraicGeometry.HasFiniteTorDimensionRingHom
      (representedAffineCommRingCatHom B S hS g).hom)
    (M K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hM : RingedSite.IsPseudoCoherent (smallEtaleRingedSite B S hS X.1 X.2) M)
    (hK : DerivedCategoryB.derivedCategoryBPlus
          (A := SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))
          (SheafOfModules.isQuasicoherentOnSite.{u + 1, u, u, u}
            ((DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O))) K) :
    IsIso (globalDerivedHomBaseChangeMap B S hS g f f' g' sq.w M K) := by
  have hH := qcohDerived_smallEtaleDerivedSheafHom X M K (Or.inl ⟨hM, hK⟩)
  obtain ⟨hg'qc, hg'qs⟩ := isQuasiCompact_isQuasiSeparated_of_isPullback_affine B S hS g f f' g' sq
  refine isIso_globalDerivedHomBaseChangeMap_of_isIso_derivedPushforward B S hS g f f' g' sq hfqc
    hfqs hTor M K hH ?_
  refine isIso_derivedPushforward_map_smallEtaleDerivedPullbackSheafHomMap g' hg'qc hg'qs M K hH
    hK.2 (isIso_leftTensorHomDiagonal_of_model X _ M K ?_)
  rw [← RingedSite.derivedTensorHomDiagonal_eq_leftTensorHomDiagonal]
  exact isIso_derivedTensorHomDiagonal_of_isPseudoCoherent B S hS X.1 X.2 _ _ _
    (isPseudoCoherent_smallEtaleModelDerivedEquivalence_functor_obj B S hS X M hM)
    (isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj B S hS X K hK.1)
    (hasFiniteTorDimension_canonical_smallEtaleModel_derivedPushforward_structureDerived B S hS
      g f f' g' sq hTor hR')

end AlgebraicGeometry.Space

end
