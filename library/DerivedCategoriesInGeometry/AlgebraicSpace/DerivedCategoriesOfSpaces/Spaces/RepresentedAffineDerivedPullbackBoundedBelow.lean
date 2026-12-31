/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RepresentedAffineDerivedPullbackBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ReducedSingleton
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.LocallyBoundedBelow
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.RepresentedAffineDerivedPushforward
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtalePushforwardStructureFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackTensorCoherence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleModelPseudoCoherent
public import Preliminaries.CohomologyOnSites.TorAmplitude.BoundedBelowTensor

/-!
# The derived pullback along a morphism of affine schemes of finite Tor dimension

Let `g : U' ⟶ U` be a morphism of affine schemes such that the ring of `U'` has finite Tor dimension
over that of `U`. For `K` bounded below, `Rg_* Lg^* K ≅ Rg_* 𝒪_{U'} ⊗^L K` is bounded below, and
hence so is `Lg^* K`.

## Main results

* `isZero_homology_of_isZero_homology_derivedModulePushforward_representedSpaceMap`: if `H^i(Rg_* F)
  = 0`, then `H^i(F) = 0`.
* `isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap`: if `K` is bounded below,
  then so is `Lg^* K`.

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

/- Instances that come into scope here only through the base versions of imported modules,
and that would change the elaboration below (universe joins, the small model of `D(R)`). -/
attribute [-instance] SheafOfModules.hasBinBiprod

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {U' U : BigFppfOver B S hS}
  [IsAffine ((BigFppfOver.toScheme B S hS).obj U)] [IsAffine ((BigFppfOver.toScheme B S hS).obj U')]
  (g : U' ⟶ U)

/-- Let `g : U' ⟶ U` be a morphism of affine schemes and `F` in `D_QCoh(𝒪_{U'})`. If `H^i(Rg_* F) =
0`, then `H^i(F) = 0`. -/
theorem isZero_homology_of_isZero_homology_derivedModulePushforward_representedSpaceMap
    (F : DerivedCategory (Modules.{u, u} B S hS (yoneda.obj U')
      (isAlgebraicSpace_yoneda B S hS U')))
    (hF : QcohDerived B S hS ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩ F) (i : ℤ)
    (h : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((derivedModulePushforward B S hS (representedSpaceMap B S hS g)).obj F))) :
    IsZero ((DerivedCategory.homologyFunctor _ i).obj F) := by
  have hg := isAffineHom_representedSpaceMap B S hS g
  let M := (representedAffineDerivedSections B S hS U').obj F
  have := isIso_representedAffineDerivedAdjunction_counit_app B S hS U' F hF
  let c : (representedAffineDerivedAssociated B S hS U').obj M ≅ F :=
    asIso ((representedAffineDerivedAdjunction B S hS U').counit.app F)
  have hT := isIso_representedAffineTransportUnit B S hS g hg M
  let t := @asIso _ _ _ _ (representedAffineTransportUnit B S hS g M) hT
  -- `H^i(Φ_R(M|_R)) = 0`
  have h₁ : IsZero ((DerivedCategory.homologyFunctor _ i).obj
      ((representedAffineDerivedAssociated B S hS U).obj
        ((ModuleCat.restrictScalars
          (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategory.obj M))) :=
    h.of_iso ((DerivedCategory.homologyFunctor _ i).mapIso
      (t ≪≫ (derivedModulePushforward B S hS (representedSpaceMap B S hS g)).mapIso c))
  have h₂ := (isZero_representedAffineAssociated_obj_iff B S hS U _).1
    (h₁.of_iso (((representedAffineAssociated B S hS U).mapDerivedCategoryHomologyIso i).app
      _).symm)
  have h₃ : IsZero ((ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom).obj
      ((DerivedCategory.homologyFunctor _ i).obj M)) :=
    h₂.of_iso (((ModuleCat.restrictScalars
      (representedAffineCommRingCatHom B S hS g).hom).mapDerivedCategoryCompHomologyFunctorIso
        i).app M).symm
  have h₄ : IsZero ((DerivedCategory.homologyFunctor _ i).obj M) := by
    rw [IsZero.iff_id_eq_zero] at h₃ ⊢
    apply (ModuleCat.restrictScalars (representedAffineCommRingCatHom B S hS g).hom).map_injective
    rwa [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_zero]
  exact (isZero_homology_iff_representedAffineDerivedSections U' F hF i).2 h₄

/-- An object of `D(𝒪_X)` is bounded below if its image in the derived category of the small model
of the étale site is. -/
theorem isBoundedBelow_of_isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj
    (X : AlgebraicSpaces B S hS)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hK : DerivedCategoryB.IsBoundedBelow
      ((smallEtaleModelDerivedEquivalence B S hS X).functor.obj K)) :
    DerivedCategoryB.IsBoundedBelow K := by
  obtain ⟨n₀, hn₀⟩ := hK
  refine ⟨n₀, fun n hn => ?_⟩
  have h := ((DCAG.PseudoCoherence.mapDerivedCategoryCompHomologyFunctorIso
    (smallEtaleModelModulesEquivalence B S hS X).functor n).app K).isZero_iff.mp (hn₀ n hn)
  exact (((smallEtaleModelModulesEquivalence B S hS X).inverse.map_isZero h)).of_iso
    ((smallEtaleModelModulesEquivalence B S hS X).unitIso.app _)

/-- Let `g : U' ⟶ U` be a morphism of affine schemes whose ring map has finite Tor dimension, and
`K` in `D_QCoh(𝒪_U)` bounded below. Then `Lg^* K` is bounded below. -/
theorem isBoundedBelow_smallEtaleDerivedModulePullback_representedSpaceMap
    (hR : HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g).hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS
      ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩)))
    (hK : QcohDerived B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ K)
    (hKb : DerivedCategoryB.IsBoundedBelow K) :
    DerivedCategoryB.IsBoundedBelow
      ((smallEtaleDerivedModulePullback B S hS (representedSpaceMap B S hS g)).obj K) := by
  have hg := isAffineHom_representedSpaceMap B S hS g
  have hfin := hasFiniteTorDimension_derivedPushforward_structureDerived_representedSpaceMap
    B S hS g hR
  have hfinM := hasFiniteTorDimension_smallEtaleModelDerivedEquivalence_functor_obj B S hS
    ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ _
    (DCAG.SheafOfModules.canonicalDerivedTensorProduct
      (smallEtaleModelRingedSite B S hS (yoneda.obj U) (isAlgebraicSpace_yoneda B S hS U))) _ hfin
  have hbM :=
    DCAG.SheafOfModules.DerivedTensorProduct.isBoundedBelow_tensor_of_hasFiniteTorDimension
      _ _ _ hfinM (isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj B S hS _ K hKb)
  have hb := isBoundedBelow_of_isBoundedBelow_smallEtaleModelDerivedEquivalence_functor_obj B S hS
    ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩ _ (DerivedCategoryB.isBoundedBelow_of_iso
      ((smallEtaleModelDerivedTensorIso B S hS ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩).app
        ((derivedModulePushforward B S hS (representedSpaceMap B S hS g)).obj
          (structureDerived ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩), K)).symm hbM)
  have hPF := isIso_smallEtaleProjectionFormulaMap B S hS (f := representedSpaceMap B S hS g)
    (isQuasiCompact_of_isAffineHom_hom _ hg) (isQuasiSeparated_of_isAffineHom_hom _ hg)
    (structureDerived ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩)
    (qcohDerived_singleFunctor_structureModule (X := yoneda.obj U')
      (hX := isAlgebraicSpace_yoneda B S hS U')) K hK
  obtain ⟨n, hn⟩ := DerivedCategoryB.isBoundedBelow_of_iso
    (@asIso _ _ _ _ _ hPF ≪≫ (derivedModulePushforward B S hS (representedSpaceMap B S hS g)).mapIso
      ((smallEtaleDerivedTensorLeftUnitor _).app _)) hb
  exact ⟨n, fun i hi =>
    isZero_homology_of_isZero_homology_derivedModulePushforward_representedSpaceMap B S hS g _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ _ K hK) i (hn i hi)⟩

end AlgebraicGeometry.Space

end
