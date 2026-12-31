/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/DualityRightAdjointBaseChangeAffineTorDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.HasFiniteTorDimension
public import DerivedCategoriesInGeometry.AlgebraicSpace.DualityForSpaces.Spaces.DualityRightAdjointBaseChangeAffineIso
public import Preliminaries.DerivedCategories.HomotopyCategory.HomComplexFromSingle
public import Preliminaries.Injectives.Ext.SpectralSequenceIntoFunctoriality

/-!
# Base change for the right adjoint along a morphism of finite Tor dimension

## Main results

* `hasFiniteTorDimensionRingHom_of_hasFiniteTorDimension_representedSpaceMap`: a morphism of affine
  schemes of finite Tor dimension has a ring map of finite Tor dimension.
* `isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimension`: the right
  adjoint of the derived direct image of a proper morphism to a Noetherian affine scheme commutes
  with base change along a Tor independent morphism of finite Tor dimension, on complexes that are
  bounded below.

## References

* [Stacks Project, Tag 0E5I](https://stacks.math.columbia.edu/tag/0E5I)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [local instance] HasDerivedCategory.standard
attribute [local instance 20000] AddCommGrpCat.FilteredColimits.forget_preservesFilteredColimits
attribute [local instance 5000] SmallEtale.instHasSheafify SmallEtale.instWEqualsLocallyBijective

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A morphism of affine schemes of finite Tor dimension is given by a ring map of finite Tor
dimension. -/
theorem hasFiniteTorDimensionRingHom_of_hasFiniteTorDimension_representedSpaceMap
    {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g₀ : U' ⟶ U)
    (hg : AlgebraicGeometry.Space.HasFiniteTorDimension (representedSpaceMap B S hS g₀)) :
    HasFiniteTorDimensionRingHom (representedAffineCommRingCatHom B S hS g₀).hom :=
  hg.hasFiniteTorDimensionRingHom U U' (𝟙 _) (𝟙 _) g₀
    (isEtale_of_isIso B S hS (𝟙 (yoneda.obj U)))
    (isEtale_of_isIso B S hS (𝟙 (yoneda.obj U')))
    (by rw [Category.comp_id, Category.id_comp])


/-- Let `g : U' ⟶ U` be a morphism of affine schemes of finite Tor dimension, with `U` Noetherian.
Let `f : X ⟶ U` be proper, with `X` and `U'` Tor independent over `U`. Then `L(g')^* a(K) ⟶ a'(Lg^*
K)` is an isomorphism for every bounded below `K` in `D_QCoh(𝒪_U)`. -/
@[stacks 0E5I "(3)"]
theorem isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimension
    {U' U : BigFppfOver B S hS} [IsAffine ((BigFppfOver.toScheme B S hS).obj U)]
    [IsAffine ((BigFppfOver.toScheme B S hS).obj U')] (g₀ : U' ⟶ U)
    {X X' : AlgebraicSpaces B S hS} {f : X ⟶ ⟨yoneda.obj U, isAlgebraicSpace_yoneda B S hS U⟩}
    {f' : X' ⟶ ⟨yoneda.obj U', isAlgebraicSpace_yoneda B S hS U'⟩} {g' : X' ⟶ X}
    (sq : IsPullback g' f' f (representedSpaceMap B S hS g₀)) (hf : IsProper B S hS f.hom)
    (hY : IsNoetherian B S hS (yoneda.obj U))
    (hTor : TorIndependent X.2 (isAlgebraicSpace_yoneda B S hS U')
      (isAlgebraicSpace_yoneda B S hS U) f.hom (representedSpaceMap B S hS g₀).hom)
    (hg : AlgebraicGeometry.Space.HasFiniteTorDimension (representedSpaceMap B S hS g₀))
    (K : QuasicoherentDerivedCategory.{u, u} B S hS (yoneda.obj U)
      (isAlgebraicSpace_yoneda B S hS U))
    (hK : DerivedCategoryB.IsBoundedBelow K.obj) :
    IsIso ((quasicoherentDerivedRightAdjointBaseChangeMap sq
      (isQuasiCompactSpace_of_isQuasiCompact_hom_of_isAffineSpace B S hS f hf.2.1.2
        (isAffineSpace_yoneda B S hS U inferInstance))
      (isAbsolutelyQuasiSeparated_of_isQuasiSeparated_hom_of_isAffineSpace B S hS f
        (isQuasiSeparated_of_isSeparated B S hS hf.1) (isAffineSpace_yoneda B S hS U inferInstance))
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
        (isAffineSpace_yoneda B S hS U inferInstance))
      (isAffineSpace_yoneda B S hS U' inferInstance).isQuasiCompactSpace
      (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS
        (isAffineSpace_yoneda B S hS U' inferInstance)) hTor).app K) :=
  isIso_quasicoherentDerivedRightAdjointBaseChangeMap_app_of_hasFiniteTorDimensionRingHom g₀
    sq hf hY hTor (hasFiniteTorDimensionRingHom_of_hasFiniteTorDimension_representedSpaceMap g₀ hg)
    K hK

end AlgebraicGeometry.Space

end
