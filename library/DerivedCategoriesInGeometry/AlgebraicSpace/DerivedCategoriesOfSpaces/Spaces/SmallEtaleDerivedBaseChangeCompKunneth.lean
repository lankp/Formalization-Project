/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedBaseChangeCompKunneth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierEtaleEquiv.IdealDescent
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.EffectiveCartierPullbackCriteria
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Descent.Germ.LocalRingProperty
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardReflectsIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeComp
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedTorIndependentBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import Preliminaries.Categories.Adjunction.KunnethBaseChange
public import Preliminaries.CohomologyOfSheaves.KFlat.SequentialColimits
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality
public import Preliminaries.CohomologyOnSites.DerivedTensor.ResolutionByExtensionsByZero
public import Preliminaries.DerivedCategories.DerivedCategory.ExistsKInjectiveResolution
public import Preliminaries.ModulesOnSites.LocallyBijective
public import Preliminaries.ModulesOnSites.Presheaf.FlatSliceExtension
public import Preliminaries.MoreOnAlgebra.ExtensionSquareMateUnit
public import Preliminaries.SheavesOfModules.Sites.Modules.InvertibleRankOneEssentiallySmall
public import Preliminaries.SitesAndSheaves.QuasiCompact.FiniteCoproducts
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.CechAffineCover
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjGradedRing.Basic
public import SchemeTheory.ConstructionsOfSchemes.OpensSheafificationInstances
public import SchemeTheory.Divisors.CoherentSubquotients.NowhereDense
public import SchemeTheory.Divisors.IdealSheafSections
public import SchemeTheory.EtaleCohomology.PullbackStalk.ElementsColimit
public import SchemeTheory.MorphismsOfSchemes.QuasiProjectiveCompactification.AmpleRoute
public import SchemeTheory.MorphismsOfSchemes.RelativeSpecOpenRestriction.GeneralBaseChange
public import SchemeTheory.PropertiesOfSchemes.AmpleAndExtension.Separated
public import SchemeTheory.PropertiesOfSchemes.AmpleBridge.Basic

/-!
# The base change map attached to a map out of a derived pullback, over an affine base change

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a cartesian square of algebraic spaces with `f` and `g` quasi-compact and quasi-separated and
`Y'` affine, let `E ∈ D_QCoh(𝒪_X)`, `K' ∈ D_QCoh(𝒪_{X'})` and `φ : L(g')^*E ⟶ K'`. The composite
`Lg^*Rf_*E ⟶ Rf'_*L(g')^*E ⟶ Rf'_*K'` ([Stacks, Tag 0DKH]) is invertible as soon as the map on `X`

`E ⊗ᴸ Lf^*Rg_*𝒪_{Y'} ⟶ E ⊗ᴸ Rg'_*L(f')^*𝒪_{Y'} ⟶ Rg'_*(L(g')^*E ⊗ᴸ L(f')^*𝒪_{Y'})
  ⟶ Rg'_*(K' ⊗ᴸ L(f')^*𝒪_{Y'})`

is invertible.  The latter is a statement on `X`, local on `X`.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleTensorBaseChangeCompMap`

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso_tensor`
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso_tensorBaseChangeCompMap`
* `AlgebraicGeometry.Space.isIso_smallEtaleTensorBaseChangeCompMap_of_isIso`: the converse over
  an affine `X`.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- The map `E ⊗ᴸ Lf^*Rg_*𝒪_{Y'} ⟶ Rg'_*(K' ⊗ᴸ L(f')^*𝒪_{Y'})` on `X` attached to
`φ : L(g')^*E ⟶ K'`: the transposed base change map at `𝒪_{Y'}` in the second factor, the
projection formula of `g'`, and `Rg'_*` of `φ` tensored with `L(f')^*𝒪_{Y'}`. -/
def smallEtaleTensorBaseChangeCompMap (w : g' ≫ f = f' ≫ g)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')))
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj E ⟶ K') :=
  DCAG.CategoryTheory.KunnethBaseChange.tensorBaseChangeCompMap
    (smallEtaleDerivedModuleAdjunction B S hS g) (smallEtaleDerivedModuleAdjunction B S hS g')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' w)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X'))
    (smallEtaleDerivedPullbackTensorIso g').hom E (structureDerived Y') φ

/-- In a cartesian square, `f'` and `g'` are quasi-compact and quasi-separated as soon as `f`
and `g` are. -/
private theorem isQuasiCompact_and_isQuasiSeparated_of_isPullback (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom) :
    IsQuasiCompact B S hS f'.hom ∧ IsQuasiSeparated B S hS f'.hom ∧
      IsQuasiCompact B S hS g'.hom ∧ IsQuasiSeparated B S hS g'.hom := by
  have sqh := AlgebraicSpaces.isPullback_hom B S hS sq
  exact ⟨isQuasiCompact_of_isPullback B S hS sqh hfqc,
    isQuasiSeparated_of_isPullback B S hS sqh hfqs,
    isQuasiCompact_of_isPullback B S hS sqh.flip hgqc,
    isQuasiSeparated_of_isPullback B S hS sqh.flip hgqs⟩

/-- **Stacks 0DKH over an affine `Y'`, reduced to a statement on `X`.**  For a cartesian square
with `f` and `g` quasi-compact and quasi-separated and `Y'` affine, `E ∈ D_QCoh(𝒪_X)`,
`K' ∈ D_QCoh(𝒪_{X'})` and `φ : L(g')^*E ⟶ K'`, the composite
`Lg^*Rf_*E ⟶ Rf'_*L(g')^*E ⟶ Rf'_*K'` is invertible as soon as
`smallEtaleTensorBaseChangeCompMap` is. -/
theorem isIso_smallEtaleDerivedBaseChangeComp_of_isIso_tensor (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hY' : IsAffineSpace B S hS Y'.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E)
    (K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')))
    (hK' : QcohDerived B S hS X' K')
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj E ⟶ K')
    (hψ : IsIso (smallEtaleTensorBaseChangeCompMap B S hS f g f' g' sq.w E K' φ)) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E ≫
      (derivedPushforward (X := smallEtaleRingedTopos B S hS _)
        (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f')).map φ) := by
  obtain ⟨hf'qc, hf'qs, hg'qc, hg'qs⟩ :=
    isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS f g f' g' sq hfqc hfqs hgqc hgqs
  let O' := structureDerived Y'
  have hO' : QcohDerived B S hS Y' O' :=
    qcohDerived_singleFunctor_structureModule (X := Y'.1) (hX := Y'.2)
  have hRf := qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E hE
  have hRg := qcohDerived_derivedModulePushforward_obj B S hS g hgqc hgqs O' hO'
  have key := DCAG.CategoryTheory.KunnethBaseChange.isIso_map_tensor_baseChange_comp_of_isIso
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS g)
    (smallEtaleDerivedModuleAdjunction B S hS f') (smallEtaleDerivedModuleAdjunction B S hS g')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    _ _ _ _
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
    (smallEtaleDerivedPullbackTensorIso g).hom (smallEtaleDerivedPullbackTensorIso g').hom E O' φ
    (tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w _ _)
    (isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E hE _ hRg)
    (@Functor.map_isIso _ _ _ _ _ _ _ _ hψ)
    (isIso_smallEtaleProjectionFormulaMapSnd B S hS g hgqc hgqs _ hRf O' hO')
    (isIso_smallEtaleProjectionFormulaMap B S hS f' hf'qc hf'qs K' hK' O' hO')
  have h₁ := isIso_of_isIso_derivedModulePushforward_map g hY'
    (qcohDerived_smallEtaleDerivedTensor Y' _ _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g _ hRf) hO')
    (qcohDerived_smallEtaleDerivedTensor Y' _ _
      (qcohDerived_derivedModulePushforward_obj B S hS f' hf'qc hf'qs _ hK') hO') _ key
  exact DCAG.CategoryTheory.KunnethBaseChange.isIso_of_isIso_uncurry_map_prod_id
    (smallEtaleDerivedTensor B S hS Y') O'
    (smallEtaleDerivedTensorProduct B S hS Y').unitComplexNatIso _ h₁

/-- In a cartesian square with `f` and `g` quasi-compact and quasi-separated and `Y'` affine, the
base change map `smallEtaleDerivedBaseChangeComp` attached to `φ` is invertible if the map
`smallEtaleTensorBaseChangeCompMap` on `X` is. -/
theorem isIso_smallEtaleDerivedBaseChangeComp_of_isIso_tensorBaseChangeCompMap
    (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hY' : IsAffineSpace B S hS Y'.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E)
    (K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')))
    (hK' : QcohDerived B S hS X' K')
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj E ⟶ K')
    (hψ : IsIso (smallEtaleTensorBaseChangeCompMap B S hS f g f' g' sq.w E K' φ)) :
    IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w E K' φ) :=
  isIso_smallEtaleDerivedBaseChangeComp_of_isIso_tensor B S hS f g f' g' sq hfqc hfqs hgqc hgqs
    hY' E hE K' hK' φ hψ

/-- **The converse over an affine `X`.** For a cartesian square with `f` and `g` quasi-compact and
quasi-separated and `X`, `Y'` affine, `smallEtaleTensorBaseChangeCompMap` is invertible as soon as
the composite `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E ⟶ Rf'_*K'` is. -/
theorem isIso_smallEtaleTensorBaseChangeCompMap_of_isIso (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hX : IsAffineSpace B S hS X.1)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E)
    (K' : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X')))
    (hK' : QcohDerived B S hS X' K')
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj E ⟶ K')
    (h : IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w E K' φ)) :
    IsIso (smallEtaleTensorBaseChangeCompMap B S hS f g f' g' sq.w E K' φ) := by
  obtain ⟨hf'qc, hf'qs, hg'qc, hg'qs⟩ :=
    isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS f g f' g' sq hfqc hfqs hgqc hgqs
  let O' := structureDerived Y'
  have hO' : QcohDerived B S hS Y' O' :=
    qcohDerived_singleFunctor_structureModule (X := Y'.1) (hX := Y'.2)
  have hRf := qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E hE
  have hRg := qcohDerived_derivedModulePushforward_obj B S hS g hgqc hgqs O' hO'
  have key := DCAG.CategoryTheory.KunnethBaseChange.isIso_map_tensorBaseChangeCompMap_iff
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS g)
    (smallEtaleDerivedModuleAdjunction B S hS f') (smallEtaleDerivedModuleAdjunction B S hS g')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    _ _ _ _
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
    (smallEtaleDerivedPullbackTensorIso g).hom (smallEtaleDerivedPullbackTensorIso g').hom E O' φ
    (tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w _ _)
    (isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E hE _ hRg)
    (isIso_smallEtaleProjectionFormulaMapSnd B S hS g hgqc hgqs _ hRf O' hO')
    (isIso_smallEtaleProjectionFormulaMap B S hS f' hf'qc hf'qs K' hK' O' hO')
  have hT : IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w E K' φ ×ₘ 𝟙 O') :=
    (isIso_prod_iff _ _).2 ⟨h, inferInstance⟩
  have hRf' := key.mpr (@Functor.map_isIso _ _ _ _ _ _ _ _
    (@Functor.map_isIso _ _ _ _ _ _ (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y')) _ hT))
  exact isIso_of_isIso_derivedModulePushforward_map f hX
    (qcohDerived_smallEtaleDerivedTensor X _ _ hE
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f _ hRg))
    (qcohDerived_derivedModulePushforward_obj B S hS g' hg'qc hg'qs _
      (qcohDerived_smallEtaleDerivedTensor X' _ _ hK'
        (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f' _ hO'))) _ hRf'

end AlgebraicGeometry.Space

end
