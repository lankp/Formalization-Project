/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleDerivedTorIndependentBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; notation.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleAffineBaseChange
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.DerivedPushforwardReflectsIso
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedBaseChangeCompLocal
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleDerivedPullbackComparisonTorIndependent
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaSnd
public import Preliminaries.Categories.Adjunction.KunnethBaseChange
public import Preliminaries.CohomologyOnSites.DerivedTensor.InterfaceUnitNaturality
import Preliminaries.Tags.StacksAttribute

/-!
# Tor independent base change for algebraic spaces

Let
```
X' --g'--> X
|f'        |f
v          v
Y' --g---> Y
```
be a cartesian square of algebraic spaces with `f` quasi-compact and quasi-separated. The base
change map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an isomorphism for `E ∈ D_QCoh(𝒪_X)` when `X` and `Y'` are
Tor independent over `Y` (Stacks 08IR).

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent`: the base change
  map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an isomorphism for Tor independent squares ([Stacks, Tag
  08IR]).
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isIso_transpose`
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeMap_of_isAffineSpace_of_isIso`
* `AlgebraicGeometry.Space.isIso_smallEtaleDerivedBaseChangeComp_of_isIso_chartBaseChangeMap`

## References

* [Stacks Project, Tag 08IR](https://stacks.math.columbia.edu/tag/08IR)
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

variable {f g f' g'} in
/-- The base change `f'` of a quasi-compact quasi-separated morphism `f` is again so. -/
private theorem isQuasiCompact_and_isQuasiSeparated_of_isPullback (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom) :
    IsQuasiCompact B S hS f'.hom ∧ IsQuasiSeparated B S hS f'.hom :=
  have sqh := AlgebraicSpaces.isPullback_hom B S hS sq
  ⟨isQuasiCompact_of_isPullback B S hS sqh hfqc, isQuasiSeparated_of_isPullback B S hS sqh hfqs⟩

/-- **Base change over an affine `Y'` from base change of the structure sheaf of `Y'`.**  For a
cartesian square with `f` and `g` quasi-compact and quasi-separated and `Y'` affine, the base
change map `Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is invertible at every `E ∈ D_QCoh(𝒪_X)` as soon as the
base change map `Lf^*Rg_*𝒪_{Y'} ⟶ Rg'_*L(f')^*𝒪_{Y'}` of the transposed square is. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_isIso_transpose (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hgqc : IsQuasiCompact B S hS g.hom) (hgqs : IsQuasiSeparated B S hS g.hom)
    (hY' : IsAffineSpace B S hS Y'.1)
    (hT : IsIso (DCAG.CategoryTheory.BaseChange.map (smallEtaleDerivedModuleAdjunction B S hS g)
      (smallEtaleDerivedModuleAdjunction B S hS g')
      (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
      (smallEtaleDerivedModulePullbackCompIso B S hS f' g) (structureDerived Y')))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  obtain ⟨hf'qc, hf'qs⟩ := isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS sq hfqc hfqs
  obtain ⟨hg'qc, hg'qs⟩ :=
    isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS sq.flip hgqc hgqs
  let O' := structureDerived Y'
  have hO' := qcohDerived_singleFunctor_structureModule (X := Y'.1) (hX := Y'.2)
  have hRf := qcohDerived_derivedModulePushforward_obj B S hS f hfqc hfqs E hE
  have hLg' := derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g' E hE
  have key := DCAG.CategoryTheory.KunnethBaseChange.isIso_map_tensor_baseChange_of_isIso
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS g)
    (smallEtaleDerivedModuleAdjunction B S hS f') (smallEtaleDerivedModuleAdjunction B S hS g')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    _ _ _ _
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
    (smallEtaleDerivedPullbackTensorIso g).hom (smallEtaleDerivedPullbackTensorIso g').hom E O'
    (tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w _ _)
    (isIso_smallEtaleProjectionFormulaMap B S hS f hfqc hfqs E hE _
      (qcohDerived_derivedModulePushforward_obj B S hS g hgqc hgqs O' hO')) hT
    (isIso_smallEtaleProjectionFormulaMapSnd B S hS g' hg'qc hg'qs E hE _
      (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ f' O' hO'))
    (isIso_smallEtaleProjectionFormulaMapSnd B S hS g hgqc hgqs _ hRf O' hO')
    (isIso_smallEtaleProjectionFormulaMap B S hS f' hf'qc hf'qs _ hLg' O' hO')
  exact DCAG.CategoryTheory.KunnethBaseChange.isIso_of_isIso_uncurry_map_prod_id
    (smallEtaleDerivedTensor B S hS Y') O'
    (smallEtaleDerivedTensorProduct B S hS Y').unitComplexNatIso _
    (isIso_of_isIso_derivedModulePushforward_map g hY'
      (qcohDerived_smallEtaleDerivedTensor Y' _ _
        (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ g _ hRf) hO')
      (qcohDerived_smallEtaleDerivedTensor Y' _ _
        (qcohDerived_derivedModulePushforward_obj B S hS f' hf'qc hf'qs _ hLg') hO') _ key)

section Main

variable {X Y X' Y' : AlgebraicSpaces B S hS} {f : X ⟶ Y} {g : Y' ⟶ Y} {f' : X' ⟶ Y'}
  {g' : X' ⟶ X}

/-- The composite `Lg^*Rf_*K ⟶ Rf'_*L(g')^*K ⟶ Rf'_*K'` attached to an isomorphism
`φ : L(g')^*K ⟶ K'` is invertible as soon as the base change map is. -/
theorem isIso_smallEtaleDerivedBaseChangeComp_of_isIso (w : g' ≫ f = f' ≫ g) (K : _) (K' : _)
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj K ⟶ K') [IsIso φ]
    (hBC : IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' w K)) :
    IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' w K K' φ) :=
  IsIso.comp_isIso

/-- **Base change over affine bases, from a statement on `X`.** For a cartesian square with `f`
quasi-compact and quasi-separated and `Y`, `Y'` affine, the base change map is invertible at every
`E ∈ D_QCoh(𝒪_X)` as soon as the comparison `Lf^*(g_*𝒪_{Y'}) ⟶ f^*(g_*𝒪_{Y'})` is. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_isAffineSpace_of_isIso
    (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1) (hY' : IsAffineSpace B S hS Y'.1)
    (h₃ : IsIso ((smallEtaleDerivedModulePullbackComparison B S hS f).app
      ((smallEtalePushforwardMapHomotopy B S hS g).obj (structureHomotopy B S hS Y'))))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  have hg : IsAffineHom B S hS g.hom := isAffineHom_of_isAffineSpace B S hS g.hom hY' hY
  have hg' : IsAffineHom B S hS g'.hom :=
    isAffineHom_of_isPullback (AlgebraicSpaces.isPullback_hom B S hS sq).flip hg
  have h₅ : IsIso ((moduleBaseChangeMap g f g' f' sq.w.symm).app
      (SheafOfModules.unit (ringedToposStructureRingSheaf B S hS Y'))) :=
    isIso_moduleBaseChangeMap_app_of_isAffineSpace f g f' g' sq hY hY' _
      (SheafOfModules.isQuasicoherentOnSite_unit _)
  exact isIso_smallEtaleDerivedBaseChangeMap_of_isIso_transpose B S hS f g f' g' sq hfqc hfqs
    (isQuasiCompact_of_isAffineHom_hom g hg) (isQuasiSeparated_of_isAffineHom_hom g hg)
    hY' (isIso_transposeBaseChangeMap_structure_of_isIso B S hS f g f' g' sq.w hg hg' h₃
      (isIso_smallEtaleUnderivedBaseChangeMap_structureHomotopy B S hS g f g' f' sq.w.symm h₅))
    E hE

/-- **Stacks 08IR over affine bases.**  For a cartesian square with `f` quasi-compact and
quasi-separated, `Y` and `Y'` affine and `X`, `Y'` Tor independent over `Y`, the base change map
`Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is invertible at every `E ∈ D_QCoh(𝒪_X)`. -/
theorem isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent_of_isAffineSpace
    (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1) (hY' : IsAffineSpace B S hS Y'.1)
    (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) :=
  isIso_smallEtaleDerivedBaseChangeMap_of_isAffineSpace_of_isIso B S hS sq hfqc hfqs hY hY'
    (isIso_smallEtaleDerivedModulePullbackComparison_app_pushforwardStructure B S hS f g hY hY'
      hTor) E hE

/-- **Reduction of the base change map to squares of affine charts.** For a cartesian square and an
isomorphism `φ : L(g')^*K ⟶ K'`, the composite `Lg^*Rf_*K ⟶ Rf'_*K'` is invertible as soon as the
base change map of every square of affine étale charts is invertible at the restriction of `K`. -/
theorem isIso_smallEtaleDerivedBaseChangeComp_of_isIso_chartBaseChangeMap
    (sq : IsPullback g' f' f g) (K : _) (K' : _)
    (φ : (smallEtaleDerivedModulePullback B S hS g').obj K ⟶ K') [IsIso φ]
    (h : ∀ (W : SmallEtale B S hS Y'.1) (V : SmallEtale B S hS Y.1) (q : W.1.left ⟶ V.1.left)
      (hq : yoneda.map q ≫ V.1.hom = W.1.hom ≫ g.hom),
      IsAffine ((BigFppfOver.toScheme B S hS).obj W.1.left) →
      IsAffine ((BigFppfOver.toScheme B S hS).obj V.1.left) →
      IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS (chartBaseChangeProjection B S hS f V)
        (chartSpaceMapOver B S hS q) (chartBaseChangeProjection B S hS f' W)
        (chartBaseChangeSquareMap B S hS f g f' g' sq.w W V q hq)
        (isPullback_chartBaseChangeSquareMap B S hS f g f' g' sq W V q hq).w
        ((smallEtaleDerivedModulePullback B S hS (chartBaseChangeInclusion B S hS f V)).obj K))) :
    IsIso (smallEtaleDerivedBaseChangeComp B S hS f g f' g' sq.w K K' φ) :=
  isIso_smallEtaleDerivedBaseChangeComp_of_affineCharts B S hS f g f' g' sq K K' φ
    fun W V q hq hW hV ↦ by
      have h1 : IsIso ((smallEtaleDerivedModulePullbackCompIso B S hS
            (chartBaseChangeSquareMap B S hS f g f' g' sq.w W V q hq)
            (chartBaseChangeInclusion B S hS f V)).hom.app K) := inferInstance
      have h2 : IsIso ((smallEtaleDerivedModulePullbackCongr B S hS
            (chartBaseChangeSquareMap_inclusion B S hS f g f' g' sq.w W V q hq)).hom.app K) :=
        inferInstance
      have h3 : IsIso ((smallEtaleDerivedModulePullbackCompIso B S hS
            (chartBaseChangeInclusion B S hS f' W) g').inv.app K) := inferInstance
      have h4 : IsIso ((smallEtaleDerivedModulePullback B S hS
        (chartBaseChangeInclusion B S hS f' W)).map φ) := inferInstance
      have := IsIso.comp_isIso' h1 (IsIso.comp_isIso' h2 (IsIso.comp_isIso' h3 h4))
      exact isIso_smallEtaleDerivedBaseChangeComp_of_isIso B S hS _ _ _ _ (h W V q hq hW hV)

end Main

/-- **Stacks 08IR.**  Let `g : Y' ⟶ Y` be a morphism of algebraic spaces and `f : X ⟶ Y` a
quasi-compact and quasi-separated one, with base change `f' : X' ⟶ Y'`, `g' : X' ⟶ X`.  If `X`
and `Y'` are Tor independent over `Y`, then the base change map
`Lg^*Rf_*E ⟶ Rf'_*L(g')^*E` is an isomorphism for every `E ∈ D_QCoh(𝒪_X)`. -/
@[stacks 08IR]
theorem isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent (sq : IsPullback g' f' f g)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hTor : TorIndependent X.2 Y'.2 Y.2 f.hom g.hom)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleDerivedModuleBaseChangeMap B S hS f g f' g' sq.w E) := by
  rw [← smallEtaleDerivedBaseChangeComp_id B S hS f g f' g' sq.w E]
  refine isIso_smallEtaleDerivedBaseChangeComp_of_isIso_chartBaseChangeMap B S hS sq E _ (𝟙 _)
    fun W V q hq hW hV ↦ ?_
  have sqV := isPullback_chartBaseChangeInclusion B S hS f V
  have sqc := isPullback_chartBaseChangeSquareMap B S hS f g f' g' sq W V q hq
  obtain ⟨hqc, hqs⟩ := isQuasiCompact_and_isQuasiSeparated_of_isPullback B S hS sqV hfqc
    hfqs
  have hT₀ := torIndependent_comp_of_isEtale_source B S hS f.hom g.hom
    (isEtale_chartBaseChangeInclusion B S hS f V) (isEtale_chartToSpace B S hS Y' W) hTor
  have hT : TorIndependent (chartBaseChangeSpace B S hS f V).2 (chartSpace B S hS Y' W).2
      (chartSpace B S hS Y V).2 (chartBaseChangeProjection B S hS f V).hom
      (chartSpaceMapOver B S hS q).hom := by
    refine torIndependent_of_comp_isEtale_base B S hS (isEtale_chartToSpace B S hS Y V) _ _ ?_
    have e₁ := (AlgebraicSpaces.isPullback_hom B S hS sqV).w
    have e₂ : (chartSpaceMapOver B S hS q).hom ≫ (chartToSpace B S hS Y V).hom =
        (chartToSpace B S hS Y' W).hom ≫ g.hom :=
      congrArg (fun k ↦ k.hom) (chartSpaceMapOver_comp_chartToSpace B S hS g q hq)
    exact e₂.symm ▸ e₁ ▸ hT₀
  exact isIso_smallEtaleDerivedBaseChangeMap_of_torIndependent_of_isAffineSpace B S hS sqc
    hqc hqs (isAffineSpace_chartSpace B S hS Y V hV) (isAffineSpace_chartSpace B S hS Y' W hW)
    hT _ (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _
      (chartBaseChangeInclusion B S hS f V) E hE)

end AlgebraicGeometry.Space

end
