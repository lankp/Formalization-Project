/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleProjectionFormulaSnd.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.SmallEtaleProjectionFormulaIso
public import Preliminaries.Categories.Adjunction.ProjectionFormulaMapSndBaseChange

/-!
# The projection formula for algebraic spaces with the factors exchanged

Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  For
`K ∈ D_QCoh(𝒪_Y)` and `E ∈ D_QCoh(𝒪_X)` the map `K ⊗^L Rf_*E ⟶ Rf_*(Lf^*K ⊗^L E)` is an isomorphism.

## Main definitions

* `AlgebraicGeometry.Space.smallEtaleProjectionFormulaMapSnd`

## Main results

* `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMapSnd_of_isAffineSpace`
* `AlgebraicGeometry.Space.isIso_map_smallEtaleProjectionFormulaMapSnd_iff`
* `AlgebraicGeometry.Space.isIso_smallEtaleProjectionFormulaMapSnd`

## References

* [Stacks Project, Tag 08IN](https://stacks.math.columbia.edu/tag/08IN)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Prod
open DCAG.Cohomology.DerivedPushforward (derivedPushforward)

universe u

attribute [local instance 5000] SheafOfModules.instAbelian

namespace AlgebraicGeometry.Space

attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance] isGrothendieckAbelian_modules_ringUniverse
  DCAG.SmallDerivedCategory.hasColimitsOfShape_discrete_derivedCategory

section Affine

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X Y : AlgebraicSpaces B S hS}

/-- The projection formula map `K ⊗^L Rf_*E ⟶ Rf_*(Lf^*K ⊗^L E)`. -/
abbrev smallEtaleProjectionFormulaMapSnd (f : X ⟶ Y)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :=
  CategoryTheory.adjunctionTensorMapSnd (smallEtaleDerivedModuleAdjunction B S hS f)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleDerivedPullbackTensorIso f).hom K E

/-- For every morphism `f`, the map `K ⊗^L Rf_*E ⟶ Rf_*(Lf^*K ⊗^L E)` is an isomorphism if `K` is
isomorphic to a shift of `𝒪_Y`. -/
theorem isIso_smallEtaleProjectionFormulaMapSnd_of_iso (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    {K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y))} (q : ℤ)
    (e : K ≅ DerivedCategory.Q.obj
      (DCAG.SheafOfModules.singleUnitComplex (smallEtaleRingedTopos B S hS Y).O q)) :
    IsIso (smallEtaleProjectionFormulaMapSnd f K E) := by
  let L := smallEtaleDerivedModulePullback B S hS f
  have : ((smallEtaleDerivedTensor B S hS Y).obj K).IsEquivalence :=
    (smallEtaleDerivedTensorProduct B S hS Y).isEquivalence_tensor_obj_of_iso q e
  have : ((smallEtaleDerivedTensor B S hS X).obj (L.obj K)).IsEquivalence :=
    (smallEtaleDerivedTensorProduct B S hS X).isEquivalence_tensor_obj_of_iso q
      (L.mapIso e ≪≫ DCAG.Cohomology.DerivedPullbackOfToposHom.derivedPullbackSingleUnitIso
        (smallEtaleRingedToposHom B S hS f) q)
  have := isEquivalence_curry_uncurry_obj (smallEtaleDerivedTensor B S hS Y) K
  have := isEquivalence_curry_uncurry_obj (smallEtaleDerivedTensor B S hS X) (L.obj K)
  exact CategoryTheory.isIso_adjunctionTensorMapSnd_of_isEquivalence
    (smallEtaleDerivedModuleAdjunction B S hS f)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (smallEtaleDerivedPullbackTensorIso f).hom K E

/-- The map `K ⊗^L Rf_*E ⟶ Rf_*(Lf^*K ⊗^L E)`, natural in `K`. -/
def smallEtaleProjectionFormulaSndNatTrans (f : X ⟶ Y)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    (smallEtaleDerivedTensor B S hS Y).flip.obj
        ((derivedPushforward (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f)).obj E) ⟶
      smallEtaleDerivedModulePullback B S hS f ⋙ (smallEtaleDerivedTensor B S hS X).flip.obj E ⋙
        derivedPushforward (X := smallEtaleRingedTopos B S hS _)
          (Y := smallEtaleRingedTopos B S hS _) (smallEtaleRingedToposHom B S hS f) where
  app K := smallEtaleProjectionFormulaMapSnd f K E
  naturality _ _ k := by
    have h := CategoryTheory.adjunctionTensorMapSnd_natural
      (smallEtaleDerivedModuleAdjunction B S hS f)
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
      (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
      (smallEtaleDerivedPullbackTensorIso f).hom k (𝟙 E)
    simp only [Functor.uncurry_obj_map, CategoryTheory.Functor.map_id,
      Category.comp_id] at h
    exact h

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces with `Y`
affine. For `K ∈ D_QCoh(𝒪_Y)` and `E ∈ D_QCoh(𝒪_X)` the map `K ⊗^L Rf_*E ⟶ Rf_*(Lf^*K ⊗^L E)` is an
isomorphism. -/
theorem isIso_smallEtaleProjectionFormulaMapSnd_of_isAffineSpace (f : X ⟶ Y)
    (hfqc : IsQuasiCompact B S hS f.hom) (hfqs : IsQuasiSeparated B S hS f.hom)
    (hY : IsAffineSpace B S hS Y.1)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : QcohDerived B S hS Y K)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleProjectionFormulaMapSnd f K E) := by
  let TY := smallEtaleDerivedTensorProduct B S hS Y
  let TX := smallEtaleDerivedTensorProduct B S hS X
  let T₁ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)) :=
    (smallEtaleDerivedTensor B S hS Y).flip.obj ((derivedModulePushforward B S hS f).obj E)
  let T₂ : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) ⥤
    DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)) :=
    (smallEtaleDerivedTensor B S hS X).flip.obj E
  let : T₁.CommShift ℤ := TY.commShift_left _
  let : T₁.IsTriangulated := TY.exact_left _
  let : T₂.CommShift ℤ := TX.commShift_left _
  let : T₂.IsTriangulated := TX.exact_left _
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) T₁ :=
    DCAG.SheafOfModules.DerivedTensorProduct.preservesColimitsOfShape_tensor_flip_obj TY _ I
  have (I : Type u) : PreservesColimitsOfShape (Discrete I) T₂ :=
    DCAG.SheafOfModules.DerivedTensorProduct.preservesColimitsOfShape_tensor_flip_obj TX _ I
  exact isIso_app_of_forall_isIso_app_of_isAffineSpace f hfqc hfqs hY (T₁ := T₁) (T₂ := T₂)
    (fun E' hE' ↦ qcohDerived_smallEtaleDerivedTensor X E' E hE' hE)
    (smallEtaleProjectionFormulaSndNatTrans f E)
    (fun q _ e ↦ isIso_smallEtaleProjectionFormulaMapSnd_of_iso f E q e) K hK

end Affine

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y X' Y' : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y' ⟶ Y) (f' : X' ⟶ Y') (g' : X' ⟶ X)

/-- Let `f' : X' ⟶ Y'` be the base change of `f` along a representable étale morphism `g : Y' ⟶ Y`,
with projection `g' : X' ⟶ X`.  The pullback along `g` of the projection formula map of `f` at `(K,
E)` is an isomorphism if and only if the projection formula map of `f'` at `(Lg^*K, L(g')^*E)` is.
-/
theorem isIso_map_smallEtaleProjectionFormulaMapSnd_iff (sq : IsPullback g' f' f g)
    (hg : IsEtale B S hS g.hom) (hrep : yoneda.relativelyRepresentable g.hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X))) :
    IsIso ((smallEtaleDerivedModulePullback B S hS g).map
        (smallEtaleProjectionFormulaMapSnd f K E)) ↔
      IsIso (smallEtaleProjectionFormulaMapSnd f'
        ((smallEtaleDerivedModulePullback B S hS g).obj K)
        ((smallEtaleDerivedModulePullback B S hS g').obj E)) := by
  have hex := DCAG.AffineProjectionFormula.adjunctionTensorMapSnd_baseChange_square
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS Y'))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X))
    (Functor.uncurry.obj (smallEtaleDerivedTensor B S hS X'))
    (smallEtaleDerivedPullbackTensorIso f).hom (smallEtaleDerivedPullbackTensorIso f').hom
    (smallEtaleDerivedPullbackTensorIso g).hom (smallEtaleDerivedPullbackTensorIso g').hom K E
    (tensorComparisonCompatible_smallEtaleDerivedPullbackTensorIso f g f' g' sq.w K _)
  have h₁ := isIso_smallEtaleDerivedBaseChangeMap_of_isEtale B S hS f g f' g' sq hg hrep E
  have h₂ := isIso_smallEtaleDerivedBaseChangeMap_of_isEtale B S hS f g f' g' sq hg hrep
    (((smallEtaleDerivedTensor B S hS X).obj
      ((smallEtaleDerivedModulePullback B S hS f).obj K)).obj E)
  let β := DCAG.CategoryTheory.BaseChange.map
    (smallEtaleDerivedModuleAdjunction B S hS f) (smallEtaleDerivedModuleAdjunction B S hS f')
    (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
    (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)
  have h₃ : IsIso (𝟙 ((smallEtaleDerivedModulePullback B S hS g).obj K) ×ₘ β E) :=
    (isIso_prod_iff _ _).mpr ⟨inferInstance, h₁⟩
  have h₄ : IsIso ((DCAG.AffineProjectionFormula.squareCompositeIso
        (smallEtaleDerivedModulePullbackCompIso B S hS f' g)
        (smallEtaleDerivedModulePullbackSquareIso B S hS f g f' g' sq.w)).inv.app K ×ₘ
      𝟙 ((smallEtaleDerivedModulePullback B S hS g').obj E)) :=
    (isIso_prod_iff _ _).mpr ⟨inferInstance, inferInstance⟩
  exact DCAG.CategoryTheory.isIso_iff_isIso_of_comp₃_eq hex inferInstance
    (Functor.map_isIso _ _) h₂ (Functor.map_isIso _ _)

/-- Let `f : X ⟶ Y` be a quasi-compact and quasi-separated morphism of algebraic spaces.  For `K ∈
D_QCoh(𝒪_Y)` and `E ∈ D_QCoh(𝒪_X)` the map `K ⊗^L Rf_*E ⟶ Rf_*(Lf^*K ⊗^L E)` is an isomorphism. -/
theorem isIso_smallEtaleProjectionFormulaMapSnd (hfqc : IsQuasiCompact B S hS f.hom)
    (hfqs : IsQuasiSeparated B S hS f.hom)
    (K : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y)))
    (hK : QcohDerived B S hS Y K)
    (E : DerivedCategory (SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS X)))
    (hE : QcohDerived B S hS X E) :
    IsIso (smallEtaleProjectionFormulaMapSnd f K E) := by
  refine isIso_of_isIso_smallEtaleDerivedModulePullback_chartToSpace B S hS
    (SmallEtale.coversTop_affineCharts B S hS Y.1) _ fun V ↦ ?_
  have sq := isPullback_chartBaseChangeInclusion B S hS f V.1
  refine (isIso_map_smallEtaleProjectionFormulaMapSnd_iff B S hS f (chartToSpace B S hS Y V.1)
    (chartBaseChangeProjection B S hS f V.1) (chartBaseChangeInclusion B S hS f V.1) sq
    (isEtale_chartToSpace B S hS Y V.1) (relativelyRepresentable_chartToSpace B S hS Y V.1)
    K E).2 ?_
  exact isIso_smallEtaleProjectionFormulaMapSnd_of_isAffineSpace
    (chartBaseChangeProjection B S hS f V.1)
    (isQuasiCompact_chartBaseChangeProjection B S hS f V.1 hfqc)
    (isQuasiSeparated_chartBaseChangeProjection B S hS f V.1 hfqs)
    (isAffineSpace_chartSpace B S hS Y V.1 V.2) _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _ (chartToSpace B S hS Y V.1) K hK) _
    (derivedQuasicoherent_smallEtaleDerivedModulePullback _ _ _
      (chartBaseChangeInclusion B S hS f V.1) E hE)

end AlgebraicGeometry.Space
