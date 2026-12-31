/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedIntegralTransform
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PullbackPushforwardDerivedTensor
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.PushforwardTExactness
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QuasiCoherentDerivedPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQuasiCoherent
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaLocalizationOnTheBase
public import Preliminaries.CohomologyOnSites.LeftUnitShift
public import SchemeTheory.EtaleCohomology.BaseChangeHigher.BaseChangeCondition
public import SchemeTheory.EtaleCohomology.DerivedEtale
public import SchemeTheory.Schemes.Modules.PullbackTensorSecondVariable

/-!
# The projection formula and the transform of a section

For a morphism `f : X ⟶ Y` of schemes, the projection formula morphism
$\mathbf Rf_*E \otimes^{\mathbf L} K \to \mathbf Rf_*(E \otimes^{\mathbf L} \mathbf Lf^*K)$ of
AxiomMath (Stacks 08EU) as a morphism of functors of `K` that commutes with the shifts.  For
morphisms `p₁, p₂ : Y ⟶ X` with a common quasi-compact and quasi-separated section `s : X ⟶ Y` it
identifies the integral transform with kernel $\mathbf Rs_*\mathcal O_X$ with the identity, on
complexes with quasi-coherent cohomology.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.projectionFormulaHom`: the projection formula morphism.
* `AlgebraicGeometry.Scheme.Modules.sectionTransformHom`: the morphism
  $\mathbf R(p_1)_*(\mathbf Rs_*\mathcal O_X \otimes^{\mathbf L} \mathbf L(p_2)^*N) \to N$.

## Main results

* `AlgebraicGeometry.Scheme.Modules.isIso_projectionFormulaHom_app`,
  `AlgebraicGeometry.Scheme.Modules.isIso_sectionTransformHom_app`: these are isomorphisms on
  complexes with quasi-coherent cohomology.

## References

* [Stacks Project, Tags 079U, 08DW, 08EU, 0FPT](https://stacks.math.columbia.edu)
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry.Scheme.Modules

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {X Y : Scheme.{u}}

/-- The derived tensor product with a fixed first factor commutes with the shifts. -/
instance instCommShiftDerivedTensorObj (K : DerivedCategory (Sheaves X)) :
    ((derivedTensor X).obj K).CommShift ℤ :=
  (instCommShift₂DerivedTensor X).commShiftObj K

/-- The isomorphism $\mathbf Lf^*(K \otimes^{\mathbf L} L) \cong \mathbf Lf^*K \otimes^{\mathbf L}
\mathbf Lf^*L$, natural in `L` (AxiomMath, Stacks 079U). -/
def derivedPullbackTensorRightHom (f : X ⟶ Y) (K : DerivedCategory (Sheaves Y)) :
    (derivedTensor Y).obj K ⋙ derivedPullback f ⟶
      derivedPullback f ⋙ (derivedTensor X).obj ((derivedPullback f).obj K) :=
  Functor.bifunctorComparisonRight (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso
    f.toLRSHom.toShHom).hom K

private lemma commShift_derivedPullbackTensorRightHom (f : X ⟶ Y) (K : DerivedCategory (Sheaves Y))
    (dY : (derivedTensor Y).CommShift₂Int) (dX : (derivedTensor X).CommShift₂Int)
    (hY : dY = DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int
      Y.toRingedSpace.sheaf)
    (hX : dX = DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int
      X.toRingedSpace.sheaf) :
    letI := dY.commShiftObj K
    letI := dX.commShiftObj ((derivedPullback f).obj K)
    NatTrans.CommShift (derivedPullbackTensorRightHom f K) ℤ := by
  subst hY hX
  exact DCAG.Cohomology.DerivedPullbackTensor.commShift_derivedPullbackTensorIsoRight
    f.toLRSHom.toShHom K

instance instCommShiftDerivedPullbackTensorRightHom (f : X ⟶ Y)
    (K : DerivedCategory (Sheaves Y)) :
    NatTrans.CommShift (derivedPullbackTensorRightHom f K) ℤ :=
  commShift_derivedPullbackTensorRightHom f K _ _
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      Y.toRingedSpace.sheaf)
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      X.toRingedSpace.sheaf)

/-! ### The structure sheaf -/

/-- The structure sheaf $\mathcal O_X$ in degree `0` of the derived category. -/
def structureSheaf (X : Scheme.{u}) : DerivedCategory (Sheaves X) :=
  (DerivedCategory.singleFunctor (Sheaves X) 0).obj (SheafOfModules.unit _)

/-- The unit isomorphism $\mathcal O_X \otimes^{\mathbf L} K \cong K$, natural in `K` (AxiomMath,
Stacks 0FPT). -/
def derivedTensorUnitHom (X : Scheme.{u}) :
    (derivedTensor X).obj (structureSheaf X) ⟶ 𝟭 (DerivedCategory (Sheaves X)) :=
  DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitTrans
    (AlgebraicGeometry.RingedSpace.toRingedSite X.toRingedSpace)
    (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.toRingedSpace.sheaf)

instance instIsIsoDerivedTensorUnitHom : IsIso (derivedTensorUnitHom X) :=
  have : ∀ K, IsIso ((derivedTensorUnitHom X).app K) := fun K ↦ by
    have h := DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.leftUnitTrans_app
      (AlgebraicGeometry.RingedSpace.toRingedSite X.toRingedSpace)
      (DCAG.DerivedTensor.RingedSite.canonicalDerivedTensorProduct X.toRingedSpace.sheaf) K
    exact (congrArg IsIso h).mpr (Iso.isIso_hom _)
  NatIso.isIso_of_isIso_app _

private lemma commShift_derivedTensorUnitHom (d : (derivedTensor X).CommShift₂Int)
    (hd : d = DCAG.SheafOfModules.DerivedMonoidal.canonicalTensorCommShift₂Int
      X.toRingedSpace.sheaf) :
    letI := d.commShiftObj (structureSheaf X)
    NatTrans.CommShift (derivedTensorUnitHom X) ℤ := by
  subst hd
  exact DCAG.Cohomology.DerivedPullbackTensor.commShift_leftUnitTrans X.toRingedSpace

instance instCommShiftDerivedTensorUnitHom : NatTrans.CommShift (derivedTensorUnitHom X) ℤ :=
  commShift_derivedTensorUnitHom _
    (DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedTensorProduct_commShift₂_eq
      X.toRingedSpace.sheaf)

/-- The cohomology modules of the complex $\mathcal O_X[0]$ are quasi-coherent. -/
lemma isQuasicoherent_homology_structureSheaf (X : Scheme.{u}) (j : ℤ) :
    ((DerivedCategory.homologyFunctor (Sheaves X) j).obj (structureSheaf X)).IsQuasicoherent :=
  DCAG.AlgebraicGeometry.AffinePushforwardTExactness.isQuasicoherent_homology_singleFunctor_obj
    (X := X) 0 _ (DCAG.AlgebraicGeometry.AffineQcohPushforward.isQuasicoherent_unit X) j

/-! ### The projection formula -/

/-- The projection formula morphism $\mathbf Rf_*E \otimes^{\mathbf L} K \to
\mathbf Rf_*(E \otimes^{\mathbf L} \mathbf Lf^*K)$, natural in `K`. -/
def projectionFormulaHom (f : X ⟶ Y) (E : DerivedCategory (Sheaves X)) :
    (derivedTensor Y).obj ((derivedPushforward f).obj E) ⟶
      derivedPullback f ⋙ (derivedTensor X).obj E ⋙ derivedPushforward f :=
  (Functor.rightUnitor _).inv ≫
    Functor.whiskerLeft _ (derivedPullbackPushforwardAdjunction f).unit ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (derivedPullbackTensorRightHom f ((derivedPushforward f).obj E) ≫
      Functor.whiskerLeft (derivedPullback f) ((derivedTensor X).map
        ((derivedPullbackPushforwardAdjunction f).counit.app E))) (derivedPushforward f) ≫
    (Functor.associator _ _ _).hom

instance instCommShiftProjectionFormulaHom (f : X ⟶ Y) (E : DerivedCategory (Sheaves X)) :
    NatTrans.CommShift (projectionFormulaHom f E) ℤ := by
  dsimp only [projectionFormulaHom]
  infer_instance

/-- The transpose of a natural transformation under an adjunction, written out. -/
private lemma projectionFormula_app_diagram {C D : Type*} [Category* C] [Category* D] {L : C ⥤ D}
    {R : D ⥤ C} (adj : L ⊣ R) {T : C ⥤ C ⥤ C} {T' : D ⥤ D ⥤ D}
    (α : Functor.uncurry.obj T ⋙ L ⟶ L.prod L ⋙ Functor.uncurry.obj T') (E : D) (K : C) :
    ((Functor.rightUnitor _).inv ≫ Functor.whiskerLeft (T.obj (R.obj E)) adj.unit ≫
      (Functor.associator _ _ _).inv ≫
      Functor.whiskerRight (Functor.bifunctorComparisonRight α (R.obj E) ≫
        Functor.whiskerLeft L (T'.map (adj.counit.app E))) R ≫
          (Functor.associator _ _ _).hom).app K =
      CategoryTheory.adjunctionTensorMap adj (Functor.uncurry.obj T) (Functor.uncurry.obj T') α
        E K := by
  rw [CategoryTheory.adjunctionTensorMap, Adjunction.homEquiv_unit]
  simp

/-- The component at `K` of the projection formula morphism is AxiomMath's morphism $\mathbf Rf_*E
\otimes^{\mathbf L} K \to \mathbf Rf_*(E \otimes^{\mathbf L} \mathbf Lf^*K)$. -/
lemma projectionFormulaHom_app (f : X ⟶ Y) (E : DerivedCategory (Sheaves X))
    (K : DerivedCategory (Sheaves Y)) :
    (projectionFormulaHom f E).app K =
      DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap f.toLRSHom.toShHom E K :=
  projectionFormula_app_diagram (derivedPullbackPushforwardAdjunction f)
    (DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso f.toLRSHom.toShHom).hom E K

/-- The projection formula (AxiomMath, Stacks 08EU): the morphism `projectionFormulaHom` is an
isomorphism on complexes with quasi-coherent cohomology, for `f` quasi-compact and
quasi-separated. -/
theorem isIso_projectionFormulaHom_app (f : X ⟶ Y) [QuasiCompact f] [QuasiSeparated f]
    (E : DerivedCategory (Sheaves X))
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Sheaves X) j).obj E).IsQuasicoherent)
    (K : DerivedCategory (Sheaves Y))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Sheaves Y) j).obj K).IsQuasicoherent) :
    IsIso ((projectionFormulaHom f E).app K) := by
  rw [projectionFormulaHom_app]
  exact DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_quasiCoherent
    f E hE K hK

/-! ### The transform of a section -/

/-- The morphism $\mathbf Rs_*\mathcal O_X \otimes^{\mathbf L} K \to \mathbf Rs_*\mathbf Ls^*K$. -/
def pushforwardStructureSheafTensorHom (s : X ⟶ Y) :
    (derivedTensor Y).obj ((derivedPushforward s).obj (structureSheaf X)) ⟶
      derivedPullback s ⋙ derivedPushforward s :=
  projectionFormulaHom s (structureSheaf X) ≫
    Functor.whiskerLeft (derivedPullback s)
      (Functor.whiskerRight (derivedTensorUnitHom X) (derivedPushforward s) ≫
        (Functor.leftUnitor _).hom)

instance instCommShiftPushforwardStructureSheafTensorHom (s : X ⟶ Y) :
    NatTrans.CommShift (pushforwardStructureSheafTensorHom s) ℤ := by
  dsimp only [pushforwardStructureSheafTensorHom]
  infer_instance

/-- The morphism `pushforwardStructureSheafTensorHom` is an isomorphism on complexes with
quasi-coherent cohomology, for `s` quasi-compact and quasi-separated. -/
theorem isIso_pushforwardStructureSheafTensorHom_app (s : X ⟶ Y) [QuasiCompact s]
    [QuasiSeparated s] (K : DerivedCategory (Sheaves Y))
    (hK : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Sheaves Y) j).obj K).IsQuasicoherent) :
    IsIso ((pushforwardStructureSheafTensorHom s).app K) := by
  have := isIso_projectionFormulaHom_app s (structureSheaf X)
    (isQuasicoherent_homology_structureSheaf X) K hK
  rw [pushforwardStructureSheafTensorHom, NatTrans.comp_app]
  infer_instance

section Section

variable (s : X ⟶ Y) {p₁ p₂ : Y ⟶ X} (w₁ : s ≫ p₁ = 𝟙 X) (w₂ : s ≫ p₂ = 𝟙 X)

/-- For a common section `s` of `p₁` and `p₂`, the isomorphism
$\mathbf R(p_1)_*\mathbf Rs_*\mathbf Ls^*\mathbf L(p_2)^*N \cong N$. -/
def pullbackPushforwardSectionIso :
    (derivedPullback p₂ ⋙ derivedPullback s) ⋙ derivedPushforward s ⋙ derivedPushforward p₁ ≅
      𝟭 (DerivedCategory (Sheaves X)) :=
  Functor.isoWhiskerRight (derivedPullbackFactorIso s p₂ (𝟙 X) w₂) _ ≪≫
    Functor.isoWhiskerLeft _ (derivedPushforwardFactorIso s p₁ (𝟙 X) w₁) ≪≫
      (derivedUnitIso (𝟙 X)).symm

instance instCommShiftPullbackPushforwardSectionIsoHom :
    NatTrans.CommShift (pullbackPushforwardSectionIso s w₁ w₂).hom ℤ := by
  dsimp only [pullbackPushforwardSectionIso, Iso.trans_hom, Functor.isoWhiskerRight_hom,
    Functor.isoWhiskerLeft_hom, Iso.symm_hom]
  infer_instance

/-- For a common section `s` of `p₁` and `p₂`, the morphism
$\mathbf R(p_1)_*(\mathbf Rs_*\mathcal O_X \otimes^{\mathbf L} \mathbf L(p_2)^*N) \to N$, natural in
`N`: the projection formula for `s` followed by the identifications `s ≫ p₁ = 𝟙` and
`s ≫ p₂ = 𝟙`. -/
def sectionTransformHom :
    derivedPullback p₂ ⋙ (derivedTensor Y).obj ((derivedPushforward s).obj (structureSheaf X)) ⋙
      derivedPushforward p₁ ⟶ 𝟭 (DerivedCategory (Sheaves X)) :=
  Functor.whiskerLeft (derivedPullback p₂)
      (Functor.whiskerRight (pushforwardStructureSheafTensorHom s) (derivedPushforward p₁) ≫
        (Functor.associator _ _ _).hom) ≫
    (Functor.associator _ _ _).inv ≫ (pullbackPushforwardSectionIso s w₁ w₂).hom

instance instCommShiftSectionTransformHom :
    NatTrans.CommShift (sectionTransformHom s w₁ w₂) ℤ := by
  dsimp only [sectionTransformHom]
  infer_instance

/-- For a common section `s` of `p₁` and `p₂` that is quasi-compact and quasi-separated, the
morphism `sectionTransformHom` is an isomorphism on complexes with quasi-coherent cohomology (the
projection formula, AxiomMath, Stacks 08EU; the derived pullback preserves quasi-coherence of the
cohomology, AxiomMath, Stacks 08DW). -/
theorem isIso_sectionTransformHom_app [QuasiCompact s] [QuasiSeparated s]
    (N : DerivedCategory (Sheaves X))
    (hN : ∀ j : ℤ, ((DerivedCategory.homologyFunctor (Sheaves X) j).obj N).IsQuasicoherent) :
    IsIso ((sectionTransformHom s w₁ w₂).app N) := by
  have := isIso_pushforwardStructureSheafTensorHom_app s ((derivedPullback p₂).obj N)
    (DCAG.Duality.isQuasicoherent_homology_derivedPullback_anyModel p₂ N hN)
  rw [sectionTransformHom, NatTrans.comp_app, Functor.whiskerLeft_app, NatTrans.comp_app,
    Functor.whiskerRight_app]
  infer_instance

end Section

end AlgebraicGeometry.Scheme.Modules
