/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.QuasiCompactInduction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.RelativeDescentDerivedHom.RestrictToSmaller
public import SchemeTheory.CohomologyOfSchemes.CompactOpenInduction.Basic
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.DerivedFunctors
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Modules.TildeDerivedPullback
public import Preliminaries.DerivedCategories.HomotopyCategory.KFlatNatTransCommShift
public import Preliminaries.MoreOnAlgebra.DerivedTensorProduct.DerivedExtensionScalars

/-!
# The derived pullback between affine schemes, and shifts

For a homomorphism `φ : A ⟶ B` of commutative rings, the isomorphism
`AlgebraicGeometry.tildeDerivedPullbackIso` between the derived pullback of `X~` along `Spec φ` and
`(B ⊗ᴸ_A X)~` commutes with the shifts of `X` in `D(A)`.  It is determined by the canonical
morphisms to the pullback and to the extension of scalars of complexes (AxiomMath's
`AlgebraicGeometry.affinePullbackComparison_fac`), which commute with the shifts.

## Main results

* `AlgebraicGeometry.instCommShiftTildeDerivedPullbackIsoHom`: the statement.

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry

open CochainComplex.DerivedExtensionScalars
open DCAG.DerivedPullback (derivedPullbackComplexComparison)

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

attribute [local instance 10000] AlgebraicGeometry.extendScalarsSpec_additive

/-- The canonical morphism from the derived pullback of a complex to its termwise pullback commutes
with the shifts. -/
instance instCommShiftDerivedPullbackComplexComparison {X Y : RingedSpace.{u, u}} (g : X ⟶ Y) :
    NatTrans.CommShift (derivedPullbackComplexComparison g) ℤ := by
  dsimp only [derivedPullbackComplexComparison]
  infer_instance

variable {A B : CommRingCat.{u}} (φ : A ⟶ B)

/-- The derived pullback along `Spec φ` commutes with the shifts. -/
instance instCommShiftSpecDerivedPullback : (SpecModules.derivedPullback φ).CommShift ℤ :=
  Scheme.Modules.instCommShiftDerivedPullback (Spec.map φ)

/-- The isomorphism between the pullback of the complex of sheaves of a complex and the complex of
sheaves of its extension of scalars commutes with the shifts. -/
instance instCommShiftTildePullbackComplexIsoHom :
    NatTrans.CommShift (tildePullbackComplexIso A B φ).hom ℤ := by
  have h₁ : NatTrans.CommShift (Functor.mapHomologicalComplexCompIso
      (Iso.refl (ModuleCat.extendScalars.{u, u, u} φ.hom ⋙ tilde.functor B))
        (ComplexShape.up ℤ)).hom ℤ := inferInstance
  have h₂ := NatTrans.CommShift.of_iso_inv (Functor.mapHomologicalComplexCompIso
    (Iso.refl (ModuleCat.extendScalars.{u, u, u} φ.hom ⋙ tilde.functor B)) (ComplexShape.up ℤ)) ℤ
  have h₃ : NatTrans.CommShift (NatIso.mapHomologicalComplex (pullbackTildeIso A B φ)
      (ComplexShape.up ℤ)).hom ℤ :=
    inferInstanceAs (NatTrans.CommShift (NatTrans.mapHomologicalComplex
      (pullbackTildeIso A B φ).hom (ComplexShape.up ℤ)) ℤ)
  dsimp only [tildePullbackComplexIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- For a complex `K` of `A`-modules, the complex of sheaves of `K` in the derived category is `K~`,
naturally in `K`. -/
def specDerivedTildeFactors (A : CommRingCat.{u}) :
    DerivedCategory.Q ⋙ specDerivedTilde A ⟶ specTildeComplex A ⋙ DerivedCategory.Q :=
  (specTilde A).mapDerivedCategoryFactors.hom

/-- The comparison of `M ↦ M~` on complexes with its derived functor commutes with the shifts. -/
instance instCommShiftSpecDerivedTildeFactors (A : CommRingCat.{u}) :
    NatTrans.CommShift (specDerivedTildeFactors A) ℤ :=
  inferInstanceAs (NatTrans.CommShift (specTilde A).mapDerivedCategoryFactors.hom ℤ)

/-- The comparison of `M ↦ M~` on complexes with its derived functor is an isomorphism. -/
instance instIsIsoSpecDerivedTildeFactors (A : CommRingCat.{u}) :
    IsIso (specDerivedTildeFactors A) :=
  (specTilde A).mapDerivedCategoryFactors.isIso_hom

/-- For a complex `K` of `A`-modules, the canonical morphism from
$(B \otimes^{\mathbf L}_A K)^\sim$ to the complex of sheaves of the termwise extension of scalars of
`K`, natural in `K`. -/
def extendScalarsTildeToComplex :
    DerivedCategory.Q ⋙ (totalDerivedExtensionScalars.{u, u, u} φ.hom).functor ⋙
        specDerivedTilde B ⟶
      ((ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        specTildeComplex B) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (extendScalarsComparison φ.hom) _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ (specDerivedTildeFactors B) ≫
      (Functor.associator _ _ _).inv

/-- The morphism `extendScalarsTildeToComplex` commutes with the shifts. -/
instance instCommShiftExtendScalarsTildeToComplex :
    NatTrans.CommShift (extendScalarsTildeToComplex φ) ℤ := by
  dsimp only [extendScalarsTildeToComplex]
  infer_instance

/-- The termwise pullback of complexes of modules along `Spec φ`. -/
def specPullbackComplex :
    CochainComplex (SpecModules A) ℤ ⥤ CochainComplex (SpecModules B) ℤ :=
  (Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex (ComplexShape.up ℤ)

/-- The termwise pullback of complexes along `Spec φ` commutes with the shifts. -/
instance instCommShiftSpecPullbackComplex : (specPullbackComplex φ).CommShift ℤ :=
  inferInstanceAs (((Scheme.Modules.pullback (Spec.map φ)).mapHomologicalComplex
    (ComplexShape.up ℤ)).CommShift ℤ)

/-- The canonical morphism from the derived pullback along `Spec φ` of a complex to its termwise
pullback. -/
def specDerivedPullbackToComplex :
    DerivedCategory.Q ⋙ SpecModules.derivedPullback φ ⟶ specPullbackComplex φ ⋙ DerivedCategory.Q :=
  derivedPullbackComplexComparison (Spec.map φ).toLRSHom.toShHom

/-- The morphism from the derived pullback to the termwise pullback commutes with the shifts. -/
instance instCommShiftSpecDerivedPullbackToComplex :
    NatTrans.CommShift (specDerivedPullbackToComplex φ) ℤ :=
  instCommShiftDerivedPullbackComplexComparison (Spec.map φ).toLRSHom.toShHom

/-- The termwise pullback of `K~` along `Spec φ` is $(B \otimes_A K)^\sim$, naturally in the
complex `K` (AxiomMath's `tildePullbackComplexIso`, Stacks 01I9). -/
def specTildePullbackComplexIso : specTildeComplex A ⋙ specPullbackComplex φ ≅
    (ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      specTildeComplex B :=
  tildePullbackComplexIso A B φ

/-- The isomorphism from the termwise pullback of `K~` to $(B \otimes_A K)^\sim$ commutes with the
shifts. -/
instance instCommShiftSpecTildePullbackComplexIsoHom :
    NatTrans.CommShift (specTildePullbackComplexIso φ).hom ℤ :=
  instCommShiftTildePullbackComplexIsoHom φ

/-- For a complex `K` of `A`-modules, the canonical morphism from the derived pullback of `K~` along
`Spec φ` to the complex of sheaves of the termwise extension of scalars of `K`, natural in `K`. -/
def tildeDerivedPullbackToComplex :
    DerivedCategory.Q ⋙ specDerivedTilde A ⋙ SpecModules.derivedPullback φ ⟶
      ((ModuleCat.extendScalars.{u, u, u} φ.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        specTildeComplex B) ⋙ DerivedCategory.Q :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (specDerivedTildeFactors A) (SpecModules.derivedPullback φ) ≫
      (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft (specTildeComplex A)
        (specDerivedPullbackToComplex φ) ≫ (Functor.associator _ _ _).inv ≫
          Functor.whiskerRight (specTildePullbackComplexIso φ).hom DerivedCategory.Q

/-- The morphism `tildeDerivedPullbackToComplex` commutes with the shifts. -/
instance instCommShiftTildeDerivedPullbackToComplex :
    NatTrans.CommShift (tildeDerivedPullbackToComplex φ) ℤ := by
  dsimp only [tildeDerivedPullbackToComplex]
  infer_instance

/-- The diagram chase in the proof of `instCommShiftTildeDerivedPullbackIsoHom`: identities in a
composition can be dropped. -/
private lemma tildeDerivedPullback_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z W V V' : 𝒟} {η : X ⟶ Y}
    {β₁ : Y ⟶ Z} {β₂ : Z ⟶ W} {γ₁ : X ⟶ V} {γ₂ : V ⟶ V'} {γ₃ : V' ⟶ W}
    (w : η ≫ 𝟙 _ ≫ β₁ ≫ 𝟙 _ ≫ β₂ = ((𝟙 _ ≫ γ₁ ≫ 𝟙 _) ≫ γ₂) ≫ 𝟙 _ ≫ γ₃ ≫ 𝟙 _) :
    η ≫ 𝟙 _ ≫ β₁ ≫ 𝟙 _ ≫ β₂ ≫ 𝟙 _ = 𝟙 _ ≫ γ₁ ≫ 𝟙 _ ≫ γ₂ ≫ 𝟙 _ ≫ γ₃ := by
  simpa using w

/-- The isomorphism between the derived pullback of `X~` along `Spec φ` and $(B \otimes^{\mathbf
L}_A X)^\sim$ commutes with the shifts of `X`. -/
instance instCommShiftTildeDerivedPullbackIsoHom :
    NatTrans.CommShift (tildeDerivedPullbackIso φ).hom ℤ := by
  refine CochainComplex.KFlatBifunctor.commShift_of_comp_eq_of_kFlat _
    (extendScalarsTildeToComplex φ) (tildeDerivedPullbackToComplex φ) (fun K hK ↦ ?_) fun K _ ↦ ?_
  · have := isIso_extendScalarsComparison_app φ.hom K hK
    dsimp only [extendScalarsTildeToComplex]
    simp only [NatTrans.comp_app, Functor.whiskerRight_app, Functor.whiskerLeft_app]
    infer_instance
  · exact tildeDerivedPullback_diagram (AlgebraicGeometry.affinePullbackComparison_fac A B φ K)

end AlgebraicGeometry
