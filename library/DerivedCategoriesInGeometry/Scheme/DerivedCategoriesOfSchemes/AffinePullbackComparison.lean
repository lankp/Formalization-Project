/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedTilde/AffinePullbackComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QuasiCoherentPullback
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Exactness
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.QuasiCoherentAdjoint
public import Preliminaries.DerivedCategories.BrownRepresentabilityShrinkHoms
public import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
public import Preliminaries.DerivedCategories.DerivedCategory.DerivedLimits
public import Preliminaries.DerivedCategories.DistinguishedOfIso
public import Preliminaries.DerivedCategories.MapTotalComplex
public import Preliminaries.MoreOnAlgebra.HomComplex.DerivedAdjunction
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensorUniverse
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.Unconditional
public import Preliminaries.CohomologyOfSheaves.KFlat.TildeStalkKFlat
public import Preliminaries.MoreOnAlgebra.Tor.DerivedChangeOfRings
public import Preliminaries.MoreOnAlgebra.Tor.KFlatDerivedFunctor
public import SchemeTheory.Schemes.Modules.TildeExactness
public import SchemeTheory.Schemes.QuasiCoherent.AffineTildeComplexes

/-!
# The affine comparison of derived pullback and derived extension of scalars

Let `f : R ⟶ S` be a homomorphism of commutative rings. There is a natural isomorphism
`Lf^*(M̃) ≅ (S ⊗ᴸ_R M)~` for `M` in `D(R)` [Stacks, Tag 08DW], part (2). Both sides are left derived
functors of functors on complexes that are isomorphic by [Stacks, Tag 01I9]. The derived categories
are given by arbitrary models.

## Main definitions

* `DCAG.DerivedPullback.derivedPullbackComplexComparison`: the canonical map `Lg^* K ⟶ g^* K` for
  complexes `K`.
* `AlgebraicGeometry.specDerivedPullback`: the derived pullback along `Spec f`.
* `AlgebraicGeometry.affinePullbackComparison`: the isomorphism `Lf^*(M̃) ≅ (S ⊗ᴸ_R M)~`.

## Main results

* `AlgebraicGeometry.affinePullbackComparison_fac`: on complexes the comparison is compatible with
  the isomorphism `f^*(M̃) ≅ (S ⊗_R M)~`.

## References

* [Stacks Project, Tag 08DW](https://stacks.math.columbia.edu/tag/08DW)
* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open CochainComplex.DerivedExtensionScalars

universe w₁ w₂ w₃ w₄ u

namespace DCAG.DerivedPullback

/-! ### Derived pullback of K-flat complexes -/

/-- The canonical map `Lg^* K ⟶ g^* K`, natural in the complex `K`. -/
def derivedPullbackComplexComparison {X Y : RingedSpace.{u, u}} (g : X ⟶ Y)
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))] :
    DerivedCategory.Q ⋙ DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g ⟶
      (modulePullback g).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q :=
  Functor.whiskerRight
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing Y))).inv
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback g) ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullbackComparison g) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight ((modulePullback g).mapHomotopyCategoryFactors
      (ComplexShape.up ℤ)).hom DerivedCategory.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft _
      (DerivedCategory.quotientCompQhIso (SheafOfModules.{u} (structureSheafRing X))).hom

/-- The canonical map `Lg^* K ⟶ g^* K` is an isomorphism for a K-flat complex `K`. -/
theorem isIso_derivedPullbackComplexComparison_app_of_kFlat
    {X Y : RingedSpace.{u, u}} (g : X ⟶ Y)
    [HasDerivedCategory.{w₁} (SheafOfModules.{u} (structureSheafRing X))]
    [HasDerivedCategory.{w₂} (SheafOfModules.{u} (structureSheafRing Y))]
    (K : CochainComplex (SheafOfModules.{u} (structureSheafRing Y)) ℤ)
    (hK : DCAG.Cohomology.KFlatDerivedPullback.KFlatComplex Y K) :
    IsIso ((derivedPullbackComplexComparison g).app K) := by
  have := DCAG.Cohomology.KFlatDerivedPullback.isIso_derivedPullbackComparison_app_of_kFlat g
    K hK
  dsimp only [derivedPullbackComplexComparison]
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

end DCAG.DerivedPullback

namespace AlgebraicGeometry

open DCAG.DerivedPullback

/-! ### The two functors on complexes of modules -/

variable (R S : CommRingCat.{u}) (f : R ⟶ S)

/-- The derived pullback `D(𝒪_{Spec R}) ⥤ D(𝒪_{Spec S})` along `Spec f`. It is reducible, so that
lemmas on `derivedPullback` apply to it. -/
abbrev specDerivedPullback {R S : CommRingCat.{u}} (f : R ⟶ S)
    [h₁ : HasDerivedCategory.{w₁} (Spec S).Modules]
    [h₂ : HasDerivedCategory.{w₂} (Spec R).Modules] :
    DerivedCategory (Spec R).Modules ⥤ DerivedCategory (Spec S).Modules :=
  @DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPullback _ _
    (Spec.map f).toLRSHom.toShHom h₁ h₂
    (@DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.hasLeftDerivedFunctor_pullbackOnHomotopy
      _ _ _ h₁)

-- This instance is the one of `AffineTildeComplexes`; it takes precedence over the other ones.
attribute [local instance 10000] extendScalarsSpec_additive

variable [h₁ : HasDerivedCategory.{w₁} (Spec S).Modules]
  [h₂ : HasDerivedCategory.{w₂} (Spec R).Modules]
  [HasDerivedCategory.{w₃} (ModuleCat.{u} R)] [HasDerivedCategory.{w₄} (ModuleCat.{u} S)]

/-- The functor `M ↦ f^*(M̃)` from complexes to the derived category. It is reducible, so that
lemmas on composite functors apply to it. -/
abbrev tildePullbackComplex :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (Spec S).Modules :=
  (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (Scheme.Modules.pullback (Spec.map f)).mapHomologicalComplex
      (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The functor `M ↦ (S ⊗_R M)~` from complexes to the derived category. It is reducible, so that
lemmas on composite functors apply to it. -/
abbrev extendScalarsTildeComplex :
    CochainComplex (ModuleCat.{u} R) ℤ ⥤ DerivedCategory (Spec S).Modules :=
  (ModuleCat.extendScalars.{u, u, u} f.hom).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
    (tilde.functor S).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q

/-- The isomorphism `f^*(M̃) ≅ (S ⊗_R M)~` in the derived category, for complexes `M`. -/
def tildePullbackComplexCompQIso :
    tildePullbackComplex R S f ≅ extendScalarsTildeComplex R S f :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tildePullbackComplexIso R S f) DerivedCategory.Q ≪≫
    Functor.associator _ _ _

/-! ### The two comparisons with functors on complexes -/

/-- On a complex `M` the functor `M ↦ Lf^*(M̃)` is `Lf^*` of the complex of sheaves `M̃`. -/
def tildeDerivedPullbackFactor :
    DerivedCategory.Q ⋙ ((tilde.functor R).mapDerivedCategory ⋙ specDerivedPullback f) ≅
      (tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Q ⋙ specDerivedPullback f) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (tilde.functor R).mapDerivedCategoryFactors
      (specDerivedPullback f) ≪≫
    Functor.associator _ _ _

/-- The canonical map `Lf^*(M̃) ⟶ f^*(M̃)` for complexes `M`. -/
def tildeDerivedPullbackComparison :
    DerivedCategory.Q ⋙ ((tilde.functor R).mapDerivedCategory ⋙ specDerivedPullback f) ⟶
      tildePullbackComplex R S f :=
  (tildeDerivedPullbackFactor R S f).hom ≫
    Functor.whiskerLeft ((tilde.functor R).mapHomologicalComplex (ComplexShape.up ℤ))
      (@derivedPullbackComplexComparison _ _ (Spec.map f).toLRSHom.toShHom h₁ h₂)

/-- On a complex `M` the sheaf associated with `S ⊗_R M` is computed in each degree. -/
def extendScalarsTildeFactor :
    extensionOfScalarsComplexGeneral.{u, u, u} f.hom ⋙
        (tilde.functor S).mapDerivedCategory ≅ extendScalarsTildeComplex R S f :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft ((ModuleCat.extendScalars.{u, u, u} f.hom).mapHomologicalComplex
      (ComplexShape.up ℤ)) (tilde.functor S).mapDerivedCategoryFactors

/-- The canonical map `(S ⊗ᴸ_R M)~ ⟶ (S ⊗_R M)~` for complexes `M`. -/
def extendScalarsTildeComparison :
    DerivedCategory.Q ⋙ ((totalDerivedExtensionScalars.{u, u, u} f.hom).functor ⋙
        (tilde.functor S).mapDerivedCategory) ⟶ extendScalarsTildeComplex R S f :=
  (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (totalDerivedExtensionScalars.{u, u, u} f.hom).comparison
      (tilde.functor S).mapDerivedCategory ≫
    (extendScalarsTildeFactor R S f).hom

/-! ### Both sides are left derived functors -/

omit h₂ [HasDerivedCategory.{w₄} (ModuleCat.{u} S)] in
/-- Let `G` and `G'` be additive functors and `β` a natural map from `F` to their composite on
complexes. If `β` is an isomorphism on K-flat complexes, then `F` is a left derived functor. -/
private theorem isLeftDerivedFunctor_comp_of_isIso_on_kFlat {B : Type*} [Category* B]
    [Preadditive B] (G : ModuleCat.{u} R ⥤ B) [G.Additive]
    (G' : B ⥤ (Spec S).Modules) [G'.Additive]
    (F : DerivedCategory (ModuleCat.{u} R) ⥤ DerivedCategory (Spec S).Modules)
    (β : DerivedCategory.Q ⋙ F ⟶ G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
      G'.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    (hβ : ∀ K : CochainComplex (ModuleCat.{u} R) ℤ, CochainComplex.KFlat.{u, u} K →
      IsIso (β.app K)) :
    F.IsLeftDerivedFunctor β (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) :=
  CochainComplex.DerivedTensor.KFlatDerived.isLeftDerivedFunctor_of_isIso_on_kFlat _
    (G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      G'.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh)
    (mapHomologicalComplexCompFactors _ _ _
      (mapHomologicalComplexCompFactors _ _ _
        (DerivedCategory.quotientCompQhIso (Spec S).Modules))) _ _ hβ

omit h₂ in
/-- The functor `M ↦ (S ⊗ᴸ_R M)~` is the left derived functor of `M ↦ (S ⊗_R M)~`. -/
theorem isLeftDerivedFunctor_extendScalarsTilde :
    ((totalDerivedExtensionScalars.{u, u, u} f.hom).functor ⋙
        (tilde.functor S).mapDerivedCategory).IsLeftDerivedFunctor
      (extendScalarsTildeComparison R S f)
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := by
  refine isLeftDerivedFunctor_comp_of_isIso_on_kFlat R S _ _ _ _ (fun K hK ↦ ?_)
  have := (totalDerivedExtensionScalars.{u, u, u} f.hom).comparison_isIso_of_kFlat K hK
  dsimp only [extendScalarsTildeComparison]
  simp only [NatTrans.comp_app, Functor.whiskerRight_app]
  infer_instance

omit [HasDerivedCategory.{w₄} (ModuleCat.{u} S)] in
/-- The functor `M ↦ Lf^*(M̃)` is the left derived functor of `M ↦ f^*(M̃)`. -/
theorem isLeftDerivedFunctor_tildeDerivedPullback :
    ((tilde.functor R).mapDerivedCategory ⋙ specDerivedPullback f).IsLeftDerivedFunctor
      (tildeDerivedPullbackComparison R S f)
      (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ)) := by
  refine isLeftDerivedFunctor_comp_of_isIso_on_kFlat R S _ _ _ _ (fun K hK ↦ ?_)
  have h : IsIso ((tildeDerivedPullbackFactor R S f).hom.app K) :=
    ((tildeDerivedPullbackFactor R S f).app K).isIso_hom
  dsimp only [tildeDerivedPullbackComparison]
  rw [NatTrans.comp_app]
  exact @IsIso.comp_isIso _ _ _ _ _ _ _ h
    (@isIso_derivedPullbackComplexComparison_app_of_kFlat _ _ (Spec.map f).toLRSHom.toShHom h₁ h₂ _
      (DCAG.TildeStalk.kFlatComplex_tilde R K hK))

/-! ### The comparison -/

/-- The natural isomorphism `Lf^*(M̃) ≅ (S ⊗ᴸ_R M)~` for `M` in `D(R)`. -/
def affinePullbackComparison :
    (tilde.functor R).mapDerivedCategory ⋙ specDerivedPullback f ≅
      (totalDerivedExtensionScalars.{u, u, u} f.hom).functor ⋙
        (tilde.functor S).mapDerivedCategory :=
  have := isLeftDerivedFunctor_extendScalarsTilde R S f
  have := isLeftDerivedFunctor_tildeDerivedPullback R S f
  Functor.leftDerivedNatIso _ _ (tildeDerivedPullbackComparison R S f)
    (extendScalarsTildeComparison R S f)
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (tildePullbackComplexCompQIso R S f)

/-- For a complex `M` the isomorphism `Lf^*(M̃) ≅ (S ⊗ᴸ_R M)~` and the isomorphism
`f^*(M̃) ≅ (S ⊗_R M)~` commute with the canonical maps. -/
theorem affinePullbackComparison_fac (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    (affinePullbackComparison R S f).hom.app (DerivedCategory.Q.obj M) ≫
        (extendScalarsTildeComparison R S f).app M =
      (tildeDerivedPullbackComparison R S f).app M ≫
        (tildePullbackComplexCompQIso R S f).hom.app M := by
  have := isLeftDerivedFunctor_extendScalarsTilde R S f
  have := isLeftDerivedFunctor_tildeDerivedPullback R S f
  exact Functor.leftDerivedNatTrans_app _ _ (tildeDerivedPullbackComparison R S f)
    (extendScalarsTildeComparison R S f)
    (HomologicalComplex.quasiIso (ModuleCat.{u} R) (ComplexShape.up ℤ))
    (tildePullbackComplexCompQIso R S f).hom M

end AlgebraicGeometry

end
