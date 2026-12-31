/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/DerivedMonoidalInstanceIndependence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.CohomologyOfSheaves.StrictlyPerfectRestriction.RestrictModules
public import Preliminaries.Categories.Monoidal.InvertibleTransport
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.InstanceIndependence
public import Preliminaries.MoreOnAlgebra.DerivedCategory.ModelComparisonTransport
public import SchemeTheory.PropertiesOfSchemes.DerivedMonoidal

/-!
# Invertible objects of a derived category in two models

`HasDerivedCategory C` chooses a localization of the complexes at the quasi-isomorphisms, and the
monoidal structure given by K-flat resolutions depends on the choice. Whether the image `Q K` of a
complex `K` is invertible does not.

## Main results

* `CochainComplex.KFlatMonoidal.isInvertible_Q_iff`: invertibility of `Q K` in terms of K-flat
  complexes
* `CochainComplex.KFlatMonoidal.isInvertible_Q_transfer`: it is the same in any two models;
  `AlgebraicGeometry.Scheme.Modules.isInvertible_Q_transfer` for modules on a scheme.
* `AlgebraicGeometry.Scheme.Modules.isInvertible_standard_iff`: the standard and the locally small
  model of `D(𝒪_X)`
-/

-- The locally small model of `D(𝒪_X)`, which is not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory

universe w w' v u

namespace CochainComplex.KFlatMonoidal

variable (A : Type u) [Category.{v} A] [Abelian A] [MonoidalCategory A]
  [(curriedTensor A).Additive] [∀ X : A, ((curriedTensor A).obj X).Additive]
  [∀ (X₁ X₂ : GradedObject ℤ A), GradedObject.HasTensor X₁ X₂]
  [∀ X₁ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).obj X₁)]
  [∀ X₂ : A, PreservesColimit (Functor.empty.{0} A) ((curriedTensor A).flip.obj X₂)]
  [∀ X₁ X₂ X₃ X₄ : GradedObject ℤ A, GradedObject.HasTensor₄ObjExt X₁ X₂ X₃ X₄]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensor₁₂Tensor X₁ X₂ X₃]
  [∀ X₁ X₂ X₃ : GradedObject ℤ A, GradedObject.HasGoodTensorTensor₂₃ X₁ X₂ X₃]
  [BraidedCategory (CochainComplex A ℤ)]
  (hres : ∀ G : CochainComplex A ℤ, ∃ (P : CochainComplex A ℤ) (f : P ⟶ G),
    CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧ QuasiIso f)

/-- The image `Q K` of a complex is invertible in `D(A)` if and only if there are K-flat complexes
`P` and `P'` with `Q P ≅ Q K`, `Q (P ⊗ P') ≅ Q 𝟙` and `Q (P' ⊗ P) ≅ Q 𝟙`. -/
theorem isInvertible_Q_iff [HasDerivedCategory.{w} A] (K : CochainComplex A ℤ) :
    letI := derivedMonoidal A hres
    IsInvertible (DerivedCategory.Q.obj K) ↔
      ∃ P P' : CochainComplex A ℤ, CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P ∧
        CochainComplex.KFlatBifunctor.KFlat (curriedTensor A) P' ∧
        Nonempty (DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj K) ∧
        Nonempty (DerivedCategory.Q.obj (P ⊗ P') ≅
          DerivedCategory.Q.obj (𝟙_ (CochainComplex A ℤ))) ∧
        Nonempty (DerivedCategory.Q.obj (P' ⊗ P) ≅
          DerivedCategory.Q.obj (𝟙_ (CochainComplex A ℤ))) := by
  let := derivedMonoidal A hres
  constructor
  · rintro ⟨h⟩
    obtain ⟨P, f, hP, hf⟩ := hres K
    obtain ⟨P', f', hP', hf'⟩ := hres (DerivedCategory.Q.objPreimage h.inv)
    let eP : DerivedCategory.Q.obj P ≅ DerivedCategory.Q.obj K := asIso (DerivedCategory.Q.map f)
    let eP' : DerivedCategory.Q.obj P' ≅ h.inv :=
      asIso (DerivedCategory.Q.map f') ≪≫ DerivedCategory.Q.objObjPreimageIso h.inv
    exact ⟨P, P', hP, hP', ⟨eP⟩,
      ⟨(derivedTensorIso A hres hP hP').symm ≪≫ tensorIso eP eP' ≪≫ h.isoLeft ≪≫
        derivedUnitIso A hres⟩,
      ⟨(derivedTensorIso A hres hP' hP).symm ≪≫ tensorIso eP' eP ≪≫ h.isoRight ≪≫
        derivedUnitIso A hres⟩⟩
  · rintro ⟨P, P', hP, hP', ⟨eP⟩, ⟨e₁⟩, ⟨e₂⟩⟩
    exact ⟨⟨DerivedCategory.Q.obj P',
      whiskerRightIso eP.symm _ ≪≫ derivedTensorIso A hres hP hP' ≪≫ e₁ ≪≫
        (derivedUnitIso A hres).symm,
      whiskerLeftIso _ eP.symm ≪≫ derivedTensorIso A hres hP' hP ≪≫ e₂ ≪≫
        (derivedUnitIso A hres).symm⟩⟩

/-- If the image of a complex `K` is invertible in one model of `D(A)`, then it is in any other. -/
theorem isInvertible_Q_transfer (inst₁ : HasDerivedCategory.{w} A)
    (inst₂ : HasDerivedCategory.{w'} A) (K : CochainComplex A ℤ)
    (h : letI := inst₁; letI := derivedMonoidal A hres
      IsInvertible (DerivedCategory.Q.obj K)) :
    letI := inst₂; letI := derivedMonoidal A hres
    IsInvertible (DerivedCategory.Q.obj K) := by
  obtain ⟨P, P', hP, hP', ⟨eP⟩, ⟨e₁⟩, ⟨e₂⟩⟩ :=
    (let := inst₁; isInvertible_Q_iff A hres K).1 h
  exact (let := inst₂; isInvertible_Q_iff A hres K).2
    ⟨P, P', hP, hP', ⟨DerivedCategory.transferQObjIso inst₁ inst₂ _ _ eP⟩,
      ⟨DerivedCategory.transferQObjIso inst₁ inst₂ _ _ e₁⟩,
      ⟨DerivedCategory.transferQObjIso inst₁ inst₂ _ _ e₂⟩⟩

end CochainComplex.KFlatMonoidal

namespace DCAG.SheafOfModules.DerivedMonoidal

variable {C : Type u} [SmallCategory.{u} C] {J : GrothendieckTopology C}
  (R : Sheaf J CommRingCat.{u})
variable [HasSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

attribute [local instance] SheafOfModules.monoidalCategorySheafTensor
  SheafOfModules.symmetricCategorySheafTensor SheafOfModules.monoidalPreadditiveSheafTensor
  SheafOfModules.monoidalClosedSheafTensor
  SheafOfModules.preservesColimit_tensorRight_sheafTensor
  CochainComplex.symmetricCategory

/-- If the image of a complex of modules on a ringed site is invertible in one model of the derived
category, with the monoidal structure of [Stacks, Tag 0FPT], then it is in any other. -/
theorem isInvertible_Q_transfer (inst₁ : HasDerivedCategory.{w} (Mod R))
    (inst₂ : HasDerivedCategory.{w'} (Mod R)) (K : Complexes R)
    (h : @MonoidalCategory.IsInvertible _ _ (@derivedMonoidal C _ J R _ _ inst₁)
      ((@DerivedCategory.Q (Mod R) _ _ inst₁).obj K)) :
    @MonoidalCategory.IsInvertible _ _ (@derivedMonoidal C _ J R _ _ inst₂)
      ((@DerivedCategory.Q (Mod R) _ _ inst₂).obj K) :=
  CochainComplex.KFlatMonoidal.isInvertible_Q_transfer (Mod R) (exists_kFlat_resolution R)
    inst₁ inst₂ K h

end DCAG.SheafOfModules.DerivedMonoidal

namespace AlgebraicGeometry.Scheme.Modules

variable (X : Scheme.{u})

/-- If the image of a complex of modules on a scheme is invertible in one model of `D(𝒪_X)`, then it
is in any other. -/
theorem isInvertible_Q_transfer (inst₁ : HasDerivedCategory.{w} X.Modules)
    (inst₂ : HasDerivedCategory.{w'} X.Modules) (K : CochainComplex X.Modules ℤ)
    (h : @MonoidalCategory.IsInvertible _ _ (@derivedMonoidal X inst₁)
      ((@DerivedCategory.Q X.Modules _ _ inst₁).obj K)) :
    @MonoidalCategory.IsInvertible _ _ (@derivedMonoidal X inst₂)
      ((@DerivedCategory.Q X.Modules _ _ inst₂).obj K) :=
  DCAG.SheafOfModules.DerivedMonoidal.isInvertible_Q_transfer (C := X.Opens) X.sheaf
    inst₁ inst₂ K h

/-- Let `E₁` and `E₂` be isomorphic to the images of one complex in two models. If `E₁` is
invertible, then so is `E₂`. -/
private theorem isInvertible_of_iso_Q_transfer (inst₁ : HasDerivedCategory.{w} X.Modules)
    (inst₂ : HasDerivedCategory.{w'} X.Modules) (K : CochainComplex X.Modules ℤ)
    (E₁ : @DerivedCategory X.Modules _ _ inst₁) (E₂ : @DerivedCategory X.Modules _ _ inst₂)
    (e₁ : (@DerivedCategory.Q X.Modules _ _ inst₁).obj K ≅ E₁)
    (e₂ : (@DerivedCategory.Q X.Modules _ _ inst₂).obj K ≅ E₂)
    (h : @MonoidalCategory.IsInvertible _ _ (@derivedMonoidal X inst₁) E₁) :
    @MonoidalCategory.IsInvertible _ _ (@derivedMonoidal X inst₂) E₂ :=
  @isInvertible_of_iso _ _ (@derivedMonoidal X inst₂) _ _ e₂
    (isInvertible_Q_transfer X inst₁ inst₂ K
      (@isInvertible_of_iso _ _ (@derivedMonoidal X inst₁) _ _ e₁.symm h))

/-- An object of `D(𝒪_X)` is invertible in the standard model if and only if it is in the locally
small one; the two have the same objects. -/
theorem isInvertible_standard_iff (E : DerivedCategory X.Modules) :
    @MonoidalCategory.IsInvertible
        (@DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) _
        (@derivedMonoidal X (HasDerivedCategory.standard _)) E ↔
      @MonoidalCategory.IsInvertible (DerivedCategory X.Modules) _ (derivedMonoidal X) E := by
  let C := DerivedCategory.Q.objPreimage E
  let e : DerivedCategory.Q.obj C ≅ E := DerivedCategory.Q.objObjPreimageIso E
  let e' : @Iso (@DerivedCategory X.Modules _ _ (HasDerivedCategory.standard _)) _
      ((@DerivedCategory.Q X.Modules _ _ (HasDerivedCategory.standard _)).obj C) E :=
    (DCAG.DerivedModel.schemeModulesComparison X).inverse.mapIso e
  exact ⟨isInvertible_of_iso_Q_transfer X _ _ C _ _ e' e,
    isInvertible_of_iso_Q_transfer X _ _ C _ _ e e'⟩

end AlgebraicGeometry.Scheme.Modules
