/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.BoundedCoherentComplexes
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.CoheratorRevisited
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.TwistedInverseImage.QcqsRightAdjoint
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.SupportedQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategoryModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Pullback
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Bridge.Pushforward
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Equivalence.Generation

/-!
# Integral transforms whose kernel is the structure sheaf of a closed subscheme

Let $Y_1$ and $Y_2$ be schemes over $S$ and $W \subset Y_1 \times_S Y_2$ a closed subscheme with
projections $p_i \colon W \to Y_i$.  The integral transform with kernel $\mathcal{O}_W$ is the
pullback to $W$ followed by the derived direct image to $Y_2$, so it is an equivalence as soon as
the latter functor is.

## Main results

* `DCAG.IntegralTransform.isEquivalenceOn_fourierMukai_of_isClosedImmersion`: this statement
  for the bounded complexes with coherent cohomology.

## Implementation notes

AxiomMath has the restricted functors on the derived categories of the instance
`Scheme.Modules.hasDerivedCategory` and the integral transforms on those of the instance
`HasDerivedCategory.standard`; the equivalence `derivedEquivalence` compares the two.
-/

public noncomputable section

open CategoryTheory Limits AlgebraicGeometry DCAG.DerivedModel DCAG.Duality
open DCAG.CategoricalPreliminaries
open DCAG.Perfect (derivedEquivalence)

universe u

namespace DCAG.IntegralTransform

section Transport

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]

/-- An equivalence between full subcategories, transported along fully faithful functors whose
images contain the full subcategories of the target. -/
theorem isEquivalenceOn_of_fullyFaithful {P₁ : ObjectProperty C₁} {P₂ : ObjectProperty C₂}
    {Q₁ : ObjectProperty D₁} {Q₂ : ObjectProperty D₂} [Q₁.IsClosedUnderIsomorphisms]
    [Q₂.IsClosedUnderIsomorphisms] (e₁ : C₁ ⥤ D₁) (e₂ : C₂ ⥤ D₂) [e₁.Full] [e₁.Faithful]
    [e₂.Full] [e₂.Faithful] (h₁ : ∀ X, Q₁ (e₁.obj X) ↔ P₁ X) (h₂ : ∀ X, Q₂ (e₂.obj X) ↔ P₂ X)
    (h₁' : Q₁ ≤ e₁.essImage) (h₂' : Q₂ ≤ e₂.essImage) {F : C₁ ⥤ C₂} {G : D₁ ⥤ D₂}
    (α : F ⋙ e₂ ≅ e₁ ⋙ G) (hF : IsEquivalenceOn P₁ P₂ F) : IsEquivalenceOn Q₁ Q₂ G := by
  obtain ⟨hF₀, hF⟩ := hF
  let E₁ : P₁.FullSubcategory ⥤ Q₁.FullSubcategory :=
    Q₁.lift (P₁.ι ⋙ e₁) fun X ↦ (h₁ X.obj).2 X.property
  let E₂ : P₂.FullSubcategory ⥤ Q₂.FullSubcategory :=
    Q₂.lift (P₂.ι ⋙ e₂) fun X ↦ (h₂ X.obj).2 X.property
  have : E₁.EssSurj := ⟨fun X ↦ by
    obtain ⟨Y, ⟨i⟩⟩ := h₁' X.obj X.property
    exact ⟨⟨Y, (h₁ Y).1 (Q₁.prop_of_iso i.symm X.property)⟩, ⟨Q₁.isoMk i⟩⟩⟩
  have : E₂.EssSurj := ⟨fun X ↦ by
    obtain ⟨Y, ⟨i⟩⟩ := h₂' X.obj X.property
    exact ⟨⟨Y, (h₂ Y).1 (Q₂.prop_of_iso i.symm X.property)⟩, ⟨Q₂.isoMk i⟩⟩⟩
  have : E₁.IsEquivalence := {}
  have : E₂.IsEquivalence := {}
  let F' := P₂.lift (P₁.ι ⋙ F) fun X ↦ hF₀ X.obj X.property
  have : F'.IsEquivalence := hF
  let i : (F' ⋙ E₂) ⋙ Q₂.ι ≅ E₁ ⋙ Q₁.ι ⋙ G := P₁.ι.isoWhiskerLeft α
  exact Equivalence.isEquivalenceOn_of_iso (E₁.inv ⋙ F' ⋙ E₂)
    (E₁.inv.isoWhiskerLeft i ≪≫
      Functor.isoWhiskerRight E₁.asEquivalence.counitIso (Q₁.ι ⋙ G))

end Transport

open DerivedCategoryB

variable {W Y₁ Y₂ : Scheme.{u}}

section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

/-- A bounded complex with coherent cohomology in the standard derived category comes from one with
quasi-coherent cohomology in the derived category of `Scheme.Modules.hasDerivedCategory`. -/
private theorem boundedCoherentDerived_le_essImage (Z : Scheme.{u}) :
    boundedCoherentDerived Z ≤ (ObjectProperty.ι _ ⋙ (derivedEquivalence
      (Scheme.Modules.hasDerivedCategory Z) (HasDerivedCategory.standard Z.Modules)).functor :
        quasiCoherentDerivedCategory Z ⥤ _).essImage := fun X hX ↦ by
  let e := derivedEquivalence (Scheme.Modules.hasDerivedCategory Z)
    (HasDerivedCategory.standard Z.Modules)
  have : (SheafOfModules.isQuasicoherent Z.ringCatSheaf :
      ObjectProperty Z.Modules).IsClosedUnderIsomorphisms :=
    inferInstanceAs (SheafOfModules.isQuasicoherent Z.ringCatSheaf).IsClosedUnderIsomorphisms
  let i : e.functor.obj (e.inverse.obj X) ≅ X := e.counitIso.app X
  have h := boundedCoherentDerived_le_isQuasicoherent Z X hX
  have h' := (@derivedCategoryB_modelEquiv_functor_obj_iff Z.Modules _ inferInstance _ this
    (Scheme.Modules.hasDerivedCategory Z) (HasDerivedCategory.standard Z.Modules) _).1
      (ObjectProperty.prop_of_iso _ i.symm h)
  exact ⟨⟨e.inverse.obj X, h'⟩, ⟨i⟩⟩

end

attribute [local instance 10000] HasDerivedCategory.standard

/-- The functor $\mathbf{R}p_{2*}\mathbf{L}p_1^*$ of the standard derived categories restricts to an
equivalence of the bounded complexes with coherent cohomology, if the functor on the complexes with
quasi-coherent cohomology does. -/
theorem isEquivalenceOn_derivedPullback_comp_derivedPushforward (p₁ : W ⟶ Y₁) (p₂ : W ⟶
    Y₂) [CompactSpace Y₂]
    [QuasiCompact p₂] [QuasiSeparated p₂]
    (h : IsEquivalenceOn (boundedCoherent Y₁) (boundedCoherent Y₂)
      (quasiCoherentDerivedPullback' p₁ ⋙
        DerivedPushforward.qcqsRestrictedDerivedPushforward p₂)) :
    IsEquivalenceOn (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      (Scheme.Modules.derivedPullback p₁ ⋙ Scheme.Modules.derivedPushforward p₂) := by
  let s (Z : Scheme.{u}) := Scheme.Modules.hasDerivedCategory Z
  let t (Z : Scheme.{u}) := HasDerivedCategory.standard Z.Modules
  let e (Z : Scheme.{u}) := derivedEquivalence (s Z) (t Z)
  let a : derivedPullback p₁ ⋙ (e W).functor ≅ (e Y₁).functor ⋙ Scheme.Modules.derivedPullback p₁ :=
    derivedPullbackModelEquivIso p₁.toLRSHom.toShHom (s W) (t W) (s Y₁) (t Y₁)
  let b : @derivedPushforward _ _ p₂ (s W) (s Y₂) ⋙ (e Y₂).functor ≅
      (e W).functor ⋙ Scheme.Modules.derivedPushforward p₂ :=
    schemeDerivedPushforwardModelEquivIso p₂ (s W) (s Y₂) (t W) (t Y₂)
  let c : (derivedPullback p₁ ⋙ @derivedPushforward _ _ p₂ (s W) (s Y₂)) ⋙ (e Y₂).functor ≅
      (e Y₁).functor ⋙ Scheme.Modules.derivedPullback p₁ ⋙ Scheme.Modules.derivedPushforward p₂ :=
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ b ≪≫ (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight a _ ≪≫ Functor.associator _ _ _
  exact isEquivalenceOn_of_fullyFaithful (ObjectProperty.ι _ ⋙ (e Y₁).functor)
    (ObjectProperty.ι _ ⋙ (e Y₂).functor) boundedCoherentDerived_iff boundedCoherentDerived_iff
    (boundedCoherentDerived_le_essImage Y₁) (boundedCoherentDerived_le_essImage Y₂)
    (Functor.isoWhiskerLeft (ObjectProperty.ι _) c) h

/-- **The integral transform with kernel the structure sheaf of a closed subscheme.**  Let `W` be a
closed subscheme of $Y_1 \times_S Y_2$ with projections $p_i$.  If the pullback to `W` followed by
the derived direct image to $Y_2$ is an equivalence of the bounded complexes with coherent
cohomology, then so is the integral transform with kernel $\mathcal{O}_W$. -/
theorem isEquivalenceOn_fourierMukai_of_isClosedImmersion {S : Scheme.{u}} [CompactSpace Y₂]
    (f₁ : Y₁ ⟶ S) (f₂ : Y₂ ⟶ S) (s : W ⟶ pullback f₁ f₂) [IsClosedImmersion s]
    [QuasiCompact (s ≫ pullback.snd f₁ f₂)] [QuasiSeparated (s ≫ pullback.snd f₁ f₂)]
    (h : IsEquivalenceOn (boundedCoherent Y₁) (boundedCoherent Y₂)
      (quasiCoherentDerivedPullback' (s ≫ pullback.fst f₁ f₂) ⋙
        DerivedPushforward.qcqsRestrictedDerivedPushforward (s ≫ pullback.snd f₁ f₂))) :
    IsEquivalenceOn (boundedCoherentDerived Y₁) (boundedCoherentDerived Y₂)
      (fourierMukai f₁ f₂ ((Scheme.Modules.derivedPushforward s).obj (derivedUnitObject W))) :=
  Equivalence.isEquivalenceOn_of_natIso (fourierMukaiDerivedPushforwardUnitIso f₁ f₂ s).symm
    (isEquivalenceOn_derivedPullback_comp_derivedPushforward _ _ h)

end DCAG.IntegralTransform
