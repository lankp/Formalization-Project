/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.Functors.LiftNatTrans
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorAssoc
public import Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.RestrictTensorRetract

/-!
# The unit for derived tensor products of bimodules

In the situation of
`Preliminaries.MoreOnAlgebra.TensorProductOfBimodules.DerivedRestrictTensorAssoc`, let
`P` be a complex of `C₁`-modules whose extension of scalars to `D` is isomorphic to `C₂[0]`, for a
common retraction `μ : D → C₂` of `e` and `i₂`, and computes the derived one.  Then there is an
isomorphism `P ⊗ᴸ_B X ≅ X`, natural in the object `X` of `D(C₂)`, and it is compatible with the
associativity isomorphism.

## Main definitions

* `CochainComplex.ExtendScalars.derivedBimoduleCompUnitIso`: the isomorphism.

## Main results

* `CochainComplex.ExtendScalars.derivedBimoduleCompUnitIso_hom_app_Q`: its value on complexes.
* `CochainComplex.ExtendScalars.derivedRestrictTensorAssocIso_hom_comp_unit`: the compatibility with
  the associativity isomorphism.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars
  CochainComplex.KFlatBifunctor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

section Unit

variable {C₁ C₂ D : Type u} [CommRing C₁] [CommRing C₂] [CommRing D] {i₁ : C₁ →+* D}
  {i₂ e : C₂ →+* D} {μ : D →+* C₂} (hμi : μ.comp i₂ = RingHom.id C₂)
  (hμe : μ.comp e = RingHom.id C₂) {P : CochainComplex (ModuleCat.{u} C₁) ℤ}
  (θ : (mapCochainComplex i₁).obj P ≅ retractComplex μ) {δ : ((mapCochainComplex i₁).obj P).X 0}
  (hδ : θ.hom.f 0 δ = singleMk (show C₂ from 1))

include hδ in
/-- The canonical morphism `P ⊗ᴸ_B M ⟶ M` for a complex `M`, natural in `M`. -/
def derivedBimoduleCompUnitComparison :
    DerivedCategory.Q ⋙ (derivedBimoduleComp e i₁ i₂).obj (DerivedCategory.Q.obj P) ⟶
      DerivedCategory.Q ⋙ 𝟭 (DerivedCategory (ModuleCat.{u} C₂)) where
  app M := ((derivedBimoduleCompComparison e i₁ i₂).app P).app M ≫
    DerivedCategory.Q.map (restrictTensorUnitIso hμi hμe θ M).hom
  naturality M M' g := by
    have h₁ := ((derivedBimoduleCompComparison e i₁ i₂).app P).naturality g
    have h₂ := (DerivedCategory.Q.map_comp _ _).symm.trans ((congrArg DerivedCategory.Q.map
      (restrictTensorUnitIso_hom_naturality hμi hμe θ hδ g)).trans (DerivedCategory.Q.map_comp _ _))
    exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h₁)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm))

variable (hP : IsIso ((extendScalarsComparison i₁).app P))

include hP in
/-- The canonical morphism from `P ⊗ᴸ_B M` to `P ⊗_B M` is an isomorphism for `M` K-flat, if the
derived extension of scalars of `P` along `i₁` is computed termwise. -/
lemma isIso_derivedBimoduleCompComparison_app_app_of_isIso {E : Type u} [CommRing E]
    {f : E →+* D} {M : CochainComplex (ModuleCat.{u} C₂) ℤ} (hM : M.KFlat) :
    IsIso (((derivedBimoduleCompComparison f i₁ i₂).app P).app M) :=
  have := isIso_derivedRestrictTensorComparison_app_app f i₂ ((mapCochainComplex i₁).obj P) hM
  (((derivedRestrictTensor f i₂).mapIso (asIso ((extendScalarsComparison i₁).app P))).app _ ≪≫
    asIso (((derivedRestrictTensorComparison f i₂).app ((mapCochainComplex i₁).obj P)).app
      M)).isIso_hom

include hP in
/-- If the derived extension of scalars of `P` along `i₁` is computed termwise, the morphism
`P ⊗ᴸ_B X ⟶ X`, natural in `X` in `D(C₂)`, which is induced by `derivedBimoduleCompUnitComparison`,
is an isomorphism. -/
lemma isIso_liftNatTrans_derivedBimoduleCompUnitComparison :
    IsIso (DerivedCategory.liftNatTrans (derivedBimoduleCompUnitComparison hμi hμe θ hδ)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro X
  obtain ⟨K, p, hK, hp⟩ :=
    OneSided.exists_kFlat_quasiIso (R := C₂) (DerivedCategory.Q.objPreimage X)
  have := isIso_derivedBimoduleCompComparison_app_app_of_isIso (f := e) (i₂ := i₂) hP hK
  have h : IsIso ((derivedBimoduleCompUnitComparison (i₁ := i₁) hμi hμe θ hδ).app K) :=
    (asIso (((derivedBimoduleCompComparison e i₁ i₂).app P).app K) ≪≫
      DerivedCategory.Q.mapIso (restrictTensorUnitIso hμi hμe θ K)).isIso_hom
  rw [← DerivedCategory.liftNatTrans_app_Q] at h
  exact (NatTrans.isIso_app_iff_of_iso _
    (asIso (DerivedCategory.Q.map p) ≪≫ DerivedCategory.Q.objObjPreimageIso X)).mp h

/-- The unit isomorphism `P ⊗ᴸ_B X ≅ X`, natural in `X` in `D(C₂)`. -/
def derivedBimoduleCompUnitIso :
    (derivedBimoduleComp e i₁ i₂).obj (DerivedCategory.Q.obj P) ≅ 𝟭 _ :=
  haveI := isIso_liftNatTrans_derivedBimoduleCompUnitComparison hμi hμe θ hδ hP
  asIso (DerivedCategory.liftNatTrans (derivedBimoduleCompUnitComparison hμi hμe θ hδ))

/-- The unit isomorphism does not depend on the element of `P` that corresponds to `1`. -/
lemma derivedBimoduleCompUnitIso_congr {δ' : ((mapCochainComplex i₁).obj P).X 0}
    (hδ' : θ.hom.f 0 δ' = singleMk (show C₂ from 1)) (h : δ = δ') :
    derivedBimoduleCompUnitIso hμi hμe θ hδ hP = derivedBimoduleCompUnitIso hμi hμe θ hδ' hP := by
  subst h
  rfl

/-- On a complex `M`, the unit isomorphism is the canonical morphism to `P ⊗_B M` followed by the
unit isomorphism of complexes. -/
lemma derivedBimoduleCompUnitIso_hom_app_Q (M : CochainComplex (ModuleCat.{u} C₂) ℤ) :
    (derivedBimoduleCompUnitIso hμi hμe θ hδ hP).hom.app (DerivedCategory.Q.obj M) =
      ((derivedBimoduleCompComparison e i₁ i₂).app P).app M ≫
        DerivedCategory.Q.map (restrictTensorUnitIso hμi hμe θ M).hom :=
  DerivedCategory.liftNatTrans_app_Q _ M

end Unit

section Assoc

variable {B C C₁ C₂ D : Type u} [CommRing B] [CommRing C] [CommRing C₁] [CommRing C₂] [CommRing D]
  {a : B →+* C₁} {j : B →+* C₁} {a' : B →+* C₂} {j' : C →+* C₂} {i₁ : C₁ →+* D} {i₂ : C₂ →+* D}
  {e : C₂ →+* D}
  (hsq : IsPushout (CommRingCat.ofHom a') (CommRingCat.ofHom j) (CommRingCat.ofHom i₂)
    (CommRingCat.ofHom i₁))
  (ha : i₁.comp a = e.comp a') (hj : e.comp j' = i₂.comp j') (ha' : a'.Flat)
  {ν : C₁ →+* B} (hνj : ν.comp j = RingHom.id B) (hνa : ν.comp a = RingHom.id B)
  {μ : D →+* C₂} (hμi : μ.comp i₂ = RingHom.id C₂) (hμe : μ.comp e = RingHom.id C₂)
  {P : CochainComplex (ModuleCat.{u} C₁) ℤ} (θ : P ≅ retractComplex ν)
  (θ' : (mapCochainComplex i₁).obj P ≅ retractComplex μ) {δ : P.X 0}
  (hδ : θ.hom.f 0 δ = singleMk (show B from 1))
  (hδ' : θ'.hom.f 0 (ModuleCat.ExtendScalars.mk i₁ 1 δ) = singleMk (show C₂ from 1))
  (hP : IsIso ((extendScalarsComparison i₁).app P))
  (υ : (derivedRestrictTensor a j).obj (DerivedCategory.Q.obj P) ⟶ 𝟭 _)
  (hυ : ∀ M : CochainComplex (ModuleCat.{u} B) ℤ, M.KFlat → υ.app (DerivedCategory.Q.obj M) =
    derivedRestrictTensorComparisonApp a j P M ≫
      DerivedCategory.Q.map (restrictTensorUnitIso hνj hνa θ M).hom)

/-- The diagram chase for the left hand side of
`derivedRestrictTensorAssocIso_hom_comp_unit_of_kFlat`. -/
private lemma assoc_comp_unit_diagram {𝒟 𝒟' : Type*} [Category* 𝒟] [Category* 𝒟'] (F : 𝒟 ⥤ 𝒟')
    {X₀ X₁ X₂ : 𝒟} {S K K' K'' : 𝒟'} (A : S ⟶ F.obj X₀) (γ : X₀ ⟶ X₁) (l : X₁ ⟶ X₂)
    (c : F.obj X₂ ⟶ K) (c' : F.obj X₁ ⟶ K') (l' : K' ⟶ K) (α : S ⟶ K'') (φ : K'' ⟶ K')
    (u : K'' ⟶ K) (w₁ : F.map l ≫ c = c' ≫ l') (w₂ : A ≫ F.map γ ≫ c' = α ≫ φ)
    (w₃ : φ ≫ l' = u) : (A ≫ F.map (γ ≫ l)) ≫ c = α ≫ u := by
  rw [Category.assoc, F.map_comp, Category.assoc, w₁, ← Category.assoc (F.map γ),
    ← Category.assoc A, w₂, Category.assoc, w₃]

include hδ hδ' hυ in
/-- The compatibility of the associativity with a natural transformation `υ : P ⊗ᴸ_B Z ⟶ Z` which on
K-flat complexes is the unit isomorphism of complexes, for K-flat complexes. -/
lemma derivedRestrictTensorAssocIso_hom_comp_unit_of_kFlat
    {Q : CochainComplex (ModuleCat.{u} C₂) ℤ} (hQ : Q.KFlat)
    {M : CochainComplex (ModuleCat.{u} C) ℤ} (hM : M.KFlat) :
    (((derivedRestrictTensorAssocIso hsq ha hj ha').hom.app (DerivedCategory.Q.obj P)).app
        (DerivedCategory.Q.obj Q)).app (DerivedCategory.Q.obj M) ≫
      ((derivedRestrictTensor a' j').map ((derivedBimoduleCompUnitIso hμi hμe θ' hδ' hP).hom.app
        (DerivedCategory.Q.obj Q))).app (DerivedCategory.Q.obj M) =
    υ.app (((derivedRestrictTensor a' j').obj (DerivedCategory.Q.obj Q)).obj
      (DerivedCategory.Q.obj M)) := by
  let c := derivedRestrictTensorComparisonApp a' j' Q M
  have hc : IsIso c := isIso_derivedRestrictTensorComparison_app_app a' j' Q hM
  rw [← cancel_mono c, derivedBimoduleCompUnitIso_hom_app_Q]
  have h₁ := derivedRestrictTensorComparisonApp_naturality_left a' j'
    (restrictTensorUnitIso hμi hμe θ' Q).hom M
  have h₂ := derivedRestrictTensorAssocIso_comparison hsq ha hj ha' P Q M
  have h₃ := (DerivedCategory.Q.map_comp _ _).symm.trans (congrArg DerivedCategory.Q.map
    (restrictTensorAssocIso_hom_comp_unit hsq ha hj hνj hνa hμi hμe θ θ' hδ hδ' Q M))
  refine (assoc_comp_unit_diagram ((derivedRestrictTensor a' j').flip.obj
    (DerivedCategory.Q.obj M)) _ _ _ _ _ _ _ _ _ h₁ h₂ h₃).trans ?_
  have h₄ := υ.naturality c
  rw [hυ _ (kFlat_restrictTensor a' j' ha' hQ hM)] at h₄
  exact (Category.assoc _ _ _).trans h₄

/-- Two natural transformations of bifunctors which agree at `(X, Y)` agree at isomorphic
objects. -/
private lemma bifunctor_app_eq_of_iso {𝒟₁ 𝒟₂ 𝒟 : Type*} [Category* 𝒟₁] [Category* 𝒟₂] [Category* 𝒟]
    {F G : 𝒟₁ ⥤ 𝒟₂ ⥤ 𝒟} {σ τ : F ⟶ G} {X X' : 𝒟₁} {Y Y' : 𝒟₂} (f : X ≅ X') (g : Y ≅ Y')
    (w : (σ.app X).app Y = (τ.app X).app Y) : (σ.app X').app Y' = (τ.app X').app Y' := by
  have w₁ : (σ.app X').app Y = (τ.app X').app Y := by
    have hσ := NatTrans.congr_app (σ.naturality f.hom) Y
    have hτ := NatTrans.congr_app (τ.naturality f.hom) Y
    simp only [NatTrans.comp_app] at hσ hτ
    rw [← cancel_epi ((F.map f.hom).app Y), hσ, hτ, w]
  rw [← cancel_epi ((F.obj X').map g.hom), (σ.app X').naturality, (τ.app X').naturality, w₁]

include hδ hδ' hυ in
/-- **The associativity and the unit.** Let `υ : P ⊗ᴸ_B Z ⟶ Z` be a natural transformation which on
a K-flat complex `M` is the comparison `P ⊗ᴸ_B M ⟶ P ⊗_B M` followed by the unit isomorphism of
complexes.  The associativity isomorphism `P ⊗ᴸ_B (X ⊗ᴸ_C Y) ≅ (P ⊗ᴸ_B X) ⊗ᴸ_C Y` followed by the
unit isomorphism `P ⊗ᴸ_B X ≅ X` is `υ` at `X ⊗ᴸ_C Y`. -/
theorem derivedRestrictTensorAssocIso_hom_comp_unit (X : DerivedCategory (ModuleCat.{u} C₂))
    (Y : DerivedCategory (ModuleCat.{u} C)) :
    (((derivedRestrictTensorAssocIso hsq ha hj ha').hom.app (DerivedCategory.Q.obj P)).app X).app
        Y ≫ ((derivedRestrictTensor a' j').map
          ((derivedBimoduleCompUnitIso hμi hμe θ' hδ' hP).hom.app X)).app Y =
      υ.app (((derivedRestrictTensor a' j').obj X).obj Y) := by
  have h₂ := Localization.essSurj
    (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₂))) (kFlatComplexQuasiIso _)
  have h₃ := Localization.essSurj
    (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C))) (kFlatComplexQuasiIso _)
  obtain ⟨Q, ⟨f⟩⟩ := h₂.mem_essImage X
  obtain ⟨M, ⟨g⟩⟩ := h₃.mem_essImage Y
  exact bifunctor_app_eq_of_iso
    (σ := (derivedRestrictTensorAssocIso hsq ha hj ha').hom.app (DerivedCategory.Q.obj P) ≫
      Functor.whiskerRight (derivedBimoduleCompUnitIso hμi hμe θ' hδ' hP).hom
        (derivedRestrictTensor a' j'))
    (τ := Functor.whiskerLeft (derivedRestrictTensor a' j')
      ((Functor.whiskeringRight _ _ _).map υ)) f g
    (derivedRestrictTensorAssocIso_hom_comp_unit_of_kFlat hsq ha hj ha' hνj hνa hμi hμe θ θ' hδ hδ'
      hP υ hυ Q.property M.property)

end Assoc

end CochainComplex.ExtendScalars
