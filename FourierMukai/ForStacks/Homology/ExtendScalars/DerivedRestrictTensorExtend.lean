/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Homology.ExtendScalars.DerivedRestrictTensorUnit
public import FourierMukai.ForStacks.Homology.ExtendScalars.RestrictTensorExtend

/-!
# Derived extension of scalars as a derived tensor product of bimodules

In the situation of `FourierMukai.ForStacks.Homology.ExtendScalars.DerivedRestrictTensorUnit`, let
`P` be a complex of `C₁`-modules whose extension of scalars to `D` is isomorphic to `S[0]`, for a
homomorphism `μ : D → S` with a section `e`, and computes the derived one.  Then `P ⊗ᴸ_B X` is the
derived extension of scalars of `X` along `g = μ ∘ i₂ : C₂ → S`, naturally in the object `X` of
`D(C₂)`.  The tensor product with such a complex on the other side is treated by the symmetry of the
derived tensor product.

## Main definitions

* `CochainComplex.ExtendScalars.derivedBimoduleCompExtendIso`: the isomorphism.
* `CochainComplex.ExtendScalars.derivedBimoduleCompCommIso`: the symmetry.

## Main results

* `CochainComplex.ExtendScalars.derivedBimoduleCompExtendIso_hom_app_comp_comparison`: the value of
  the isomorphism on K-flat complexes.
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

section Comm

variable {C₁ C₂ D E : Type u} [CommRing C₁] [CommRing C₂] [CommRing D] [CommRing E] (e : E →+* D)
  (i₁ : C₁ →+* D) (i₂ : C₂ →+* D)

/-- The symmetry `P ⊗ᴸ_B Q ≅ Q ⊗ᴸ_B P` of the derived tensor product of bimodules, from the symmetry
of the derived tensor product over `D`. -/
def derivedBimoduleCompCommIso :
    derivedBimoduleComp e i₁ i₂ ≅ (derivedBimoduleComp e i₂ i₁).flip :=
  Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight (Functor.isoWhiskerRight
    (derivedTensorProductKoszulBraiding D).iso _) _)

end Comm

section Extend

variable {C₁ C₂ D S : Type u} [CommRing C₁] [CommRing C₂] [CommRing D] [CommRing S] {i₁ : C₁ →+* D}
  {i₂ : C₂ →+* D} {e : S →+* D} {μ : D →+* S} {g : C₂ →+* S} (hμi : μ.comp i₂ = g)
  (hμe : μ.comp e = RingHom.id S) {P : CochainComplex (ModuleCat.{u} C₁) ℤ}
  (θ : (mapCochainComplex i₁).obj P ≅ retractComplex μ) {δ : ((mapCochainComplex i₁).obj P).X 0}
  (hδ : θ.hom.f 0 δ = singleMk (show S from 1))
  (hP : IsIso ((extendScalarsComparison i₁).app P))

set_option quotPrecheck false in
/-- The inclusion of the K-flat complexes of `C₂`-modules. -/
local notation "ιᶠ" => (kFlatComplexes (curriedTensor (ModuleCat C₂))).ι

include hP in
/-- If the derived extension of scalars of the complex `P` along `i₁` is computed by `D ⊗_{C₁} P`,
then the canonical morphism from `P ⊗ᴸ_B M` to the complex `P ⊗_B M` is an isomorphism for all
K-flat complexes `M`. -/
lemma isIso_whiskerLeft_derivedBimoduleCompComparison :
    IsIso (Functor.whiskerLeft ιᶠ ((derivedBimoduleCompComparison e i₁ i₂).app P)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun M ↦ isIso_derivedBimoduleCompComparison_app_app_of_isIso (i₂ := i₂) (f := e) (P := P)
    hP (M := M.obj) M.property

variable (g) in
/-- The canonical morphism from the derived to the termwise extension of scalars along `g : C₂ → S`
is an isomorphism on K-flat complexes. -/
lemma isIso_whiskerLeft_extendScalarsComparison :
    IsIso (Functor.whiskerLeft ιᶠ (extendScalarsComparison g)) := by
  rw [NatTrans.isIso_iff_isIso_app]
  exact fun M ↦ isIso_extendScalarsComparison_app g M.obj M.property

/-- The isomorphism `P ⊗ᴸ_B M ≅ S ⊗ᴸ_{C₂} M` for K-flat complexes `M`. -/
def derivedBimoduleCompExtendKFlatIso :
    KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₂)) ⋙
        (derivedBimoduleComp e i₁ i₂).obj (DerivedCategory.Q.obj P) ≅
      KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₂)) ⋙
        (totalDerivedExtensionScalars.{u, u, u} g).functor :=
  haveI := isIso_whiskerLeft_derivedBimoduleCompComparison (e := e) (i₂ := i₂) hP
  haveI := isIso_whiskerLeft_extendScalarsComparison g
  asIso (Functor.whiskerLeft ιᶠ ((derivedBimoduleCompComparison e i₁ i₂).app P)) ≪≫
    Functor.isoWhiskerLeft ιᶠ (Functor.isoWhiskerRight
      (restrictTensorExtendNatIso hμi hμe θ hδ) DerivedCategory.Q) ≪≫
    (asIso (Functor.whiskerLeft ιᶠ (extendScalarsComparison g))).symm

/-- **Derived extension of scalars as a tensor product.** The isomorphism
`P ⊗ᴸ_B X ≅ S ⊗ᴸ_{C₂} X`, natural in `X` in `D(C₂)`. -/
def derivedBimoduleCompExtendIso :
    (derivedBimoduleComp e i₁ i₂).obj (DerivedCategory.Q.obj P) ≅
      (totalDerivedExtensionScalars.{u, u, u} g).functor :=
  (Localization.fullyFaithfulWhiskeringLeft
    (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₂)))
      (kFlatComplexQuasiIso _) _).preimageIso (derivedBimoduleCompExtendKFlatIso hμi hμe θ hδ hP)

/-- The diagram chase in the proof of `derivedBimoduleCompExtendIso_hom_app_comp_comparison`. -/
private lemma derivedBimoduleCompExtend_diagram {𝒟 : Type*} [Category* 𝒟] {X Y Z W : 𝒟}
    (α : X ≅ Y) (φ : Y ≅ Z) (β : W ≅ Z) :
    (α ≪≫ φ ≪≫ β.symm).hom ≫ β.hom = α.hom ≫ φ.hom := by
  simp only [Iso.trans_hom, Iso.symm_hom, Category.assoc, Iso.inv_hom_id, Category.comp_id]

/-- On a K-flat complex `M`, the isomorphism `P ⊗ᴸ_B M ≅ S ⊗ᴸ_{C₂} M` is the one of complexes. -/
lemma derivedBimoduleCompExtendIso_hom_app_comp_comparison
    {M : CochainComplex (ModuleCat.{u} C₂) ℤ} (hM : M.KFlat) :
    (derivedBimoduleCompExtendIso hμi hμe θ hδ hP).hom.app (DerivedCategory.Q.obj M) ≫
        (extendScalarsComparison g).app M =
      ((derivedBimoduleCompComparison e i₁ i₂).app P).app M ≫
        DerivedCategory.Q.map (restrictTensorExtendIso hμi hμe θ M).hom := by
  let Ψ := derivedBimoduleCompExtendKFlatIso hμi hμe θ hδ hP
  have h₁ : (derivedBimoduleCompExtendIso hμi hμe θ hδ hP).hom.app (DerivedCategory.Q.obj M) =
      Ψ.hom.app ⟨M, hM⟩ :=
    congrArg (fun τ ↦ NatTrans.app τ ⟨M, hM⟩) ((Localization.fullyFaithfulWhiskeringLeft
      (KFlatBifunctor.kFlatComplexQ (curriedTensor (ModuleCat.{u} C₂)))
        (kFlatComplexQuasiIso _) _).map_preimage Ψ.hom)
  have := isIso_whiskerLeft_derivedBimoduleCompComparison (e := e) (i₂ := i₂) hP
  have := isIso_whiskerLeft_extendScalarsComparison g
  rw [h₁]
  exact congrArg (fun τ ↦ NatTrans.app τ ⟨M, hM⟩) (derivedBimoduleCompExtend_diagram
    (asIso (Functor.whiskerLeft ιᶠ ((derivedBimoduleCompComparison e i₁ i₂).app P)))
    (Functor.isoWhiskerLeft ιᶠ (Functor.isoWhiskerRight
      (restrictTensorExtendNatIso hμi hμe θ hδ) DerivedCategory.Q))
    (asIso (Functor.whiskerLeft ιᶠ (extendScalarsComparison g))))

end Extend

end CochainComplex.ExtendScalars
