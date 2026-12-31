/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/BaseChangeComparison/TensorBifunctorCompare.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import Preliminaries.MoreOnAlgebra.Dualizing.Complexes.Uniqueness
public import Preliminaries.MoreOnAlgebra.TensorBifunctorIsoGeneral

/-!
# Uniqueness of the derived tensor product

A derived tensor product on `D(R)` is a bifunctor that is exact in each variable, together with a
natural isomorphism with the total tensor product on K-flat complexes. Any two of them are
isomorphic as bifunctors.

## Main results

* `Dualizing.uniqueDerivedTensorGeneralNatIso`: any two derived tensor products are isomorphic
* `Dualizing.derivedHomAdjunctionTensorNatIsoCompare`: the derived tensor products of the two
  tensor-Hom adjunctions, over `R` and over its lift to a larger universe, are isomorphic

## References

* [Stacks Project, Tag 0A63](https://stacks.math.columbia.edu/tag/0A63)
* [Stacks Project, Tag 068I](https://stacks.math.columbia.edu/tag/068I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Functor
open scoped MonoidalCategory
open CochainComplex.DerivedTensor
open ModuleSystemRlimTensor

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing

variable {R : Type u} [CommRing R]

/-- The K-flat complexes. It is an abbreviation, since it is a predicate of the library. -/
private abbrev isKFlatProp (R : Type u) [CommRing R] :
    CochainComplex (ModuleCat.{u} R) ℤ → Prop := fun L ↦ IsKFlat.{u, u} L

/-- Every complex has a K-flat resolution. -/
private lemma exists_isKFlat (M : CochainComplex (ModuleCat.{u} R) ℤ) :
    ∃ (L : CochainComplex (ModuleCat.{u} R) ℤ) (s : L ⟶ M), isKFlatProp R L ∧ QuasiIso s := by
  obtain ⟨K, f, hK, -, hf, -⟩ := CochainComplex.KFlat.exists_kFlat_resolution.{u, u} M
  exact ⟨K, f, hK, hf⟩

variable (T₁ T₂ : DerivedTensorProductGeneral.{u, u} R)

/-- Two derived tensor products agree on K-flat complexes. -/
noncomputable def kFlatGeneralCompare (K L : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : IsKFlat.{u, u} K) (hL : IsKFlat.{u, u} L) :
    (T₁.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) ≅
      (T₂.tensor.obj (DerivedCategory.Q.obj K)).obj (DerivedCategory.Q.obj L) :=
  T₁.comparison K L hK hL ≪≫ (T₂.comparison K L hK hL).symm

/-- If two isomorphisms to a common target are natural, then so is the isomorphism of their sources.
-/
private lemma comp_symm_hom_naturality {C : Type*} [Category C] {X X' Y Y' Z Z' : C}
    (c₁ : X ≅ Z) (c₁' : X' ≅ Z') (c₂ : Y ≅ Z) (c₂' : Y' ≅ Z') (a : X ⟶ X') (b : Y ⟶ Y')
    (m : Z ⟶ Z') (hc : a ≫ c₁'.hom = c₁.hom ≫ m) (hg : b ≫ c₂'.hom = c₂.hom ≫ m) :
    a ≫ (c₁' ≪≫ c₂'.symm).hom = (c₁ ≪≫ c₂.symm).hom ≫ b := by
  simp only [Iso.trans_hom, Iso.symm_hom]
  rw [← cancel_mono c₂'.hom]
  simp only [Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [hg, Iso.inv_hom_id_assoc, hc]

/-- The isomorphism on K-flat complexes is natural in the first factor. -/
@[reassoc]
private lemma kFlatGeneralCompare_naturality_left
    {K K' : CochainComplex (ModuleCat.{u} R) ℤ} (L : CochainComplex (ModuleCat.{u} R) ℤ)
    (f : K ⟶ K') (hK : IsKFlat.{u, u} K) (hK' : IsKFlat.{u, u} K')
    (hL : IsKFlat.{u, u} L) :
    (T₁.tensor.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) ≫
          (kFlatGeneralCompare T₁ T₂ K' L hK' hL).hom =
      (kFlatGeneralCompare T₁ T₂ K L hK hL).hom ≫
        (T₂.tensor.map (DerivedCategory.Q.map f)).app (DerivedCategory.Q.obj L) := by
  have hc := T₁.comparison_naturality f (𝟙 L) hK hK' hL hL
  have hg := T₂.comparison_naturality f (𝟙 L) hK hK' hL hL
  simp only [CategoryTheory.Functor.map_id, Category.id_comp] at hc hg
  exact comp_symm_hom_naturality _ _ _ _ _ _ _ hc hg

/-- The isomorphism on K-flat complexes is natural in the second factor. -/
@[reassoc]
private lemma kFlatGeneralCompare_naturality_right
    (K : CochainComplex (ModuleCat.{u} R) ℤ) {L L' : CochainComplex (ModuleCat.{u} R) ℤ}
    (g : L ⟶ L') (hK : IsKFlat.{u, u} K) (hL : IsKFlat.{u, u} L)
    (hL' : IsKFlat.{u, u} L') :
    (T₁.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map g) ≫
          (kFlatGeneralCompare T₁ T₂ K L' hK hL').hom =
      (kFlatGeneralCompare T₁ T₂ K L hK hL).hom ≫
        (T₂.tensor.obj (DerivedCategory.Q.obj K)).map (DerivedCategory.Q.map g) := by
  have hc := T₁.comparison_naturality (𝟙 K) g hK hK hL hL'
  have hg := T₂.comparison_naturality (𝟙 K) g hK hK hL hL'
  simp only [CategoryTheory.Functor.map_id, NatTrans.id_app, Category.id_comp] at hc hg
  exact comp_symm_hom_naturality _ _ _ _ _ _ _ hc hg

/-- The transformation of the two derived tensor products with a K-flat first factor `K`. -/
private noncomputable def generalNatTransRight (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : IsKFlat.{u, u} K) :
    T₁.tensor.obj (DerivedCategory.Q.obj K) ⟶ T₂.tensor.obj (DerivedCategory.Q.obj K) :=
  natTransOfResolutions (isKFlatProp R) exists_isKFlat
    (T₁.tensor.obj (DerivedCategory.Q.obj K)) (T₂.tensor.obj (DerivedCategory.Q.obj K))
    (fun L hL ↦ (kFlatGeneralCompare T₁ T₂ K L hK hL).hom)
    (fun _L _L' hL hL' g ↦ kFlatGeneralCompare_naturality_right T₁ T₂ K g hK hL hL')

/-- The value of the transformation on an object, through a K-flat resolution. -/
private lemma generalNatTransRight_app (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : IsKFlat.{u, u} K) (X : DerivedCategory (ModuleCat.{u} R)) :
    (generalNatTransRight T₁ T₂ K hK).app X =
      (T₁.tensor.obj (DerivedCategory.Q.obj K)).map
          (resolutionIso (isKFlatProp R) exists_isKFlat X).inv ≫
        (kFlatGeneralCompare T₁ T₂ K (resolutionComplex (isKFlatProp R) exists_isKFlat X) hK
          (resolutionComplex_prop (isKFlatProp R) exists_isKFlat X)).hom ≫
        (T₂.tensor.obj (DerivedCategory.Q.obj K)).map
          (resolutionIso (isKFlatProp R) exists_isKFlat X).hom :=
  natTransOfResolutions_app (isKFlatProp R) exists_isKFlat
    (T₁.tensor.obj (DerivedCategory.Q.obj K)) (T₂.tensor.obj (DerivedCategory.Q.obj K))
    (fun L hL ↦ (kFlatGeneralCompare T₁ T₂ K L hK hL).hom)
    (fun _L _L' hL hL' g ↦ kFlatGeneralCompare_naturality_right T₁ T₂ K g hK hL hL') X

/-- The transformation with a K-flat first factor is an isomorphism on each object. -/
private instance generalNatTransRight_app_isIso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : IsKFlat.{u, u} K) (X : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((generalNatTransRight T₁ T₂ K hK).app X) := by
  rw [generalNatTransRight_app]
  infer_instance

/-- The transformation with a K-flat first factor is an isomorphism. -/
private instance generalNatTransRight_isIso (K : CochainComplex (ModuleCat.{u} R) ℤ)
    (hK : IsKFlat.{u, u} K) : IsIso (generalNatTransRight T₁ T₂ K hK) :=
  NatIso.isIso_of_isIso_app _

/-- The transformation with a K-flat first factor is natural in this factor. -/
@[reassoc]
private lemma generalNatTransRight_naturality {K K' : CochainComplex (ModuleCat.{u} R) ℤ}
    (f : K ⟶ K') (hK : IsKFlat.{u, u} K) (hK' : IsKFlat.{u, u} K') :
    T₁.tensor.map (DerivedCategory.Q.map f) ≫ generalNatTransRight T₁ T₂ K' hK' =
      generalNatTransRight T₁ T₂ K hK ≫ T₂.tensor.map (DerivedCategory.Q.map f) := by
  ext X
  rw [NatTrans.comp_app, NatTrans.comp_app, generalNatTransRight_app,
    generalNatTransRight_app]
  simp only [Category.assoc]
  rw [← NatTrans.naturality_assoc]
  rw [kFlatGeneralCompare_naturality_left_assoc T₁ T₂ _ f hK hK'
    (resolutionComplex_prop (isKFlatProp R) exists_isKFlat X)]
  rw [← NatTrans.naturality]

/-- The transformation of the two derived tensor products. -/
private noncomputable def generalNatTrans : T₁.tensor ⟶ T₂.tensor :=
  natTransOfResolutions (isKFlatProp R) exists_isKFlat T₁.tensor T₂.tensor
    (fun K hK ↦ generalNatTransRight T₁ T₂ K hK)
    (fun _K _K' hK hK' f ↦ generalNatTransRight_naturality T₁ T₂ f hK hK')

/-- The value of the transformation on a first factor, through a K-flat resolution. -/
private lemma generalNatTrans_app (X : DerivedCategory (ModuleCat.{u} R)) :
    (generalNatTrans T₁ T₂).app X =
      T₁.tensor.map (resolutionIso (isKFlatProp R) exists_isKFlat X).inv ≫
        generalNatTransRight T₁ T₂ (resolutionComplex (isKFlatProp R) exists_isKFlat X)
          (resolutionComplex_prop (isKFlatProp R) exists_isKFlat X) ≫
        T₂.tensor.map (resolutionIso (isKFlatProp R) exists_isKFlat X).hom :=
  natTransOfResolutions_app (isKFlatProp R) exists_isKFlat T₁.tensor T₂.tensor
    (fun K hK ↦ generalNatTransRight T₁ T₂ K hK)
    (fun _K _K' hK hK' f ↦ generalNatTransRight_naturality T₁ T₂ f hK hK') X

/-- The transformation is an isomorphism for each first factor. -/
private instance generalNatTrans_app_isIso (X : DerivedCategory (ModuleCat.{u} R)) :
    IsIso ((generalNatTrans T₁ T₂).app X) := by
  rw [generalNatTrans_app]
  infer_instance

/-- The transformation of the two derived tensor products is an isomorphism. -/
private instance generalNatTrans_isIso : IsIso (generalNatTrans T₁ T₂) :=
  NatIso.isIso_of_isIso_app _

/-- Any two derived tensor products on `D(R)` are isomorphic as bifunctors. -/
@[no_expose] noncomputable def uniqueDerivedTensorGeneralNatIso : T₁.tensor ≅ T₂.tensor :=
  asIso (generalNatTrans T₁ T₂)

/-- The canonical derived tensor product over `R` is isomorphic to the one built over the lift of
`R` to a larger universe. -/
@[no_expose] noncomputable def canonicalDerivedTensorGeneralNatIso (R : Type u) [CommRing R] :
    (canonicalDerivedTensorProduct R).tensor ≅
      (canonicalDerivedTensorProductGeneral.{u, u} R).tensor :=
  uniqueDerivedTensorGeneralNatIso (canonicalDerivedTensorProduct R).toGeneral
    (canonicalDerivedTensorProductGeneral.{u, u} R)

/-- The derived tensor products of the two tensor-Hom adjunctions, over `R` and over its lift to a
larger universe, are isomorphic as bifunctors. -/
@[no_expose] noncomputable def derivedHomAdjunctionTensorNatIsoCompare (R : Type u)
    [CommRing R] :
    (DCAG.DerivedHom.derivedHomAdjunction (R := R)).tensor ≅
      (DCAG.DerivedHom.derivedHomAdjunctionOverRing.{u, u, u + 1} R).tensor :=
  (derivedHomAdjunctionTensorNatIso R).symm ≪≫
    uncurry.mapIso (canonicalDerivedTensorGeneralNatIso R) ≪≫
    derivedHomAdjunctionTensorNatIsoGeneral.{u, u} R

end Dualizing
