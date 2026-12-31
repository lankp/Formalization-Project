/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Defs
public import Preliminaries.CohomologyOnSites.DerivedTensor.LeftKFlatResolutions
public import Mathlib.Algebra.Category.ModuleCat.Monoidal.Adjunction
public import Mathlib.Algebra.Homology.ConcreteCategory
public import Mathlib.CategoryTheory.Abelian.Projective.Extend
public import Preliminaries.Categories.Shift.CommShiftTwoOfIso
public import Preliminaries.CommutativeAlgebra.Homology.Resolution.Existence
public import Preliminaries.HomologicalAlgebra.FilteredComplex.Functoriality
public import Preliminaries.HomologicalAlgebra.HomologicalFiltration
public import Preliminaries.MoreOnAlgebra.DerivedCategory.Monoidal.KFlatLocalization
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorOneSidedCommShift
public import Preliminaries.MoreOnAlgebra.KFlat.QuasiIso
public import Preliminaries.DerivedCategories.Functors.BifunctorTransport
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorToTensorCommShift
public import Preliminaries.MoreOnAlgebra.Tor.DerivedTensor

/-!
# The derived tensor product and the total tensor product of complexes

Let `S` be a commutative ring.  For complexes `K` and `L` of `S`-modules there is a canonical
morphism from the derived tensor product `K ⊗ᴸ_S L` to the total tensor product `K ⊗_S L`.  It is
natural in `K`, commutes with the shifts, and is an isomorphism for `L` K-flat.  AxiomMath has such
a morphism, natural in both variables, as
`CochainComplex.DerivedTensor.ToTotal.canonicalDerivedToTensorNatTrans`, without the shifts; the one
of this file is built from the one-variable comparison, whose compatibility with shifts is known.

## Main definitions

* `CochainComplex.DerivedTensor.derivedTensorIsoTotalComplex`: the isomorphism for `L` K-flat.
* `CochainComplex.DerivedTensor.derivedTensorFlipIso`: the comparison of the two realizations of
  the functor `K ↦ K ⊗ᴸ_S L`.
* `CochainComplex.DerivedTensor.derivedTensorToTotalComplex`: the canonical morphism.
* `CochainComplex.DerivedTensor.derivedTensorToTotalBifunctor`: the canonical morphism, natural in
  both complexes.

## Main results

* `CochainComplex.DerivedTensor.derivedTensorIsoTotalComplex_hom_naturality`: naturality.
* `CochainComplex.DerivedTensor.derivedTensorToTotalComplex_app`: for `L` K-flat the canonical
  morphism is the isomorphism.
* `CochainComplex.DerivedTensor.isIso_flipAt_derivedTensorToTotalBifunctor`: it is an isomorphism
  for `L` K-flat.
-/

@[expose] public section

open CategoryTheory MonoidalCategory

open CochainComplex.KFlatBifunctor

universe u

noncomputable section

namespace CochainComplex.DerivedTensor

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

variable {S : Type u} [CommRing S]

/-- For complexes `K` and `L` over a commutative ring `S` with `L` K-flat, the total tensor product
computes the derived tensor product. -/
def derivedTensorIsoTotalComplex
    (K L : CochainComplex (ModuleCat.{u} S) ℤ) (hL : L.KFlat) :
    ((canonicalDerivedTensorProductFunctor S).obj (DerivedCategory.Q.obj K)).obj
        (DerivedCategory.Q.obj L) ≅
      DerivedCategory.Q.obj (totalComplex (curriedTensor (ModuleCat.{u} S)) K L) :=
  ((derivedBifunctorCanonicalTensorIso S).symm.app (DerivedCategory.Q.obj K)).app
      (DerivedCategory.Q.obj L) ≪≫
    comparisonRight (curriedTensor (ModuleCat.{u} S)) K L hL

/-- For `L` K-flat, the isomorphism from `K ⊗ᴸ_S L` to the total tensor product is natural in the
complex `K`. -/
lemma derivedTensorIsoTotalComplex_hom_naturality {K K' : CochainComplex (ModuleCat.{u} S) ℤ}
    (g : K ⟶ K') (L : CochainComplex (ModuleCat.{u} S) ℤ) (hL : L.KFlat) :
    ((canonicalDerivedTensorProductFunctor S).map (DerivedCategory.Q.map g)).app
        (DerivedCategory.Q.obj L) ≫ (derivedTensorIsoTotalComplex K' L hL).hom =
      (derivedTensorIsoTotalComplex K L hL).hom ≫ DerivedCategory.Q.map
        (((totalBifunctor (curriedTensor (ModuleCat.{u} S))).map g).app L) := by
  have h₁ := NatTrans.congr_app ((derivedBifunctorCanonicalTensorIso S).inv.naturality
    (DerivedCategory.Q.map g)) (DerivedCategory.Q.obj L)
  have h₂ := comparisonRight_naturality_left (curriedTensor (ModuleCat.{u} S)) g L hL
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁).trans
    ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h₂).trans (Category.assoc _ _ _).symm)))

/-- For an object `L` of `D(S)`, the two realizations of the functor `K ↦ K ⊗ᴸ_S L` agree
(AxiomMath's `derivedBifunctorCanonicalTensorIso`). -/
def derivedTensorFlipIso (L : DerivedCategory (ModuleCat.{u} S)) :
    (derivedBifunctor (curriedTensor (ModuleCat.{u} S))).flip.obj L ≅
      (canonicalDerivedTensorProductFunctor S).flip.obj L :=
  ((flipFunctor _ _ _).mapIso (derivedBifunctorCanonicalTensorIso S)).app L

/-- The isomorphism `derivedTensorFlipIso L` commutes with the shifts. -/
instance instCommShiftDerivedTensorFlipIsoHom (L : DerivedCategory (ModuleCat.{u} S)) :
    NatTrans.CommShift (derivedTensorFlipIso L).hom ℤ := by
  have h : (canonicalDerivedTensorProduct S).commShift_left L =
      Functor.CommShift.ofIso (derivedTensorFlipIso L) ℤ :=
    canonicalDerivedTensorProduct_commShift_left S L
  have h₁ := Functor.CommShift.ofIso_compatibility (derivedTensorFlipIso L) ℤ
  rw [← h] at h₁
  exact h₁

/-- The inverse of `derivedTensorFlipIso L` commutes with the shifts. -/
instance instCommShiftDerivedTensorFlipIsoInv (L : DerivedCategory (ModuleCat.{u} S)) :
    NatTrans.CommShift (derivedTensorFlipIso L).inv ℤ :=
  NatTrans.CommShift.of_iso_inv (derivedTensorFlipIso L) ℤ

variable (L : CochainComplex (ModuleCat.{u} S) ℤ)

/-- For a complex `L` over a commutative ring `S`, the canonical morphism from the derived tensor
product `K ⊗ᴸ_S L` to the total tensor product, natural in the complex `K`. -/
def derivedTensorToTotalComplex :
    DerivedCategory.Q ⋙ (canonicalDerivedTensorProductFunctor S).flip.obj
        (DerivedCategory.Q.obj L) ⟶
      (totalBifunctor (curriedTensor (ModuleCat.{u} S))).flip.obj L ⋙ DerivedCategory.Q :=
  Functor.whiskerLeft _ (derivedTensorFlipIso (DerivedCategory.Q.obj L)).inv ≫
    toTensorFirst (curriedTensor (ModuleCat.{u} S)) (OneSided.exists_kFlat_quasiIso _) L

variable {L} in
/-- For `L` K-flat, the canonical morphism from `K ⊗ᴸ_S L` to the total tensor product is the
isomorphism `derivedTensorIsoTotalComplex K L hL`. -/
lemma derivedTensorToTotalComplex_app (K : CochainComplex (ModuleCat.{u} S) ℤ) (hL : L.KFlat) :
    (derivedTensorToTotalComplex L).app K = (derivedTensorIsoTotalComplex K L hL).hom :=
  congrArg (_ ≫ ·) (toTensor_eq_comparisonRight (curriedTensor (ModuleCat.{u} S)) _ _ hL)

/-- The morphism `derivedTensorToTotalComplex L` commutes with the shifts. -/
instance instCommShiftDerivedTensorToTotalComplex :
    NatTrans.CommShift (derivedTensorToTotalComplex L) ℤ := by
  have := toTensorFirst_commShift (curriedTensor (ModuleCat.{u} S))
    (OneSided.exists_kFlat_quasiIso _) (OneSided.exists_kFlatLeft_quasiIso _) L
  dsimp only [derivedTensorToTotalComplex]
  infer_instance

/-- The canonical morphism from the derived tensor product `K ⊗ᴸ_S L` to the total tensor product,
natural in both complexes. -/
def derivedTensorToTotalBifunctor (S : Type u) [CommRing S] :
    (DerivedCategory.Q : CochainComplex (ModuleCat.{u} S) ℤ ⥤ DerivedCategory (ModuleCat.{u} S)) ⋙
        canonicalDerivedTensorProductFunctor S ⋙
        (Functor.whiskeringLeft _ _ _).obj DerivedCategory.Q ⟶
      totalBifunctor (curriedTensor (ModuleCat.{u} S)) ⋙
        (Functor.whiskeringRight _ _ _).obj DerivedCategory.Q :=
  Functor.whiskerLeft _ (Functor.whiskerRight (derivedBifunctorCanonicalTensorIso S).inv _) ≫
    { app K := toTensorSecond (curriedTensor (ModuleCat.{u} S)) (OneSided.exists_kFlat_quasiIso _) K
      naturality _ _ f := NatTrans.ext (funext fun L ↦
        (toTensorFirst (curriedTensor (ModuleCat.{u} S))
          (OneSided.exists_kFlat_quasiIso _) L).naturality f) }

/-- At complexes `K` and `L`, the morphism natural in both complexes is the morphism
`derivedTensorToTotalComplex L` natural in `K`. -/
lemma derivedTensorToTotalBifunctor_app_app (K L : CochainComplex (ModuleCat.{u} S) ℤ) :
    ((derivedTensorToTotalBifunctor S).app K).app L = (derivedTensorToTotalComplex L).app K :=
  rfl

/-- The canonical morphism from `K ⊗ᴸ_S L` to the total tensor product commutes with the shifts of
`K`. -/
instance instCommShiftFlipAtDerivedTensorToTotalBifunctor :
    NatTrans.CommShift (NatTrans.flipAt (derivedTensorToTotalBifunctor S) L) ℤ :=
  inferInstanceAs (NatTrans.CommShift (derivedTensorToTotalComplex L) ℤ)

/-- For `L` K-flat, the canonical morphism from `K ⊗ᴸ_S L` to the total tensor product, natural in
`K`, is an isomorphism. -/
lemma isIso_flipAt_derivedTensorToTotalBifunctor (hL : L.KFlat) :
    IsIso (NatTrans.flipAt (derivedTensorToTotalBifunctor S) L) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  rw [NatTrans.flipAt_app, derivedTensorToTotalBifunctor_app_app,
    derivedTensorToTotalComplex_app K hL]
  infer_instance

/-! ### The second variable -/

/-- For an object `K` of `D(S)`, the two realizations of the functor `L ↦ K ⊗ᴸ_S L` agree,
compatibly with the shifts (AxiomMath's `derivedBifunctorCanonicalTensorIso`). -/
instance instCommShiftDerivedBifunctorCanonicalTensorIsoAppHom
    (K : DerivedCategory (ModuleCat.{u} S)) :
    NatTrans.CommShift ((derivedBifunctorCanonicalTensorIso S).app K).hom ℤ := by
  have h := canonicalDerivedTensorProduct_commShift_right S K
  have h₁ := Functor.CommShift.ofIso_compatibility
    ((derivedBifunctorCanonicalTensorIso S).app K) ℤ
  rw [← h] at h₁
  exact h₁

/-- The inverse of the isomorphism between the two realizations of `L ↦ K ⊗ᴸ_S L` commutes with the
shifts. -/
instance instCommShiftDerivedBifunctorCanonicalTensorIsoInvApp
    (K : DerivedCategory (ModuleCat.{u} S)) :
    NatTrans.CommShift ((derivedBifunctorCanonicalTensorIso S).inv.app K) ℤ :=
  NatTrans.CommShift.of_iso_inv ((derivedBifunctorCanonicalTensorIso S).app K) ℤ

/-- The canonical morphism from `K ⊗ᴸ_S L` to the total tensor product commutes with the shifts of
`L`. -/
instance instCommShiftAppAtDerivedTensorToTotalBifunctor
    (K : CochainComplex (ModuleCat.{u} S) ℤ) :
    NatTrans.CommShift (NatTrans.appAt (derivedTensorToTotalBifunctor S) K) ℤ := by
  have := toTensorSecond_commShift (curriedTensor (ModuleCat.{u} S))
    (OneSided.exists_kFlat_quasiIso _) (OneSided.exists_kFlatLeft_quasiIso _) K
  exact inferInstanceAs (NatTrans.CommShift (Functor.whiskerLeft DerivedCategory.Q
      ((derivedBifunctorCanonicalTensorIso S).inv.app (DerivedCategory.Q.obj K)) ≫
    toTensorSecond (curriedTensor (ModuleCat.{u} S)) (OneSided.exists_kFlat_quasiIso _) K) ℤ)

end CochainComplex.DerivedTensor
