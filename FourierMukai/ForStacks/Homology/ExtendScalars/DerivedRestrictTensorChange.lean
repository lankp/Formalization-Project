/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.LiftNatTrans
import FourierMukai.ForStacks.Homology.ExtendScalars.DerivedExtendRestrictTensor
import FourierMukai.ForStacks.Homology.ExtendScalars.RestrictTensorChange

/-!
# Change of rings on the right for the derived tensor product of bimodules

Let `h : C → D` be a homomorphism of commutative rings, let `b = h ∘ a` for `a : A → C`, and let
`h ∘ j = i ∘ q` for `q : A' → B'`, `j : A' → C` and `i : B' → D`.  If `C = A ⊗[k] A'` and
`D = A ⊗[k] B'`, an object `K` of `D(D)` is a complex of `(A, B')`-bimodules and its restriction to
`C` is `K` as a complex of `(A, A')`-bimodules.  For a K-flat complex `M` of `A'`-modules this file
constructs the associativity isomorphism `K ⊗ᴸ_{A'} M ≅ K ⊗ᴸ_{B'} (B' ⊗_{A'} M)` in `D(A)`, natural
in `K` and compatible with its shifts.

## Main definitions

* `CochainComplex.ExtendScalars.derivedRestrictTensorChangeRightIso`: the isomorphism.

## Main results

* `CochainComplex.ExtendScalars.instCommShiftDerivedRestrictTensorChangeRightIsoHom`: it commutes
  with the shifts of `K`.
-/

open CategoryTheory MonoidalCategory

universe u

noncomputable section

namespace CochainComplex.ExtendScalars

open CochainComplex.DerivedTensor CochainComplex.DerivedExtensionScalars

-- the standard model of the derived category, above AxiomMath's global instances
attribute [local instance 10000] HasDerivedCategory.standard

/-- Restriction of scalars along the identity, on complexes of modules, is the identity. -/
def restrictScalarsIdComplexIso (A : Type u) [CommRing A] :
    (ModuleCat.restrictScalars.{u, u, u} (RingHom.id A)).mapHomologicalComplex
        (ComplexShape.up ℤ) ≅ 𝟭 (CochainComplex (ModuleCat.{u} A) ℤ) :=
  NatIso.mapHomologicalComplex (ModuleCat.restrictScalarsId' _ rfl) _ ≪≫
    Functor.mapHomologicalComplexIdIso _ _

/-- The isomorphism `restrictScalarsIdComplexIso` commutes with the shifts. -/
instance instCommShiftRestrictScalarsIdComplexIsoHom (A : Type u) [CommRing A] :
    NatTrans.CommShift (restrictScalarsIdComplexIso A).hom ℤ :=
  inferInstanceAs (NatTrans.CommShift
    (NatTrans.mapHomologicalComplex (ModuleCat.restrictScalarsId' (RingHom.id A) rfl).hom
      (ComplexShape.up ℤ) ≫ (Functor.mapHomologicalComplexIdIso _ (ComplexShape.up ℤ)).hom) ℤ)

section NatIso

variable {A C R : Type u} [CommRing A] [CommRing C] [CommRing R] (a : A →+* C) (j : R →+* C)
  {M : CochainComplex (ModuleCat.{u} R) ℤ} (hM : M.KFlat)

/-- For a K-flat complex `M`, the derived tensor product `K ⊗ᴸ_R M` is computed by the complex
`K ⊗_R M`, as an isomorphism of functors of the complex `K`. -/
def derivedRestrictTensorComplexNatIso :
    DerivedCategory.Q ⋙ (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ≅
      restrictTensorFunctor a j M ⋙ DerivedCategory.Q :=
  haveI := isIso_derivedRestrictTensorToComplex_app (a := a) (j := j) hM
  haveI := NatIso.isIso_of_isIso_app (derivedRestrictTensorToComplex a j M)
  asIso (derivedRestrictTensorToComplex a j M)

/-- The isomorphism `derivedRestrictTensorComplexNatIso` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorComplexNatIsoHom :
    NatTrans.CommShift (derivedRestrictTensorComplexNatIso a j hM).hom ℤ :=
  instCommShiftDerivedRestrictTensorToComplex a j M

end NatIso

variable {A A' B' C D : Type u} [CommRing A] [CommRing A'] [CommRing B'] [CommRing C] [CommRing D]
  {q : A' →+* B'} {h : C →+* D} {a : A →+* C} {j : A' →+* C} {b : A →+* D} {i : B' →+* D}
  (ha : h.comp a = b) (hj : h.comp j = i.comp q)

/-- The isomorphism `K ⊗_{A'} M ≅ K ⊗_{B'} (B' ⊗_{A'} M)` of complexes of `A`-modules, natural in
the complex `K` of `D`-modules. -/
def restrictTensorChangeRightNatIso (M : CochainComplex (ModuleCat.{u} A') ℤ) :
    (ModuleCat.restrictScalars.{u, u, u} h).mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        restrictTensorFunctor a j M ≅
      restrictTensorFunctor b i ((mapCochainComplex q).obj M) :=
  restrictTensorChangeNatIso (q := RingHom.id A) (b := b) (ha.trans b.comp_id.symm) hj M ≪≫
    Functor.isoWhiskerLeft _ (restrictScalarsIdComplexIso A) ≪≫ Functor.rightUnitor _

/-- The isomorphism `restrictTensorChangeRightNatIso` commutes with the shifts. -/
instance instCommShiftRestrictTensorChangeRightNatIsoHom
    (M : CochainComplex (ModuleCat.{u} A') ℤ) :
    NatTrans.CommShift (restrictTensorChangeRightNatIso ha hj M).hom ℤ := by
  dsimp only [restrictTensorChangeRightNatIso, Iso.trans_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

variable {M : CochainComplex (ModuleCat.{u} A') ℤ} (hM : M.KFlat)

/-- The isomorphism `K ⊗ᴸ_{A'} M ≅ K ⊗ᴸ_{B'} (B' ⊗_{A'} M)` for complexes `K` of `D`-modules. -/
def derivedRestrictTensorChangeRightComplexIso :
    DerivedCategory.Q ⋙ (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategory ⋙
        (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ≅
      DerivedCategory.Q ⋙ (derivedRestrictTensor b i).flip.obj
        (DerivedCategory.Q.obj ((mapCochainComplex q).obj M)) :=
  (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategoryFactors _ ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft _ (derivedRestrictTensorComplexNatIso a j hM) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (restrictTensorChangeRightNatIso ha hj M) DerivedCategory.Q ≪≫
    (derivedRestrictTensorComplexNatIso b i (M := (mapCochainComplex q).obj M)
      (kFlat_baseChange q M hM)).symm

/-- The isomorphism `derivedRestrictTensorChangeRightComplexIso` commutes with the shifts. -/
instance instCommShiftDerivedRestrictTensorChangeRightComplexIsoHom :
    NatTrans.CommShift (derivedRestrictTensorChangeRightComplexIso ha hj hM).hom ℤ := by
  have := instCommShiftDerivedRestrictTensorComplexNatIsoHom b i
    (M := (mapCochainComplex q).obj M) (kFlat_baseChange q M hM)
  have := NatTrans.CommShift.of_iso_inv (derivedRestrictTensorComplexNatIso b i
    (M := (mapCochainComplex q).obj M) (kFlat_baseChange q M hM)) ℤ
  dsimp only [derivedRestrictTensorChangeRightComplexIso, Iso.trans_hom, Iso.symm_hom,
    Functor.isoWhiskerRight_hom, Functor.isoWhiskerLeft_hom]
  infer_instance

/-- **Associativity of the derived tensor product, change of rings on the right.**  For a K-flat
complex `M` of `A'`-modules, the isomorphism `K ⊗ᴸ_{A'} M ≅ K ⊗ᴸ_{B'} (B' ⊗_{A'} M)` in `D(A)`,
natural in the object `K` of `D(D)`. -/
def derivedRestrictTensorChangeRightIso :
    (ModuleCat.restrictScalars.{u, u, u} h).mapDerivedCategory ⋙
        (derivedRestrictTensor a j).flip.obj (DerivedCategory.Q.obj M) ≅
      (derivedRestrictTensor b i).flip.obj
        (DerivedCategory.Q.obj ((mapCochainComplex q).obj M)) :=
  DerivedCategory.liftNatIso (derivedRestrictTensorChangeRightComplexIso ha hj hM)

/-- The associativity isomorphism `K ⊗ᴸ_{A'} M ≅ K ⊗ᴸ_{B'} (B' ⊗_{A'} M)` commutes with the shifts
of `K`. -/
instance instCommShiftDerivedRestrictTensorChangeRightIsoHom :
    NatTrans.CommShift (derivedRestrictTensorChangeRightIso ha hj hM).hom ℤ :=
  DerivedCategory.instCommShiftLiftNatTrans
    (derivedRestrictTensorChangeRightComplexIso ha hj hM).hom

end CochainComplex.ExtendScalars
