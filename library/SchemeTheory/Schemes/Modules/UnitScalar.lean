/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.ConstructionsOfSchemes.ProjectiveBundle.SplitQuotientComplementAffineSpace
public import SchemeTheory.Divisors.InvertibleQuotient.EpiIso
public import SchemeTheory.Varieties.NumericalIntersection

/-!
# Endomorphisms of the structure sheaf

The endomorphisms of the structure sheaf of a scheme $X$ are the multiplications by the functions in
$\Gamma(X, \mathcal{O}_X)$; this is compatible with sums, products and pullbacks.

## Main definitions

* `AlgebraicGeometry.Scheme.unitScalar`: the multiplication by a function.
* `AlgebraicGeometry.Scheme.freePUnitIso`: the structure sheaf is free on one generator.

## Main results

* `AlgebraicGeometry.Scheme.pullback_map_unitScalar`: the pullback of a multiplication.
* `AlgebraicGeometry.Scheme.Modules.not_isZero_of_isInvertible`: an invertible sheaf is not zero.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
  DCAG.RelativeProj

universe u

namespace CategoryTheory.Limits

/-- A coproduct of one copy of `U` is `U`. -/
def Cofan.ptIsoOfPUnit {C : Type*} [Category* C] {U : C} {c : Cofan fun _ : PUnit.{u + 1} ↦ U}
    (h : IsColimit c) : c.pt ≅ U where
  hom := Cofan.IsColimit.desc h fun _ ↦ 𝟙 U
  inv := c.inj PUnit.unit
  hom_inv_id := Cofan.IsColimit.hom_ext h _ _ fun j ↦ by
    rw [Cofan.IsColimit.fac_assoc, Category.id_comp, Category.comp_id]
  inv_hom_id := Cofan.IsColimit.fac h _ PUnit.unit

end CategoryTheory.Limits

namespace AlgebraicGeometry.Scheme

variable {X T : Scheme.{u}}

/-- Multiplication by a function on the structure sheaf. -/
def unitScalar (r : Γ(X, ⊤)) : Scheme.unitModule X ⟶ Scheme.unitModule X :=
  Scheme.Modules.unitHomEquivTop _ r

theorem unitScalar_app_one (r : Γ(X, ⊤)) : (unitScalar r).app ⊤ (1 : Γ(X, ⊤)) = r :=
  UnitSplitting.unitHomEquivTop_app_top_of_eq_one _ _ _ rfl

theorem unitModule_end_ext {φ ψ : Scheme.unitModule X ⟶ Scheme.unitModule X}
    (h : φ.app ⊤ (1 : Γ(X, ⊤)) = ψ.app ⊤ (1 : Γ(X, ⊤))) : φ = ψ := by
  rw [← UnitSplitting.unitHomEquivTop_app_top_eq_self φ,
    ← UnitSplitting.unitHomEquivTop_app_top_eq_self ψ]
  exact congrArg _ h

theorem unitScalar_injective : Function.Injective (unitScalar (X := X)) := fun r s h ↦ by
  rw [← unitScalar_app_one r, h, unitScalar_app_one]

theorem unitScalar_surjective : Function.Surjective (unitScalar (X := X)) := fun φ ↦
  ⟨_, UnitSplitting.unitHomEquivTop_app_top_eq_self φ⟩

/-- The composition of two multiplications is the multiplication by the product. -/
theorem unitScalar_comp (r s : Γ(X, ⊤)) : unitScalar r ≫ unitScalar s = unitScalar (r * s) := by
  apply unitModule_end_ext
  rw [unitScalar_app_one]
  have h1 : (unitScalar r ≫ unitScalar s).app ⊤ (1 : Γ(X, ⊤)) = (unitScalar s).app ⊤ r := by
    exact congrArg (fun y : Γ(X, ⊤) ↦ (unitScalar s).app ⊤ y) (unitScalar_app_one r)
  rw [h1]
  have h2 : (unitScalar s).app ⊤ (r • (1 : Γ(X, ⊤))) = r • (unitScalar s).app ⊤ (1 : Γ(X, ⊤)) :=
    (unitScalar s).app_smul r (1 : Γ(X, ⊤))
  rw [unitScalar_app_one] at h2
  exact (congrArg _ (mul_one r).symm).trans h2

theorem unitScalar_add (r s : Γ(X, ⊤)) : unitScalar (r + s) = unitScalar r + unitScalar s := by
  apply unitModule_end_ext
  rw [unitScalar_app_one]
  exact (congrArg₂ (· + ·) (unitScalar_app_one r) (unitScalar_app_one s)).symm

theorem unitScalar_one : unitScalar (1 : Γ(X, ⊤)) = 𝟙 _ := by
  apply unitModule_end_ext
  rw [unitScalar_app_one]
  rfl

theorem unitScalar_zero : unitScalar (0 : Γ(X, ⊤)) = 0 := by
  apply unitModule_end_ext
  rw [unitScalar_app_one]
  rfl

theorem unitScalar_neg (r : Γ(X, ⊤)) : unitScalar (-r) = -unitScalar r := by
  rw [eq_neg_iff_add_eq_zero, ← unitScalar_add, neg_add_cancel, unitScalar_zero]

/-- The pullback of the multiplication by `r` is the multiplication by the pullback of `r`. -/
theorem pullback_map_unitScalar (g : T ⟶ X) (r : Γ(X, ⊤)) :
    (Scheme.Modules.pullback g).map (unitScalar r) = (Scheme.Modules.pullbackUnitIso g).hom ≫
      unitScalar (g.appTop r) ≫ (Scheme.Modules.pullbackUnitIso g).inv := by
  have h : (Scheme.Modules.pullbackUnitIso g).inv ≫ (Scheme.Modules.pullback g).map (unitScalar r) ≫
      (Scheme.Modules.pullbackUnitIso g).hom = unitScalar (g.appTop r) := by
    apply unitModule_end_ext
    rw [unitScalar_app_one, UnitSplitting.pullback_map_unitModule_app_top_one]
    exact congrArg _ (unitScalar_app_one r)
  rw [← h]
  simp

/-- The structure sheaf is free on one generator. -/
def freePUnitIso : SheafOfModules.free (R := X.ringCatSheaf) PUnit.{u + 1} ≅ Scheme.unitModule X :=
  Cofan.ptIsoOfPUnit (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) PUnit.{u + 1})

theorem pullbackUnitIso_hom_comp_unitScalar_eq_zero_iff (g : T ⟶ X) (r : Γ(T, ⊤)) :
    (Scheme.Modules.pullbackUnitIso g).hom ≫ unitScalar r = 0 ↔ r = 0 := by
  rw [Preadditive.IsIso.comp_left_eq_zero, ← unitScalar_zero, unitScalar_injective.eq_iff]

/-- The structure sheaf is invertible. -/
theorem isInvertible_unitModule (X : Scheme.{u}) : AlgebraicGeometry.SheafOfModules.IsInvertible
    X.presheaf X.ringCatSheaf.property (Scheme.unitModule X) :=
  DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _
    (DCAG.SheafOfModules.isInvertible_unit X.presheaf X.ringCatSheaf.property)

/-- An invertible sheaf on a scheme with nonzero functions is not zero. -/
theorem Modules.not_isZero_of_isInvertible [Nontrivial Γ(T, ⊤)] (L : T.Modules)
    [h : AlgebraicGeometry.SheafOfModules.IsInvertible T.presheaf T.ringCatSheaf.property L] :
    ¬ IsZero L := by
  intro h0
  let q : Scheme.unitModule T ⟶ L := 0
  have hq : Epi q := ⟨fun _ _ _ ↦ h0.eq_of_src _ _⟩
  have hi : IsIso q := @DCAG.SheafOfModules.isIso_of_epi_of_isInvertible _ _ _ q hq
    ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr
      (isInvertible_unitModule T))
    ((DCAG.SheafOfModules.isInvertible_iff_algebraicGeometry _ _ _).mpr h)
  have h1 : IsZero (Scheme.unitModule T) := h0.of_iso (asIso q)
  have h2 : unitScalar (1 : Γ(T, ⊤)) = unitScalar 0 := h1.eq_of_src _ _
  exact one_ne_zero (unitScalar_injective h2)

end AlgebraicGeometry.Scheme

namespace DCAG.RelativeProj.UnitSplitting

variable {X T : Scheme.{u}}

theorem basisMap_freePUnitIso (j : PUnit.{u + 1}) :
    basisMap (Scheme.freePUnitIso (X := X)) j = 𝟙 _ :=
  (Cofan.ptIsoOfPUnit
    (SheafOfModules.isColimitFreeCofan (R := X.ringCatSheaf) PUnit.{u + 1})).inv_hom_id

theorem ofCoordVector_freePUnitIso (g : T ⟶ X) (c : PUnit.{u + 1} → Γ(T, ⊤)) :
    ofCoordVector (Scheme.freePUnitIso (X := X)) g c =
      (Scheme.Modules.pullbackUnitIso g).hom ≫ Scheme.unitScalar (c PUnit.unit) := by
  have h := Cofan.IsColimit.fac (isColimitPullbackBasis (Scheme.freePUnitIso (X := X)) g)
    (fun j ↦ (Scheme.Modules.pullbackUnitIso g).hom ≫
      Scheme.Modules.unitHomEquivTop (Scheme.unitModule T) (c j)) PUnit.unit
  have h' : (Scheme.Modules.pullback g).map (basisMap (Scheme.freePUnitIso (X := X)) PUnit.unit) ≫
    ofCoordVector (Scheme.freePUnitIso (X := X)) g c = _ := h
  rw [basisMap_freePUnitIso, CategoryTheory.Functor.map_id, Category.id_comp] at h'
  exact h'

end DCAG.RelativeProj.UnitSplitting
