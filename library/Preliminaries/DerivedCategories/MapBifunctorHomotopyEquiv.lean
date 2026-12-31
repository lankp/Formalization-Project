/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/MapBifunctorHomotopyEquiv.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.BifunctorHomotopy
public import Preliminaries.DerivedCategories.MapBifunctorNatIso

/-!
# Homotopy equivalences of total complexes

## Main definitions

* `HomologicalComplex.mapBifunctorHomotopyEquiv`: homotopy equivalences `K₁ ≃ L₁` and `K₂ ≃ L₂`
  induce a homotopy equivalence `Tot(F(K₁, K₂)) ≃ Tot(F(L₁, L₂))`, for a bifunctor `F` that is
  additive in each variable.

## References

* [Stacks Project, Tag 064I](https://stacks.math.columbia.edu/tag/064I)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace HomologicalComplex

universe u

variable {C₁ C₂ D I₁ I₂ J : Type*} [Category* C₁] [Category* C₂] [Category* D]
  [Preadditive C₁] [Preadditive C₂] [Preadditive D]
  {c₁ : ComplexShape I₁} {c₂ : ComplexShape I₂}
  {K₁ L₁ : HomologicalComplex C₁ c₁} {K₂ L₂ : HomologicalComplex C₂ c₂}
  (F : C₁ ⥤ C₂ ⥤ D) [F.Additive] [∀ X₁ : C₁, (F.obj X₁).Additive]
  (c : ComplexShape J) [TotalComplexShape c₁ c₂ c] [DecidableEq J]
  [∀ (A : HomologicalComplex C₁ c₁) (B : HomologicalComplex C₂ c₂), HasMapBifunctor A B F c]

/-- The homotopy equivalence `Tot(F(K₁, K₂)) ≃ Tot(F(L₁, L₂))` induced by homotopy equivalences
`K₁ ≃ L₁` and `K₂ ≃ L₂`, for a bifunctor `F` that is additive in each variable. -/
noncomputable def mapBifunctorHomotopyEquiv
    (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    HomotopyEquiv (mapBifunctor K₁ K₂ F c) (mapBifunctor L₁ L₂ F c) where
  hom := mapBifunctorMap e₁.hom e₂.hom F c
  inv := mapBifunctorMap e₁.inv e₂.inv F c
  homotopyHomInvId :=
    ((Homotopy.ofEq (mapBifunctorMap_comp F c e₁.hom e₂.hom e₁.inv e₂.inv)).trans
      ((mapBifunctorMapHomotopy₁ e₁.homotopyHomInvId (e₂.hom ≫ e₂.inv) F c).trans
        (mapBifunctorMapHomotopy₂ (𝟙 K₁) e₂.homotopyHomInvId F c))).trans
      (Homotopy.ofEq (mapBifunctorMap_id F c))
  homotopyInvHomId :=
    ((Homotopy.ofEq (mapBifunctorMap_comp F c e₁.inv e₂.inv e₁.hom e₂.hom)).trans
      ((mapBifunctorMapHomotopy₁ e₁.homotopyInvHomId (e₂.inv ≫ e₂.hom) F c).trans
        (mapBifunctorMapHomotopy₂ (𝟙 L₁) e₂.homotopyInvHomId F c))).trans
      (Homotopy.ofEq (mapBifunctorMap_id F c))

/-- The map from `Tot(F(K₁, K₂))` to `Tot(F(L₁, L₂))` is the one induced by `e₁.hom` and
`e₂.hom`. -/
@[simp]
theorem mapBifunctorHomotopyEquiv_hom
    (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    (mapBifunctorHomotopyEquiv F c e₁ e₂).hom = mapBifunctorMap e₁.hom e₂.hom F c :=
  rfl

/-- The map from `Tot(F(L₁, L₂))` to `Tot(F(K₁, K₂))` is the one induced by `e₁.inv` and
`e₂.inv`. -/
@[simp]
theorem mapBifunctorHomotopyEquiv_inv
    (e₁ : HomotopyEquiv K₁ L₁) (e₂ : HomotopyEquiv K₂ L₂) :
    (mapBifunctorHomotopyEquiv F c e₁ e₂).inv = mapBifunctorMap e₁.inv e₂.inv F c :=
  rfl

end HomologicalComplex

end
