/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryFactorshQuotient.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# An exact functor on the derived category as a localization of complexes and of the homotopy
category

The derived category is a localization of the category of complexes, by `DerivedCategory.Q`, and of
the homotopy category, by `DerivedCategory.Qh`. The two are identified by
`DerivedCategory.quotientCompQhIso`.

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryFactorsh_hom_app_quotient_obj`,
  `CategoryTheory.Functor.mapDerivedCategoryFactorsh_inv_app_quotient_obj`: the image of a complex
  under an exact functor is the same through both localizations.
* `CategoryTheory.Functor.Qh_map_quotient_map`: the image of a morphism of complexes in the derived
  category is the same through both localizations.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace CategoryTheory.Functor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]

/-- For an exact functor `F` and a complex `K`, the isomorphism of `D(F)(K)` with `F(K)` through the
homotopy category is the one through the category of complexes. -/
theorem mapDerivedCategoryFactorsh_hom_app_quotient_obj (F : C₁ ⥤ C₂) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : CochainComplex C₁ ℤ) :
    F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C₁).hom.app K) ≫
        F.mapDerivedCategoryFactors.hom.app K ≫
          (DerivedCategory.quotientCompQhIso C₂).inv.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) =
      F.mapDerivedCategoryFactorsh.hom.app
        ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj K) := by
  have hid : DerivedCategory.Qh.map
      ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app K) = 𝟙 _ :=
    (congrArg DerivedCategory.Qh.map
      (CategoryTheory.Quotient.lift.isLift_inv _ _ _ K)).trans (DerivedCategory.Qh.map_id _)
  refine Eq.trans ?_ (F.mapDerivedCategoryFactorsh_hom_app K).symm
  exact congrArg (F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C₁).hom.app K) ≫ ·)
    (congrArg (F.mapDerivedCategoryFactors.hom.app K ≫ ·)
      ((Category.comp_id _).symm.trans
        (congrArg ((DerivedCategory.quotientCompQhIso C₂).inv.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫ ·) hid.symm)))

/-- The inverse of the isomorphism of `mapDerivedCategoryFactorsh_hom_app_quotient_obj`. -/
theorem mapDerivedCategoryFactorsh_inv_app_quotient_obj (F : C₁ ⥤ C₂) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] (K : CochainComplex C₁ ℤ) :
    (DerivedCategory.quotientCompQhIso C₂).hom.app
          ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K) ≫
        F.mapDerivedCategoryFactors.inv.app K ≫
          F.mapDerivedCategory.map ((DerivedCategory.quotientCompQhIso C₁).inv.app K) =
      F.mapDerivedCategoryFactorsh.inv.app
        ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).obj K) :=
  (Category.assoc _ _ _).symm.trans (congrArg Iso.inv
    (Iso.ext (α := F.mapDerivedCategory.mapIso ((DerivedCategory.quotientCompQhIso C₁).app K) ≪≫
        F.mapDerivedCategoryFactors.app K ≪≫
          ((DerivedCategory.quotientCompQhIso C₂).app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)).symm)
      (β := F.mapDerivedCategoryFactorsh.app _)
      (mapDerivedCategoryFactorsh_hom_app_quotient_obj F K)))

/-- The image under `Qh` of the homotopy class of a morphism of complexes `f` is `Q(f)`, up to
`DerivedCategory.quotientCompQhIso`. -/
theorem Qh_map_quotient_map {A B : CochainComplex C₁ ℤ} (f : A ⟶ B) :
    DerivedCategory.Qh.map ((HomotopyCategory.quotient C₁ (ComplexShape.up ℤ)).map f) =
      (DerivedCategory.quotientCompQhIso C₁).hom.app A ≫
        DerivedCategory.Q.map f ≫ (DerivedCategory.quotientCompQhIso C₁).inv.app B := by
  rw [← Category.assoc, ← DerivedCategory.quotientCompQhIso_hom_naturality, Category.assoc,
    Iso.hom_inv_id_app]
  exact (Category.comp_id _).symm

end CategoryTheory.Functor

end
