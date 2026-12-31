/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/MapDerivedCategoryHomologyFactorsh.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorExtendHomotopyHomology
public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryHomology

/-!
# The homology of the image of a complex under an exact functor

## Main results

* `CategoryTheory.Functor.mapDerivedCategoryHomologyIso_hom_app_Q`: for an exact additive functor
  `F` and a complex `M`, the isomorphism `Hⁿ(F(M)) ≅ F(Hⁿ(M))` of the derived category is the one of
complexes.  -/

@[expose] public noncomputable section

open CategoryTheory Category Limits

namespace CategoryTheory.Functor

universe w₁ w₂ v₁ v₂ u₁ u₂

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]
  {C₂ : Type u₂} [Category.{v₂} C₂] [Abelian C₂] [HasDerivedCategory.{w₂} C₂]
  (F : C₁ ⥤ C₂) [F.Additive] [PreservesFiniteLimits F] [PreservesFiniteColimits F]

/-- For an exact additive functor `F` and a complex `M`, the isomorphism `Hⁿ(F(M)) ≅ F(Hⁿ(M))` of
the derived category is the isomorphism `mapHomologicalComplexHomologyIso` for complexes, up to the
identifications of the homology of a complex with that of its image in the derived category. -/
theorem mapDerivedCategoryHomologyIso_hom_app_Q (n : ℤ) (M : CochainComplex C₁ ℤ) :
    (F.mapDerivedCategoryHomologyIso n).hom.app (DerivedCategory.Q.obj M) =
      (DerivedCategory.homologyFunctor C₂ n).map (F.mapDerivedCategoryFactors.hom.app M) ≫
        (DerivedCategory.homologyFunctorFactors C₂ n).hom.app
            ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
          (F.mapHomologicalComplexHomologyIso (ComplexShape.up ℤ) n).hom.app M ≫
            F.map ((DerivedCategory.homologyFunctorFactors C₁ n).inv.app M) := by
  have h : (F.mapDerivedCategoryHomologyIso n).hom = Localization.liftNatTrans
      DerivedCategory.Q (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
      ((F.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q) ⋙
        DerivedCategory.homologyFunctor C₂ n)
      (DerivedCategory.Q ⋙ DerivedCategory.homologyFunctor C₁ n ⋙ F)
      (F.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor C₂ n)
      (DerivedCategory.homologyFunctor C₁ n ⋙ F)
      (F.mapDerivedCategoryHomologyIsoAux n).hom := rfl
  rw [h, Localization.liftNatTrans_app]
  simp only [Functor.mapDerivedCategoryHomologyIsoAux, Iso.trans_hom, NatTrans.comp_app,
    Functor.associator_hom_app, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom,
    Functor.whiskerLeft_app, Functor.whiskerRight_app, Iso.symm_hom,
    Localization.Lifting.compRight_iso, Localization.Lifting.compLeft_iso, Iso.refl_inv,
    NatTrans.id_app, Category.id_comp, Category.comp_id]
  rfl

end CategoryTheory.Functor

end
