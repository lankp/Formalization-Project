/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/HomotopyCategory/ExactFunctorHomology.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.HomologySequence
public import Preliminaries.DerivedCategories.ShortComplex.MapHomologyPi

/-!
# Exact functors and the homology of complexes

An exact additive functor `E : A ⥤ B` between abelian categories commutes with the homology of
cochain complexes: on complexes, on the homotopy category and on the derived category.

## Main definitions

* `DCAG.Homology.mapHomotopyCategoryIso`: the isomorphism between the functors on homotopy
  categories that an isomorphism of additive functors induces.
* `DCAG.Homology.exactHomologyIso`, `DCAG.Homology.homotopyHomologyIso` and
  `DCAG.Homology.derivedHomologyIso`: the isomorphism `H ⁿ ∘ E ≅ E ∘ H ⁿ` on complexes, on the
  homotopy category and on the derived category.
* `DCAG.Homology.derivedSourceIso`: the isomorphism `E (H ^ q (F (K))) ≅ H ^ q (E (F (K)))` on the
  homotopy category, for an additive functor `F`.
* `DCAG.Homology.mapDerivedCategoryIdIso`: the identity functor induces the identity of the derived
  category.

## Main results

* `DCAG.Homology.exactHomologyIso_hom_app_homologyπ`: the isomorphism on complexes is compatible
  with the projection from cycles to homology.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Homology

universe w₁ v₁ v₂ v₃ u₁ u₂ u₃

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]

/-- The isomorphism between the functors on homotopy categories that an isomorphism of additive
functors induces. -/
def mapHomotopyCategoryIso [Preadditive A] [Preadditive B] {F G : A ⥤ B}
    [F.Additive] [G.Additive] (e : F ≅ G) (c : ComplexShape ℤ) :
    F.mapHomotopyCategory c ≅ G.mapHomotopyCategory c where
  hom := NatTrans.mapHomotopyCategory e.hom c
  inv := NatTrans.mapHomotopyCategory e.inv c
  hom_inv_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.hom_inv_id, NatTrans.mapHomotopyCategory_id]
  inv_hom_id := by
    rw [← NatTrans.mapHomotopyCategory_comp, e.inv_hom_id, NatTrans.mapHomotopyCategory_id]

/-- The isomorphism on homotopy categories given by `e₁ : F ⋙ G ≅ H`, followed by that of
`e₂ : H ≅ H'`, is that of the composite `F ⋙ G ≅ H'`. -/
theorem mapHomotopyCategoryCompIso_trans_mapHomotopyCategoryIso {C : Type u₃}
    [Category.{v₃} C] [Preadditive A] [Preadditive B] [Preadditive C] {F : A ⥤ B} {G : B ⥤ C}
    {H H' : A ⥤ C} [F.Additive] [G.Additive] [H.Additive] [H'.Additive] (e₁ : F ⋙ G ≅ H)
    (e₂ : H ≅ H') (c : ComplexShape ℤ) :
    Functor.mapHomotopyCategoryCompIso e₁ c ≪≫ mapHomotopyCategoryIso e₂ c =
      Functor.mapHomotopyCategoryCompIso (e₁ ≪≫ e₂) c := by
  ext ⟨K⟩
  refine ((HomotopyCategory.quotient C c).map_comp _ _).symm.trans
    (congrArg (HomotopyCategory.quotient C c).map ?_)
  ext n
  simp

section Abelian

variable [Abelian A] [Abelian B] (E : A ⥤ B) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (n : ℤ)

/-- The isomorphism `H ⁿ (E (K)) ≅ E (H ⁿ (K))` for complexes `K` and an exact functor `E`. -/
def exactHomologyIso :
    E.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        HomologicalComplex.homologyFunctor B (ComplexShape.up ℤ) n ≅
      HomologicalComplex.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E :=
  NatIso.ofComponents (fun K ↦ (K.sc n).mapHomologyIso E) (fun φ ↦
    ShortComplex.mapHomologyIso_hom_naturality
      ((HomologicalComplex.shortComplexFunctor A (ComplexShape.up ℤ) n).map φ) E)

/-- The isomorphism `H ⁿ (E (K)) ≅ E (H ⁿ (K))` is compatible with the projections from cycles to
homology. -/
theorem exactHomologyIso_hom_app_homologyπ (K : CochainComplex A ℤ) :
    ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n ≫
        (exactHomologyIso E n).hom.app K =
      ((K.sc n).mapCyclesIso E).hom ≫ E.map (K.homologyπ n) :=
  ShortComplex.homologyπ_comp_mapHomologyIso_hom (K.sc n) E

/-- The inverse isomorphism `E (H ⁿ (K)) ≅ H ⁿ (E (K))` is compatible with the projections from
cycles to homology. -/
theorem map_homologyπ_exactHomologyIso_inv_app (K : CochainComplex A ℤ) :
    E.map (K.homologyπ n) ≫ (exactHomologyIso E n).inv.app K =
      ((K.sc n).mapCyclesIso E).inv ≫
        ((E.mapHomologicalComplex (ComplexShape.up ℤ)).obj K).homologyπ n :=
  (Iso.comp_inv_eq ((exactHomologyIso E n).app K)).2 (((Iso.eq_inv_comp _).2
    (exactHomologyIso_hom_app_homologyπ E n K).symm).trans (Category.assoc _ _ _).symm)

/-- The isomorphism `H ⁿ (E (K)) ≅ E (H ⁿ (K))` for objects `K` of the derived category and an exact
functor `E`. -/
def derivedHomologyIso [HasDerivedCategory A] [HasDerivedCategory B] :
    E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n ≅
      DerivedCategory.homologyFunctor A n ⋙ E :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso A (ComplexShape.up ℤ))
    (DerivedCategory.Q ⋙ (E.mapDerivedCategory ⋙ DerivedCategory.homologyFunctor B n))
    (DerivedCategory.Q ⋙ (DerivedCategory.homologyFunctor A n ⋙ E)) _ _
    (Functor.isoWhiskerRight E.mapDerivedCategoryFactors
        (DerivedCategory.homologyFunctor B n) ≪≫
      Functor.isoWhiskerLeft (E.mapHomologicalComplex (ComplexShape.up ℤ))
        (DerivedCategory.homologyFunctorFactors B n) ≪≫
      exactHomologyIso E n ≪≫
      Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactors A n).symm E)

/-- The isomorphism `E (H ⁿ (K)) ≅ H ⁿ (E (K))` for complexes `K`, where the homology is that of the
homotopy category. -/
def quotHomologyIso :
    HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E) ≅
      HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
          HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n) :=
  Functor.isoWhiskerRight
      (HomotopyCategory.homologyFunctorFactors A (ComplexShape.up ℤ) n) E ≪≫
    (exactHomologyIso E n).symm ≪≫
    Functor.isoWhiskerLeft (E.mapHomologicalComplex (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctorFactors B (ComplexShape.up ℤ) n).symm

/-- The isomorphism `E (H ⁿ (K)) ≅ H ⁿ (E (K))` for objects `K` of the homotopy category and an
exact functor `E`. -/
def homotopyHomologyIso :
    HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E ≅
      E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n :=
  Localization.liftNatIso (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ)) _ _
    (HomotopyCategory.homologyFunctor A (ComplexShape.up ℤ) n ⋙ E)
    (E.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
      HomotopyCategory.homologyFunctor B (ComplexShape.up ℤ) n) (quotHomologyIso E n)

end Abelian

section Source

variable {P : Type u₂} {G : Type u₃} [Category.{v₂} P] [Category.{v₃} G]
  [Abelian A] [Abelian P] [Abelian G] [HasDerivedCategory P] [HasDerivedCategory G]
  (F : A ⥤ P) [F.Additive] (E : P ⥤ G) [E.Additive]
  [PreservesFiniteLimits E] [PreservesFiniteColimits E] (q : ℤ)

/-- The isomorphism `E (H ^ q (F (K))) ≅ H ^ q (E (F (K)))` for objects `K` of the homotopy
category, an additive functor `F` and an exact functor `E`; the homology is that of the derived
category. -/
def derivedSourceIso :
    ((F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) ⋙
        DerivedCategory.homologyFunctor P q) ⋙ E ≅
      (F ⋙ E).mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor G q) :=
  Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (Functor.isoWhiskerRight (DerivedCategory.homologyFunctorFactorsh P q) E) ≪≫
    Functor.isoWhiskerLeft (F.mapHomotopyCategory (ComplexShape.up ℤ))
      (homotopyHomologyIso E q) ≪≫
    Functor.isoWhiskerRight
      (Functor.mapHomotopyCategoryCompIso (Iso.refl (F ⋙ E)) (ComplexShape.up ℤ))
      (HomotopyCategory.homologyFunctor G (ComplexShape.up ℤ) q) ≪≫
    Functor.isoWhiskerLeft ((F ⋙ E).mapHomotopyCategory (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactorsh G q).symm

end Source

section Identity

variable {C₁ : Type u₁} [Category.{v₁} C₁] [Abelian C₁] [HasDerivedCategory.{w₁} C₁]

/-- The functor on derived categories that the identity functor induces is the identity. -/
def mapDerivedCategoryIdIso : (𝟭 C₁).mapDerivedCategory ≅ 𝟭 (DerivedCategory C₁) :=
  Localization.liftNatIso DerivedCategory.Q
    (HomologicalComplex.quasiIso C₁ (ComplexShape.up ℤ))
    ((𝟭 C₁).mapHomologicalComplex (ComplexShape.up ℤ) ⋙ DerivedCategory.Q)
    DerivedCategory.Q (𝟭 C₁).mapDerivedCategory (𝟭 _)
    (Functor.isoWhiskerRight (Functor.mapHomologicalComplexIdIso C₁ (ComplexShape.up ℤ))
      DerivedCategory.Q ≪≫ Functor.leftUnitor _)

end Identity

end DCAG.Homology

end
