/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForStacks.Algebra.Homology.DerivedCategory.LiftNatTrans
public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor

/-!
# A right derived functor computed on the image of an exact functor

Let `S₁ : A₁ ⥤ B₁`, `S₂ : A₂ ⥤ B₂` and `H : A₁ ⥤ A₂` be exact functors of abelian categories and
let `G : B₁ ⥤ B₂` be an additive functor with `S₁ ⋙ G ≅ H ⋙ S₂`.  Let `RG : D(B₁) ⥤ D(B₂)` be a
functor with a morphism `α : G(K) ⟶ RG(K)`, natural in the complex `K`, such as a right derived
functor of `G` with its unit.  If `α` is invertible at the complexes `S₁(K)`, then
`S₂(H(X)) ≅ RG(S₁(X))`, naturally in `X` in `D(A₁)` and compatibly with the shifts.

## Main definitions

* `DerivedCategory.unitQ`: the morphism `G(K) ⟶ RG(K)` for complexes `K`, for a morphism that is
  natural in the homotopy category.
* `DerivedCategory.rightDerivedSquareIso`: the isomorphism `S₂(H(X)) ≅ RG(S₁(X))`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DerivedCategory

variable {A₁ A₂ B₁ B₂ : Type*} [Category* A₁] [Category* A₂] [Category* B₁] [Category* B₂]
  [Abelian A₁] [Abelian A₂] [Abelian B₁] [Abelian B₂] [HasDerivedCategory A₁]
  [HasDerivedCategory A₂] [HasDerivedCategory B₁] [HasDerivedCategory B₂]
  {G : B₁ ⥤ B₂} [G.Additive] {RG : DerivedCategory B₁ ⥤ DerivedCategory B₂}
  (α : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ Qh ⟶ Qh ⋙ RG)

/-- A morphism `G(K) ⟶ RG(K)` natural in the homotopy category, as a morphism natural in the
complex `K`. -/
def unitQ : G.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ Q ⟶ Q ⋙ RG :=
  Functor.whiskerLeft _ (quotientCompQhIso B₂).inv ≫ (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (G.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv Qh ≫
      (Functor.associator _ _ _).hom ≫
        Functor.whiskerLeft (HomotopyCategory.quotient B₁ (ComplexShape.up ℤ)) α ≫
          (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (quotientCompQhIso B₁).hom RG

/-- If `α` is an isomorphism at a complex `K`, seen in the homotopy category, then the morphism
`G(K) ⟶ RG(K)` is an isomorphism. -/
lemma isIso_unitQ_app (K : CochainComplex B₁ ℤ)
    [IsIso (α.app ((HomotopyCategory.quotient B₁ (ComplexShape.up ℤ)).obj K))] :
    IsIso ((unitQ α).app K) := by
  simp only [unitQ, NatTrans.comp_app, Functor.whiskerLeft_app, Functor.whiskerRight_app]
  infer_instance

instance instCommShiftUnitQ [RG.CommShift ℤ] [NatTrans.CommShift α ℤ] :
    NatTrans.CommShift (unitQ α) ℤ := by
  dsimp only [unitQ]
  infer_instance

variable {S₁ : A₁ ⥤ B₁} {S₂ : A₂ ⥤ B₂} {H : A₁ ⥤ A₂} [S₁.Additive] [S₂.Additive] [H.Additive]
  [PreservesFiniteLimits S₁] [PreservesFiniteColimits S₁]
  [PreservesFiniteLimits S₂] [PreservesFiniteColimits S₂]
  [PreservesFiniteLimits H] [PreservesFiniteColimits H]
  (i : S₁ ⋙ G ≅ H ⋙ S₂)

/-- The isomorphism `S₂(H(K)) ≅ G(S₁(K))` for complexes `K`, computed in each degree. -/
def rightDerivedSquareComplexIso :
    H.mapHomologicalComplex (ComplexShape.up ℤ) ⋙ S₂.mapHomologicalComplex (ComplexShape.up ℤ) ≅
      S₁.mapHomologicalComplex (ComplexShape.up ℤ) ⋙
        G.mapHomologicalComplex (ComplexShape.up ℤ) :=
  Functor.mapHomologicalComplexCompIso (Iso.refl (H ⋙ S₂)) _ ≪≫
    (Functor.mapHomologicalComplexCompIso i _).symm

instance : NatTrans.CommShift (rightDerivedSquareComplexIso i).hom ℤ := by
  dsimp only [rightDerivedSquareComplexIso, Iso.trans_hom, Iso.symm_hom]
  infer_instance

/-- The morphism `S₂(H(K)) ⟶ RG(S₁(K))` natural in the complex `K`. -/
def rightDerivedSquareQ :
    Q ⋙ H.mapDerivedCategory ⋙ S₂.mapDerivedCategory ⟶ Q ⋙ S₁.mapDerivedCategory ⋙ RG :=
  (Functor.associator _ _ _).inv ≫ Functor.whiskerRight H.mapDerivedCategoryFactors.hom _ ≫
    (Functor.associator _ _ _).hom ≫ Functor.whiskerLeft _ S₂.mapDerivedCategoryFactors.hom ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight (rightDerivedSquareComplexIso i).hom Q ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft (S₁.mapHomologicalComplex (ComplexShape.up ℤ)) (unitQ α) ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight S₁.mapDerivedCategoryFactors.inv RG ≫ (Functor.associator _ _ _).hom

variable (hα : ∀ K : CochainComplex A₁ ℤ,
  IsIso (α.app ((HomotopyCategory.quotient B₁ (ComplexShape.up ℤ)).obj
    ((S₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K))))

include hα in
/-- If `α` is invertible at the complexes `S₁(K)`, the morphism `S₂(H(K)) ⟶ RG(S₁(K))`, natural in
the complex `K`, is an isomorphism. -/
lemma isIso_rightDerivedSquareQ : IsIso (rightDerivedSquareQ α i) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro K
  have := isIso_unitQ_app α ((S₁.mapHomologicalComplex (ComplexShape.up ℤ)).obj K)
  simp only [rightDerivedSquareQ, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.whiskerRight_app]
  infer_instance

/-- If `α` is invertible at the complexes `S₁(K)`, the isomorphism `S₂(H(X)) ≅ RG(S₁(X))`,
natural in `X` in `D(A₁)`. -/
def rightDerivedSquareIso :
    H.mapDerivedCategory ⋙ S₂.mapDerivedCategory ≅ S₁.mapDerivedCategory ⋙ RG :=
  haveI := isIso_rightDerivedSquareQ α i hα
  liftNatIso (asIso (rightDerivedSquareQ α i))

variable [RG.CommShift ℤ] [NatTrans.CommShift α ℤ]

instance instCommShiftRightDerivedSquareQ :
    NatTrans.CommShift (rightDerivedSquareQ α i) ℤ := by
  dsimp only [rightDerivedSquareQ]
  infer_instance

/-- The isomorphism `S₂(H(X)) ≅ RG(S₁(X))` commutes with the shifts. -/
instance instCommShiftRightDerivedSquareIsoHom :
    NatTrans.CommShift (rightDerivedSquareIso α i hα).hom ℤ :=
  instCommShiftLiftNatTrans (rightDerivedSquareQ α i)

end DerivedCategory
