/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.MapDerivedCategoryComparisons

/-!
# The comparison of a functor with its derived functor, at the class of a complex

Let $F$ be an additive functor between abelian categories and $RF$ a functor on the derived
category with a comparison from $F$ on the homotopy category, for instance a right derived functor
of $F$.  Every complex $M$ then has a comparison $F(M) \to RF(M)$ in the derived category.  This
file shows that it is compatible with an exact functor $E$ and an isomorphism $E \circ F \cong G$.

## Main definitions

* `DCAG.DerivedCategoryComparisons.derivedUnitQ`: the comparison $F(M) \to RF(M)$.

## Main results

* `DCAG.DerivedCategoryComparisons.map_derivedUnitQ_comp`: the compatibility.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

noncomputable section

namespace DCAG.DerivedCategoryComparisons

variable {A B C : Type*} [Category A] [Abelian A] [Category B] [Abelian B] [Category C] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]

/-- For an additive functor $F$ with a comparison `α` to a functor $RF$ on the derived category, as
for a right derived functor, the comparison $F(M) \to RF(M)$ at the class of a complex $M$. -/
def derivedUnitQ (F : A ⥤ B) [F.Additive] {RF : DerivedCategory A ⥤ DerivedCategory B}
    (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
    (M : CochainComplex A ℤ) :
    DerivedCategory.Q.obj ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ⟶
      RF.obj (DerivedCategory.Q.obj M) :=
  (DerivedCategory.quotientCompQhIso B).inv.app _ ≫
    DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app M) ≫
      α.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj M) ≫
        RF.map ((DerivedCategory.quotientCompQhIso A).hom.app M)

/-- The pasting of the squares used for the comparison of two right derived functors. -/
private lemma comp_eq_of_squares {D : Type*} [Category D] {a b b' c d e f g h j : D}
    {x₁ : a ⟶ b} {x₂ : b ⟶ b} {x₃ : b ⟶ c} {x₄ : c ⟶ d} {t : d ⟶ e} {t' : c ⟶ f} {x₅ : f ⟶ e}
    {k : b ⟶ g} {s : g ⟶ h} {y : h ⟶ f} {q : g ⟶ b'} {fE : a ⟶ b'} {eQ : b' ⟶ j} {qi : j ⟶ h}
    {x₁' : b ⟶ a} {id' : h ⟶ h}
    (hx : x₂ = 𝟙 b) (hi : id' = 𝟙 h) (h₁ : x₄ ≫ t = t' ≫ x₅) (h₂ : x₃ ≫ t' = k ≫ s ≫ y)
    (h₃ : k ≫ q = x₁' ≫ fE) (h₄ : x₁ ≫ x₁' = 𝟙 a) (h₅ : s = q ≫ eQ ≫ qi) :
    (x₁ ≫ x₂ ≫ x₃ ≫ x₄) ≫ t = fE ≫ eQ ≫ qi ≫ id' ≫ y ≫ x₅ := by
  rw [hx, hi]
  simp only [Category.assoc, Category.id_comp]
  rw [h₁, reassoc_of% h₂, h₅]
  simp only [Category.assoc]
  rw [reassoc_of% h₃, reassoc_of% h₄]

variable (F : A ⥤ B) [F.Additive] (E : B ⥤ C) [E.Additive] [PreservesFiniteLimits E]
  [PreservesFiniteColimits E] (G : A ⥤ C) [G.Additive] (ε : F ⋙ E ≅ G)
  {RF : DerivedCategory A ⥤ DerivedCategory B} {RG : DerivedCategory A ⥤ DerivedCategory C}
  (α : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RF)
  (β : G.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶ DerivedCategory.Qh ⋙ RG)
  (τ : RF ⋙ E.mapDerivedCategory ⟶ RG)

/-- Let $E$ be an exact functor and $\varepsilon : E \circ F \cong G$, and let $\tau$ be a natural
transformation from $E \circ RF$ to $RG$ which is compatible with the comparisons of $F$ and $G$ on
the homotopy category.  Then the comparison $F(M) \to RF(M)$ is carried by $E$ and $\tau$ to the
comparison $G(M) \to RG(M)$. -/
theorem map_derivedUnitQ_comp (M : CochainComplex A ℤ)
    (hτ : E.mapDerivedCategory.map (α.app ((HomotopyCategory.quotient A _).obj M)) ≫
        τ.app (DerivedCategory.Qh.obj ((HomotopyCategory.quotient A _).obj M)) =
      E.mapDerivedCategoryFactorsh.hom.app ((F.mapHomotopyCategory (ComplexShape.up ℤ)).obj
          ((HomotopyCategory.quotient A _).obj M)) ≫
        DerivedCategory.Qh.map ((HomotopyCategory.quotient C (ComplexShape.up ℤ)).map
          ((NatIso.mapHomologicalComplex ε (ComplexShape.up ℤ)).hom.app M)) ≫
        β.app ((HomotopyCategory.quotient A _).obj M)) :
    E.mapDerivedCategory.map (derivedUnitQ F α M) ≫ τ.app (DerivedCategory.Q.obj M) =
      E.mapDerivedCategoryFactors.hom.app ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M) ≫
        DerivedCategory.Q.map ((NatIso.mapHomologicalComplex ε (ComplexShape.up ℤ)).hom.app M) ≫
          derivedUnitQ G β M := by
  have h₃ := mapDerivedCategoryFactorsh_hom_app_comp_quotientCompQhIso_hom E
    ((F.mapHomologicalComplex (ComplexShape.up ℤ)).obj M)
  have h₅ := (DerivedCategory.quotientCompQhIso C).hom.naturality
    ((NatIso.mapHomologicalComplex ε (ComplexShape.up ℤ)).hom.app M)
  have h₅' := (Iso.eq_comp_inv
    ((DerivedCategory.quotientCompQhIso C).app ((G.mapHomologicalComplex (ComplexShape.up ℤ)).obj
      M))).2 h₅
  refine Eq.trans (congrArg (· ≫ _) ?_) (comp_eq_of_squares (x₂ := E.mapDerivedCategory.map
      (DerivedCategory.Qh.map ((F.mapHomotopyCategoryFactors (ComplexShape.up ℤ)).inv.app M)))
    ((congrArg E.mapDerivedCategory.map (CategoryTheory.Functor.map_id DerivedCategory.Qh _)).trans
      (CategoryTheory.Functor.map_id _ _))
    (CategoryTheory.Functor.map_id DerivedCategory.Qh _)
    (τ.naturality ((DerivedCategory.quotientCompQhIso A).hom.app M)) hτ h₃
    ((E.mapDerivedCategory.map_comp _ _).symm.trans ((congrArg _
      (Iso.inv_hom_id_app (DerivedCategory.quotientCompQhIso B) _)).trans
      (CategoryTheory.Functor.map_id _ _)))
    (h₅'.trans (Category.assoc _ _ _)))
  exact (Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·)
    ((Functor.map_comp _ _ _).trans (congrArg (_ ≫ ·) (Functor.map_comp _ _ _))))

end DCAG.DerivedCategoryComparisons
