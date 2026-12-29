/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Localization/AbsoluteLeftDerivedAdjunction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.ExactFunctor
public import Mathlib.Algebra.Homology.DerivedCategory.Fractions
public import Mathlib.CategoryTheory.Functor.Derived.Adjunction
public import Preliminaries.Categories.Localization.LeftDerivedByResolutions
public import Preliminaries.DerivedCategories.Localization.DerivingAdjoints

/-!
# Derived adjunction when the right adjoint is exact

Let `L ⊣ R` be an adjunction of additive functors between abelian categories with derived
categories, with `R` exact. A left derived functor of the degreewise `L` on the unbounded homotopy
category which is absolute, that is, remains a left derived functor after post-composition with
the functor `R.mapDerivedCategory` induced by `R`, is left adjoint to `R.mapDerivedCategory`. A
left derived functor computed by a resolving class of objects is absolute, so the adjunction holds
whenever the left derived functor of `L` is computed by resolutions.

## Main results

* `CategoryTheory.LeftDerivedByResolutions.isLeftDerivedFunctor_comp_of_resolutions`: a left
  derived functor computed by resolutions is absolute.
* `CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategory_of_exact` and
  `CategoryTheory.Functor.isRightDerivedFunctor_mapDerivedCategory_comp_of_exact`: the derived
  functor of an exact functor is an absolute right derived functor.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
  CategoryTheory.LeftDerivedByResolutions

universe v₁ v₂ u₁ u₂

namespace CategoryTheory.LeftDerivedByResolutions

/-- **A left derived functor computed by resolutions is absolute.** If `P` is a resolving class
for `W` and `F` inverts the morphisms of `W` between objects satisfying `P`, then a left derived
functor `LF` of `F` stays a left derived functor after post-composition with an arbitrary functor
`Ψ`, the comparison being the whiskered one. -/
public lemma isLeftDerivedFunctor_comp_of_resolutions
    {C : Type u₁} [Category.{v₁} C]
    (W : MorphismProperty C) [W.HasRightCalculusOfFractions]
    (P : ObjectProperty C)
    (hP : ∀ X : C, ∃ (Y : C) (_ : P Y) (s : Y ⟶ X), W s)
    {H D H' : Type*} [Category H] [Category D] [Category H'] (F : C ⥤ H)
    (hF : ∀ {X Y : C} (s : X ⟶ Y), W s → P X → P Y → IsIso (F.map s))
    (L : C ⥤ D) [L.IsLocalization W] (LF : D ⥤ H) (α : L ⋙ LF ⟶ F)
    [LF.IsLeftDerivedFunctor α W] (Ψ : H ⥤ H') :
    (LF ⋙ Ψ).IsLeftDerivedFunctor ((L.associator LF Ψ).inv ≫ whiskerRight α Ψ) W := by
  refine isLeftDerivedFunctor_of_isIso_on_resolutions W P hP (F ⋙ Ψ)
    (fun s hs hX hY => by
      have := hF s hs hX hY
      dsimp
      infer_instance)
    L (LF ⋙ Ψ) _ (fun X hX => ?_)
  have := isIso_app_of_resolutions W P hP F hF L LF α X hX
  dsimp
  infer_instance

end CategoryTheory.LeftDerivedByResolutions

namespace CategoryTheory

variable {A : Type u₁} {B : Type u₂} [Category.{v₁} A] [Category.{v₂} B]
  [Abelian A] [Abelian B] [HasDerivedCategory A] [HasDerivedCategory B]

namespace Functor

variable (R : B ⥤ A) [R.Additive] [PreservesFiniteLimits R] [PreservesFiniteColimits R]

/-- The functor induced by an exact functor on unbounded derived categories is the right derived
functor of its degreewise action on the homotopy category. -/
public lemma isRightDerivedFunctor_mapDerivedCategory_of_exact :
    R.mapDerivedCategory.IsRightDerivedFunctor R.mapDerivedCategoryFactorsh.inv
      (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)) :=
  Functor.isRightDerivedFunctor_of_inverts _ _ R.mapDerivedCategoryFactorsh

/-- The degreewise action of an exact functor on the homotopy category, followed by the
localization, inverts quasi-isomorphisms. -/
public lemma isInvertedBy_mapHomotopyCategory_comp_Qh_of_exact :
    (HomotopyCategory.quasiIso B (ComplexShape.up ℤ)).IsInvertedBy
      (R.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) := by
  rw [← MorphismProperty.IsInvertedBy.iff_of_iso _ R.mapDerivedCategoryFactorsh]
  exact MorphismProperty.IsInvertedBy.of_comp _ _
    (Localization.inverts DerivedCategory.Qh _) _

end Functor

end CategoryTheory

end
