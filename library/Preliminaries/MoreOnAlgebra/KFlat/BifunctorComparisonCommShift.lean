/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/KFlat/BifunctorComparisonCommShift.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Categories.Localization.BifunctorCommShiftTwoLiftingIso
public import Preliminaries.MoreOnAlgebra.KFlat.BifunctorCommShiftTwoInstances

/-!
# The K-flat comparison commutes with the shifts

Let `F : A ⥤ B ⥤ D` be an additive bifunctor between abelian categories whose total complexes exist.
The isomorphisms between the derived bifunctor on K-flat complexes and the total complex commute
with the shifts in both variables.

## Main results

* `CochainComplex.KFlatBifunctor.homotopyBifunctorComparisonIso_commShift₂`: the homotopy
  descent's lifting isomorphism commutes with the shifts in both variables.
* `CochainComplex.KFlatBifunctor.derivedBifunctorComparisonIso_commShift₂`: the derived
  descent's lifting isomorphism commutes with the shifts in both variables.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Localization

namespace CochainComplex.KFlatBifunctor

variable {A B D : Type*} [Category A] [Category B] [Category D]
  [Abelian A] [Abelian B] [Abelian D]
  (F : A ⥤ B ⥤ D) [F.Additive] [∀ X, (F.obj X).Additive]
  [∀ (K₁ : HomologicalComplex A (ComplexShape.up ℤ))
      (K₂ : HomologicalComplex B (ComplexShape.up ℤ)),
      K₁.HasMapBifunctor K₂ F (ComplexShape.up ℤ)]

/-- The lifting isomorphism of the homotopy-category descent commutes with the shifts in both
variables.  `CochainComplex.KFlatBifunctor.instCommShift₂IntHomotopyBifunctor` is
`CategoryTheory.Functor.CommShift₂.ofLocalizationInt` at this very lifting, so this is
`CategoryTheory.Localization.lifting₂_iso_hom_commShift₂Int`. -/
theorem homotopyBifunctorComparisonIso_commShift₂ :
    letI : ((((Functor.whiskeringLeft₂ (HomotopyCategory D (ComplexShape.up ℤ))).obj
          (HomotopyCategory.quotient A (ComplexShape.up ℤ))).obj
        (HomotopyCategory.quotient B (ComplexShape.up ℤ))).obj
          (homotopyBifunctor F)).CommShift₂Int :=
      inferInstanceAs ((HomotopyCategory.quotient A (ComplexShape.up ℤ) ⋙
        (homotopyBifunctor F ⋙ (Functor.whiskeringLeft _ _ _).obj
          (HomotopyCategory.quotient B (ComplexShape.up ℤ)))).CommShift₂Int)
    NatTrans.CommShift₂Int
      (Localization.Lifting₂.iso (HomotopyCategory.quotient A (ComplexShape.up ℤ))
        (HomotopyCategory.quotient B (ComplexShape.up ℤ))
        (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
        (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
        (totalToHomotopy F) (homotopyBifunctor F)).hom :=
  Localization.lifting₂_iso_hom_commShift₂Int
    (HomotopyCategory.quotient A (ComplexShape.up ℤ))
    (HomotopyCategory.quotient B (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences A (ComplexShape.up ℤ))
    (HomologicalComplex.homotopyEquivalences B (ComplexShape.up ℤ))
    (totalToHomotopy F) (homotopyBifunctor F)

variable [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory D]
  [(kFlatQLeft F).IsLocalization (kFlatQuasiIsoLeft F)]
  [(kFlatQ F).IsLocalization (kFlatQuasiIso F)]

/-- The lifting isomorphism of the derived descent commutes with the shifts in both
variables, i.e. `CochainComplex.KFlatBifunctor.derivedBifunctorComparisonIso` is
shift-compatible.  `instCommShift₂IntDerivedBifunctor` is
`CategoryTheory.Functor.CommShift₂.ofLocalizationInt` at this very lifting, so this is
`CategoryTheory.Localization.lifting₂_iso_hom_commShift₂Int`. -/
theorem derivedBifunctorComparisonIso_commShift₂ :
    letI : ((((Functor.whiskeringLeft₂ (DerivedCategory D)).obj (kFlatQLeft F)).obj
        (kFlatQ F)).obj (derivedBifunctor F)).CommShift₂Int :=
      inferInstanceAs (((kFlatQLeft F) ⋙ (derivedBifunctor F ⋙
        (Functor.whiskeringLeft _ _ _).obj (kFlatQ F))).CommShift₂Int)
    NatTrans.CommShift₂Int (derivedBifunctorComparisonIso F).hom :=
  Localization.lifting₂_iso_hom_commShift₂Int
    (kFlatQLeft F) (kFlatQ F) (kFlatQuasiIsoLeft F) (kFlatQuasiIso F)
    (kFlatToDerived F) (derivedBifunctor F)

end CochainComplex.KFlatBifunctor
