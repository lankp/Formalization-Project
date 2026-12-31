/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/DerivedSections/
SheafificationOfTheCohomologyPresheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Preliminaries.DifferentialGradedAlgebra.Cohomology
public import Preliminaries.DerivedCategories.DerivedCategory.KInjectiveLocalization
public import Preliminaries.DerivedCategories.DerivedTildeEquivalence.AbsoluteRightDerived

/-!
# Composition of an unbounded right derived functor with a functor

Let `A` be a Grothendieck abelian category, `F` a functor on its homotopy category and `RF` the
right derived functor of `F`. For every functor `G`, the composition `RF ⋙ G` is the right derived
functor of `F ⋙ G`.

## Main definitions

* `DCAG.Cohomology.SiteCohomologyPresheaf.totalRightDerivedCompUnit`: the morphism `F ⋙ G ⟶ RF ⋙ G`.

## Main results

* `DCAG.Cohomology.SiteCohomologyPresheaf.isRightDerivedFunctor_totalRightDerived_comp`: this
  statement.

## References

* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

@[expose] public noncomputable section

open CategoryTheory

namespace DCAG.Cohomology.SiteCohomologyPresheaf

universe u v uB vB uH vH wG wD

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{wG} A]
  [HasDerivedCategory.{wD} A] {B : Type uB} [Category.{vB} B] {H : Type uH} [Category.{vH} H]

/-- The morphism `F ⋙ G ⟶ RF ⋙ G` that the unit `F ⟶ RF` induces. -/
def totalRightDerivedCompUnit (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) :
    F ⋙ G ⟶ DerivedCategory.Qh ⋙ (F.totalRightDerived DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙ G) :=
  Functor.whiskerRight (F.totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) G ≫
    (Functor.associator DerivedCategory.Qh _ G).hom

omit [IsGrothendieckAbelian.{wG} A] in
/-- The component of `totalRightDerivedCompUnit` at `K` is the image under `G` of the unit
`F(K) ⟶ RF(K)`. -/
@[simp]
theorem totalRightDerivedCompUnit_app (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) (K : HomotopyCategory A (ComplexShape.up ℤ)) :
    (totalRightDerivedCompUnit F G).app K =
      G.map ((F.totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))).app K) := by
  simp [totalRightDerivedCompUnit]

/-- The composition `RF ⋙ G` is the right derived functor of `F ⋙ G`. -/
theorem isRightDerivedFunctor_totalRightDerived_comp
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) :
    (F.totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙ G).IsRightDerivedFunctor
      (totalRightDerivedCompUnit F G) (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) :=
  DCAG.SmallDerivedCategory.isRightDerivedFunctor_comp_of_exists_quasiIso_isKInjective
    Localization.enoughKInjectives F _ _ G

/-- The composition `RF ⋙ G` is the right derived functor of `F ⋙ G`, for the unit of `RF` whiskered
with `G`. -/
instance isRightDerivedFunctor_totalRightDerived_whiskerRight
    (F : HomotopyCategory A (ComplexShape.up ℤ) ⥤ B)
    [F.HasRightDerivedFunctor (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (G : B ⥤ H) :
    (F.totalRightDerived DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) ⋙ G).IsRightDerivedFunctor
      (Functor.whiskerRight (F.totalRightDerivedUnit DerivedCategory.Qh
        (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) G)
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ)) := by
  have h : Functor.whiskerRight (F.totalRightDerivedUnit DerivedCategory.Qh
      (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))) G = totalRightDerivedCompUnit F G := by
    ext K
    simp
  exact h ▸ isRightDerivedFunctor_totalRightDerived_comp F G

end DCAG.Cohomology.SiteCohomologyPresheaf

end
