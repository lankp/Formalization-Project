/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Homology/DerivedCategory/DerivedFunctorSingleRightDerived.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.AdjointAndProducts
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.InverseLimit
public import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# The cohomology of a right derived functor at an object placed in one degree

Let `w : A ⥤ B` be an additive functor of abelian categories, `A` with enough injectives, and `Rw` a
right derived functor of `w` on `D(A)`.  If K-injective resolutions exist in `A`, then
`Hⁿ(Rw(X[0])) ≅ Rⁿw(X)`, naturally in `X`, where `Rⁿw` is Mathlib's
`CategoryTheory.Functor.rightDerived`.

## Main definitions

* `DCAG.DerivedFunctor.singleCompDerivedCompHomologyIsoRightDerived`: `Hⁿ(Rw(X[0])) ≅ Rⁿw(X)`.
* `DCAG.DerivedFunctor.singleShiftCompDerivedCompHomologyIsoRightDerived`: `Hᵐ(Rw(X[a])) ≅ Rⁿw(X)`
  for `m - a = n`.

## References

* [Stacks Project, Tag 015A](https://stacks.math.columbia.edu/tag/015A)
* [Stacks Project, Tag 05TD](https://stacks.math.columbia.edu/tag/05TD)
* [Stacks Project, Tag 0EZA](https://stacks.math.columbia.edu/tag/0EZA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.DerivedFunctor

universe wA vA uA wB vB uB

variable {A : Type uA} [Category.{vA} A] [Abelian A] [EnoughInjectives A]
  [HasDerivedCategory.{wA} A]
  {B : Type uB} [Category.{vB} B] [Abelian B] [HasDerivedCategory.{wB} B]

/-- In the derived category, `X[0]` is the chosen injective resolution of `X`. -/
def singleIsoResCompQh :
    DerivedCategory.singleFunctor A 0 ≅
      DCAG.DerivedIndexing.resH ⋙ DerivedCategory.Qh :=
  DerivedCategory.singleFunctorIsoCompQh A 0 ≪≫
    asIso (Functor.whiskerRight (DCAG.DerivedIndexing.resUnit (C := A)) DerivedCategory.Qh)

variable (w : A ⥤ B) [w.Additive]
  (Rw : DerivedCategory A ⥤ DerivedCategory B)
  (α : w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
    DerivedCategory.Qh ⋙ Rw)
  [Rw.IsRightDerivedFunctor α (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]

/-- The unit of `Rw` is invertible at the chosen injective resolution of an object. -/
lemma isIso_unit_app_resH_obj
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (X : A) :
    IsIso (α.app (DCAG.DerivedIndexing.resH.obj X)) := by
  have hK : ((injectiveResolution X).cochainComplex).IsKInjective :=
    CochainComplex.isKInjective_of_injective _ 0
  exact (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
      DerivedCategory.Qh Rw α _ hK

/-- The unit of `Rw` at the chosen injective resolutions, as an isomorphism of functors. -/
def resCompUnitIso
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) :
    DCAG.DerivedIndexing.resH ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh ≅
      DCAG.DerivedIndexing.resH ⋙ DerivedCategory.Qh ⋙ Rw :=
  have : ∀ X, IsIso ((Functor.whiskerLeft
      (DCAG.DerivedIndexing.resH (C := A)) α).app X) := fun X ↦
    isIso_unit_app_resH_obj w Rw α hres X
  have : IsIso (Functor.whiskerLeft (DCAG.DerivedIndexing.resH (C := A)) α) :=
    NatIso.isIso_of_isIso_app _
  asIso (Functor.whiskerLeft (DCAG.DerivedIndexing.resH (C := A)) α)

/-- The identity isomorphism between two groupings of the same composite of functors. -/
def resCompQhReassocIso (n : ℤ) :
    (DCAG.DerivedIndexing.resH (C := A) ⋙ DerivedCategory.Qh) ⋙
        (Rw ⋙ DerivedCategory.homologyFunctor B n) ≅
      (DCAG.DerivedIndexing.resH (C := A) ⋙ DerivedCategory.Qh ⋙ Rw) ⋙
        DerivedCategory.homologyFunctor B n :=
  Iso.refl _

/-- The identity isomorphism between two groupings of the same composite of functors. -/
def resCompMapQhHomologyIso (n : ℤ) :
    (DCAG.DerivedIndexing.resH (C := A) ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        DerivedCategory.Qh) ⋙ DerivedCategory.homologyFunctor B n ≅
      DCAG.DerivedIndexing.resH (C := A) ⋙ w.mapHomotopyCategory (ComplexShape.up ℤ) ⋙
        (DerivedCategory.Qh ⋙ DerivedCategory.homologyFunctor B n) :=
  Iso.refl _

/-- The isomorphism `Hⁿ(Rw(X[0])) ≅ Rⁿw(X)`, natural in `X`. -/
def singleCompDerivedCompHomologyIsoRightDerived
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (n : ℕ) :
    DerivedCategory.singleFunctor A 0 ⋙ Rw ⋙ DerivedCategory.homologyFunctor B (n : ℤ) ≅
      w.rightDerived n :=
  Functor.isoWhiskerRight (singleIsoResCompQh (A := A))
      (Rw ⋙ DerivedCategory.homologyFunctor B (n : ℤ)) ≪≫
    resCompQhReassocIso Rw (n : ℤ) ≪≫
    Functor.isoWhiskerRight (resCompUnitIso w Rw α hres).symm
      (DerivedCategory.homologyFunctor B (n : ℤ)) ≪≫
    resCompMapQhHomologyIso w (n : ℤ) ≪≫
    Functor.isoWhiskerLeft (DCAG.DerivedIndexing.resH (C := A) ⋙
        w.mapHomotopyCategory (ComplexShape.up ℤ))
      (DerivedCategory.homologyFunctorFactorsh B (n : ℤ)) ≪≫
    (DCAG.DerivedIndexing.rightDerivedIsoRes w n).symm

/-- The isomorphism `Hᵐ(Rw(X[a])) ≅ Rⁿw(X)` for `m - a = n`, natural in `X`. -/
def singleShiftCompDerivedCompHomologyIsoRightDerived [Rw.CommShift ℤ]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (I : CochainComplex A ℤ) (f : K ⟶ I),
      I.IsKInjective ∧ QuasiIso f) (a m : ℤ) (n : ℕ) (hn : m - a = n) :
    DerivedCategory.singleFunctor A a ⋙ Rw ⋙ DerivedCategory.homologyFunctor B m ≅
      w.rightDerived n :=
  Functor.isoWhiskerRight
        ((DerivedCategory.singleFunctors A).shiftIso (-a) a 0 (by lia)).symm
        (Rw ⋙ DerivedCategory.homologyFunctor B m) ≪≫
      Functor.isoWhiskerLeft (DerivedCategory.singleFunctor A 0)
        (Functor.isoWhiskerRight (Rw.commShiftIso (-a)) (DerivedCategory.homologyFunctor B m) ≪≫
          Functor.isoWhiskerLeft Rw
            ((DerivedCategory.homologyFunctor B 0).shiftIso (-a) m (n : ℤ) (by lia))) ≪≫
    singleCompDerivedCompHomologyIsoRightDerived w Rw α hres n

end DCAG.DerivedFunctor

end
