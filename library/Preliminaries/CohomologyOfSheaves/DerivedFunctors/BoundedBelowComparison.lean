/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/SupportClosedSubset/
AugmentationInvertedByDerivedFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Preliminaries.DerivedCategories.DerivedCategory.KInjective.Locality

/-!
# Right derived functors on bounded below objects

A right derived functor on the unbounded derived category is computed by K-injective complexes.  On
bounded below objects it agrees with the right derived functor on the bounded below derived
category.

## Main results

* `CategoryTheory.Functor.isIso_app_quotient_obj_of_isKInjective`: K-injective complexes compute a
  right derived functor.
* `CategoryTheory.Functor.nonempty_obj_iso_rightDerivedFunctorPlus`: the two right derived functors
  agree on bounded below objects.

## References

* [Stacks Project, Tag 070K](https://stacks.math.columbia.edu/tag/070K)
-/

public section

open CategoryTheory

namespace CategoryTheory.Functor

variable {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
  [HasDerivedCategory A] [HasDerivedCategory B]

/-- The unit of a right derived functor is an isomorphism at every K-injective complex. -/
theorem isIso_app_quotient_obj_of_isKInjective (F : A ⥤ B) [F.Additive]
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    [R.IsRightDerivedFunctor β (HomotopyCategory.quasiIso A (ComplexShape.up ℤ))]
    (hres : ∀ K : CochainComplex A ℤ, ∃ (J : CochainComplex A ℤ) (q : K ⟶ J),
      J.IsKInjective ∧ QuasiIso q)
    (I : CochainComplex A ℤ) (hI : I.IsKInjective) :
    IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective
    (F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh) hres).2
      (DerivedCategory.Qh (C := A)) R β I hI

/-- On a bounded below object, a right derived functor on the unbounded derived category agrees with
the right derived functor on the bounded below derived category. -/
theorem nonempty_obj_iso_rightDerivedFunctorPlus
    [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
    (R : DerivedCategory A ⥤ DerivedCategory B)
    (β : F.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh ⟶
      DerivedCategory.Qh ⋙ R)
    (hcomp : ∀ I : CochainComplex A ℤ, I.IsKInjective →
      IsIso (β.app ((HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I)))
    (E : DerivedCategory.Plus A) (a : ℤ) (hE : E.obj.IsGE a) :
    Nonempty (R.obj E.obj ≅ (F.rightDerivedFunctorPlus.obj E).obj) := by
  obtain ⟨K, _, ⟨e⟩⟩ := E.obj.exists_iso_Q_obj_of_isGE a
  obtain ⟨I, f, hf, hI, hIa⟩ :=
    CochainComplex.Plus.modelCategoryQuillen.exists_quasiIso_injective K a
  let J : HomotopyCategory.Plus A :=
    ⟨(HomotopyCategory.quotient A (ComplexShape.up ℤ)).obj I,
      (HomotopyCategory.plus_quotient_obj_iff I).2 ((CochainComplex.plus_iff A I).2 ⟨a, hIa⟩)⟩
  have : ∀ n : ℤ, Injective (J.obj.as.X n) := hI
  have hc := hcomp I (CochainComplex.isKInjective_of_injective I a)
  let eI : DerivedCategory.Qh.obj J.obj ≅ E.obj :=
    (DerivedCategory.quotientCompQhIso A).app I ≪≫
      (asIso (DerivedCategory.Q.map f)).symm ≪≫ e.symm
  let eP : DerivedCategory.Plus.Qh.obj J ≅ E := DerivedCategory.Plus.ι.preimageIso eI
  exact ⟨R.mapIso eI.symm ≪≫ (asIso (β.app J.obj)).symm ≪≫
    DerivedCategory.Plus.ι.mapIso (asIso (F.rightDerivedFunctorPlusUnith.app J)) ≪≫
    DerivedCategory.Plus.ι.mapIso (F.rightDerivedFunctorPlus.mapIso eP)⟩

end CategoryTheory.Functor

end
