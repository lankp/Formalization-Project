/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/TotalQuotientFraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Functions as meromorphic functions

## Main results

* `DCAG.SheafifyMono.injective_toTotalQuotientSheaf_app`: a sheaf of commutative rings maps
  injectively to its sheaf of meromorphic functions.

## References

* [Stacks Project, Tag 01X2](https://stacks.math.columbia.edu/tag/01X2)
* [Stacks Project, Tag 02OW](https://stacks.math.columbia.edu/tag/02OW)
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.SheafifyMono

open AlgebraicGeometry

variable {X : TopCat.{u}} (O : TopCat.Sheaf CommRingCat.{u} X)

/-- The canonical map from `O` to its sheaf of total quotient rings is injective on sections over
every open set. -/
theorem injective_toTotalQuotientSheaf_app (U : Opens X) :
    Function.Injective (((toTotalQuotientSheaf O).hom.app (op U)).hom) := by
  have hstalk : ∀ x : X, Function.Injective (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
      (toTotalQuotientSheaf O).hom).hom) := by
    intro x
    have h₁ : Function.Injective (((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        O.presheaf.toTotalQuotientPresheaf).hom) := by
      apply TopCat.Presheaf.stalkFunctor_map_injective_of_app_injective
      intro V
      have hm : Mono ((O.presheaf.toTotalQuotientPresheaf).app (op V)) :=
        (NatTrans.mono_iff_mono_app O.presheaf.toTotalQuotientPresheaf).mp
          (inferInstance : Mono O.presheaf.toTotalQuotientPresheaf) (op V)
      exact ConcreteCategory.injective_of_mono_of_preservesPullback _
    have h₂ : IsIso ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
          O.presheaf.totalQuotientPresheaf)) :=
      TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso x CommRingCat _
    have hfac : (TopCat.Presheaf.stalkFunctor CommRingCat x).map (toTotalQuotientSheaf O).hom =
        (TopCat.Presheaf.stalkFunctor CommRingCat x).map O.presheaf.toTotalQuotientPresheaf ≫
          (TopCat.Presheaf.stalkFunctor CommRingCat x).map
            (CategoryTheory.toSheafify (Opens.grothendieckTopology X)
              O.presheaf.totalQuotientPresheaf) :=
      (TopCat.Presheaf.stalkFunctor CommRingCat x).map_comp _ _
    have h₁m : Mono ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        O.presheaf.toTotalQuotientPresheaf) := ConcreteCategory.mono_of_injective _ h₁
    rw [hfac]
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp (mono_comp _ _)
  exact (TopCat.Presheaf.app_injective_iff_stalkFunctor_map_injective
    (toTotalQuotientSheaf O).hom).mp hstalk U

end DCAG.SheafifyMono
