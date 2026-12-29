/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Meromorphic/TotalQuotientFraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.Sheafify
public import SchemeTheory.Divisors.Meromorphic.TotalQuotient

/-!
# Fractions in the sheaf of total quotient rings

Let `O` be a sheaf of commutative rings on a topological space. Its sheaf of total quotient
rings `K` is the sheafification of the presheaf which localizes the sections over an open set
at those sections whose germs are everywhere nonzerodivisors. Three consequences of that
description are proved here, for an arbitrary space: such a section becomes a unit of `K`,
every section of `K` is locally a fraction of sections of `O` with such a denominator, and
`O` embeds in `K` on the sections over every open set.

## Main results

* `DCAG.SheafifyMono.injective_toTotalQuotientSheaf_app`: the canonical map from the
  structure sheaf to the sheaf of total quotient rings is injective on sections over every open
  set.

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

/-- **A sheaf of rings embeds in its sheaf of total quotient rings, on sections.** The canonical
map from `O` to its sheaf of total quotient rings is injective on sections over every open set. -/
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
              O.presheaf.totalQuotientPresheaf) := by
      rw [← Functor.map_comp]
      rfl
    have h₁m : Mono ((TopCat.Presheaf.stalkFunctor CommRingCat x).map
        O.presheaf.toTotalQuotientPresheaf) := ConcreteCategory.mono_of_injective _ h₁
    rw [hfac]
    exact (ConcreteCategory.mono_iff_injective_of_preservesPullback _).mp (mono_comp _ _)
  exact (TopCat.Presheaf.app_injective_iff_stalkFunctor_map_injective
    (toTotalQuotientSheaf O).hom).mp hstalk U

end DCAG.SheafifyMono
