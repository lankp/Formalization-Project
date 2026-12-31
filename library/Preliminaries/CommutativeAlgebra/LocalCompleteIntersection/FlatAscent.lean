/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCompleteIntersection/FlatAscent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Preliminaries.CommutativeAlgebra.Sequence.BaseChange
public import Preliminaries.MoreOnAlgebra.FormalFibres.QuotientCompletion
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.Tags.EgaSgaAttribute

/-!
# Local complete intersections along flat maps

Let `R → S` be a flat map of Noetherian rings. If `R` and the fibres are local complete
intersections, then so is `S`. This applies to syntomic algebras, and to finitely generated
extensions of the base field.

## Main results

* `LocalCompleteIntersection.isCompleteIntersectionRing_of_isRegularLocalRing`,
  `LocalCompleteIntersection.isLocalCompleteIntersectionRing_of_isRegularRing`: regular rings are
  local complete intersections.

## References

* [Stacks Project, Tag 09Q7](https://stacks.math.columbia.edu/tag/09Q7)
* [Stacks Project, Tag 0339](https://stacks.math.columbia.edu/tag/0339)
* [Stacks Project, Tag 0AGX](https://stacks.math.columbia.edu/tag/0AGX)
* [Stacks Project, Tag 00SW](https://stacks.math.columbia.edu/tag/00SW)
* [Stacks Project, Tag 07BV](https://stacks.math.columbia.edu/tag/07BV)
-/

@[expose] public section

open IsLocalRing RingTheory.Sequence

open scoped TensorProduct

universe u

namespace LocalCompleteIntersection

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- A regular local ring is a complete intersection. -/
@[ega "IV 19.3.1"]
theorem isCompleteIntersectionRing_of_isRegularLocalRing (A : Type u) [CommRing A]
    [IsRegularLocalRing A] : IsCompleteIntersectionRing A := by
  let C := AdicCompletion (maximalIdeal A) A
  let : IsRegularLocalRing C :=
    isRegularLocalRing_iff_adicCompletion_maximalIdeal.mp inferInstance
  refine ⟨C, inferInstance, inferInstance, RingHom.id C, Function.surjective_id,
    isLocalHom_id C, [], IsRegular.nil C C, ?_⟩
  simp only [Ideal.ofList_nil]
  exact ((RingHom.injective_iff_ker_eq_bot (RingHom.id C)).mp fun _ _ h ↦ h).symm

/-- A regular ring is a local complete intersection. -/
@[ega "IV 19.3.1" "more general"]
theorem isLocalCompleteIntersectionRing_of_isRegularRing (A : Type u) [CommRing A]
    [IsRegularRing A] : IsLocalCompleteIntersectionRing A := by
  intro p hp
  exact isCompleteIntersectionRing_of_isRegularLocalRing (Localization.AtPrime p)

end LocalCompleteIntersection
