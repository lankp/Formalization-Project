/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.StacksBridges
import FourierMukai.WeakApproximability.CompactVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.Homology.DerivedCategory.LocallySmall
import StacksFrontier.Homology.Perfect.Characterizing
import StacksFrontier.Homology.Perfect.CompactObjectAnyModel

/-!
# The regular module in the derived category of a ring

For a commutative ring `A`, the regular module `A` placed in degree zero is an object of `D(A)`
in the aisle `D^{≤ 0}` of the standard `t`-structure, with no nonzero map into `D^{≤ -1}` and no
positive self-extensions; it is compact and detects zero through its shifts, and the compact
objects of `D(A)` are the perfect complexes.

## Main results

* `RelativeWeakApprox.Affine.isPaperGenerator_singleFunctor_regularModule`: `A[0]` detects zero
  through its shifts.
* `RelativeWeakApprox.Affine.isCompactAb_singleFunctor_regularModule`: `A[0]` is compact.
* `RelativeWeakApprox.Affine.isCompactAb_iff_isPerfect`: the compact objects of `D(A)` are the
  perfect complexes ([Stacks, Tag 07LT]).

## Implementation notes

The statements hold at every model of `D(ModuleCat.{u} A)`, as in AxiomMath: the zero detection
and the aisle bounds at a model with morphisms in any universe, the compactness statements at a
model with morphisms in `Type u` (`[HasDerivedCategory.{u} (ModuleCat.{u} A)]`).  The compactness
`IsCompactAb` and the condition `HasCoproducts.{u}` of [GL26, Lemma 2.5] index the coproducts by
the morphism universe, which is `Type u` for the coproducts that `D(A)` has; on Mathlib's standard
model, whose morphisms lie in `Type (u + 1)`, they would ask for coproducts indexed by
`Type (u + 1)`.  AxiomMath's locally small model `ModuleCat.hasDerivedCategory`
([Stacks, Tag 079Q]) is such a model.

## References

* [GL26]
* [Stacks Project, Tags 079Q, 07LT](https://stacks.math.columbia.edu/tag/079Q)
-/

namespace RelativeWeakApprox.Affine

open CategoryTheory Limits Pretriangulated

universe w u

variable (A : Type u) [CommRing A]

section AnyModel

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The regular module `A` in degree zero detects zero in `D(A)` through its shifts: it is a
projective separator of `A`-modules (AxiomMath's
`StacksDraft.Perfect.isWeakTriangulatedGenerator_regularModule`). -/
theorem isPaperGenerator_singleFunctor_regularModule :
    IsPaperGenerator
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  (RelativeFM.Spaces.Stacks.isWeakTriangulatedGenerator_singleton_iff _).1
    StacksDraft.Perfect.isWeakTriangulatedGenerator_regularModule

/-- The regular module `A` in degree zero lies in the aisle `D^{≤ 0}` of the standard
`t`-structure of `D(A)`. -/
theorem singleFunctor_regularModule_mem_le_zero :
    DerivedCategory.TStructure.t.le 0
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  rw [DerivedCategory.TStructure.t.le_iff_isLE]
  infer_instance

/-- Every map from the regular module `A` in degree zero to an object of `D^{≤ -1}` vanishes,
since `A` is projective (AxiomMath's
`DerivedCategory.from_singleFunctor_obj_eq_zero_of_isLE_of_projective`). -/
theorem singleFunctor_regularModule_hom_eq_zero {Y : DerivedCategory (ModuleCat.{u} A)}
    (hY : DerivedCategory.TStructure.t.le (-1) Y)
    (f : (DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A) ⟶ Y) :
    f = 0 :=
  have : Y.IsLE (-1) := (DerivedCategory.TStructure.t.le_iff_isLE Y (-1)).1 hY
  DerivedCategory.from_singleFunctor_obj_eq_zero_of_isLE_of_projective (q := 0) (n := -1)
    (by lia) Y f

/-- The positive self-extensions of the regular module `A` in degree zero vanish: `A[n]` lies in
`D^{≤ -n}` for `n ≥ 1`. -/
theorem eventuallyHomZero_singleFunctor_regularModule :
    EventuallyHomZero
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A))
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) := by
  refine ⟨1, fun n hn f => singleFunctor_regularModule_hom_eq_zero A ?_ f⟩
  exact DerivedCategory.TStructure.t.le_monotone (by lia) _
    (DerivedCategory.TStructure.t.le_shift 0 n (-n) (by lia) _
      (singleFunctor_regularModule_mem_le_zero A))

end AnyModel

section LocallySmall

variable [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- `D(A)` has coproducts indexed by `Type u` ([Stacks, Tag 07D9]). -/
instance hasCoproducts_derivedCategory :
    HasCoproducts.{u} (DerivedCategory (ModuleCat.{u} A)) :=
  Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory _

/-- The regular module `A` in degree zero is a compact object of `D(A)`: AxiomMath's
`StacksDraft.Perfect.isCompactObject_derived_single` for the compact projective module `A`
([Stacks, Tag 07LT]). -/
theorem isCompactAb_singleFunctor_regularModule :
    IsCompactAb ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  have : IsCompactObject.{u} (ModuleCat.of A A) := StacksDraft.Perfect.isCompactObject_regularModule
  RelativeFM.Spaces.Stacks.isCompactAb_of_isCompactObject
    (StacksDraft.Perfect.isCompactObject_derived_single _ 0)

/-- **Stacks 07LT**: an object of `D(A)` is compact if and only if it is perfect (AxiomMath's
`StacksDraft.Perfect.AnyModel.isPerfect_iff_isCompactObject_max`). -/
theorem isCompactAb_iff_isPerfect (X : DerivedCategory (ModuleCat.{u} A)) :
    IsCompactAb X ↔ StacksDraft.Perfect.IsPerfect X :=
  (RelativeFM.Spaces.Stacks.isCompactObject_iff_isCompactAb X).symm.trans
    (StacksDraft.Perfect.AnyModel.isPerfect_iff_isCompactObject_max.{u, u} X).symm

end LocallySmall

end RelativeWeakApprox.Affine
