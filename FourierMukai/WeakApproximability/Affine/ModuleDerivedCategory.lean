/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
import FourierMukai.CategoricalPreliminaries.CompactObjects
import FourierMukai.CategoricalPreliminaries.StacksBridges
import FourierMukai.Scheme.Affine
import FourierMukai.Scheme.PerfectRing
import FourierMukai.WeakApproximability.CompactVanishing
import StacksFrontier.Algebra.Homology.DerivedCategory.ProjectiveCorepresents
import StacksFrontier.Homology.DerivedCategory.GrothendieckModel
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
* `RelativeWeakApprox.Affine.isCompactAb_ringObject`: `A[0]` is compact in Mathlib's standard
  model of `D(A)`, whose morphisms lie in `Type (u + 1)`.

## Implementation notes

The statements hold at every model of `D(ModuleCat.{u} A)`, as in AxiomMath: the zero detection
and the aisle bounds at a model with morphisms in any universe, the compactness statements at a
model with morphisms in `Type u` (`[HasDerivedCategory.{u} (ModuleCat.{u} A)]`).  The compactness
`IsCompactAb` and the condition `HasCoproducts.{u}` of [GL26, Lemma 2.5] index the coproducts by
the morphism universe, which is `Type u` for the coproducts that `D(A)` has; on Mathlib's standard
model, whose morphisms lie in `Type (u + 1)`, they would ask for coproducts indexed by
`Type (u + 1)`.  AxiomMath's locally small model `ModuleCat.hasDerivedCategory`
([Stacks, Tag 079Q]) is such a model.

On the standard model, compactness asks `Hom(A[0], -)` to preserve every coproduct indexed by
`Type (u + 1)` that exists.  The standard model is locally `u`-small, so such a coproduct has a
`u`-small set of nonzero summands and is a retract of a coproduct indexed by `Type u`
(`RelativeFM.small_nonzeroSupport`, `RelativeFM.factorsFinitelyOfSize_enlarge`); the compactness
of `A[0]` at AxiomMath's locally small model is transported along the comparison equivalence
`Stacks.Injectives.grothendieckModelEquiv` (StacksFrontier) and then enlarged
(`ringObjectEquivIso`, `factorsFinitelyOfSize_ringObject`, `isCompactAb_ringObject`).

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

section StandardModel

open RelativeFM

/-- The regular module of the standard model is carried to the regular module of AxiomMath's
locally small model `ModuleCat.hasDerivedCategory` by the comparison equivalence
`Stacks.Injectives.grothendieckModelEquiv`, which is the identity on objects. -/
noncomputable def ringObjectEquivIso (A : Type u) [CommRing A] :
    (Stacks.Injectives.grothendieckModelEquiv.{u} (ModuleCat.{u} A)).functor.obj (ringObject A) ≅
      @Functor.obj _ _ _ _ (@DerivedCategory.singleFunctor _ _ _ ModuleCat.hasDerivedCategory 0)
        (ModuleCat.of A A) :=
  (Stacks.Injectives.grothendieckModelEquiv.{u} (ModuleCat.{u} A)).functor.mapIso
      ((@DerivedCategory.singleFunctorIsoCompQ _ _ _
        (HasDerivedCategory.standard _) 0).app (ModuleCat.of A A)) ≪≫
    ((@DerivedCategory.singleFunctorIsoCompQ _ _ _ ModuleCat.hasDerivedCategory 0).app
      (ModuleCat.of A A)).symm

/-- `Hom(A, -)` on the standard model factors finitely through every
`Type u`-indexed coproduct. -/
theorem factorsFinitelyOfSize_ringObject (A : Type u) [CommRing A] :
    FactorsFinitelyOfSize.{u} (ringObject A) := by
  have hs : FactorsFinitelyOfSize.{u}
      (@Functor.obj _ _ _ _ (@DerivedCategory.singleFunctor _ _ _ ModuleCat.hasDerivedCategory 0)
        (ModuleCat.of A A)) := by
    let := ModuleCat.hasDerivedCategory (R := A)
    have := Affine.isCompactAb_singleFunctor_regularModule A
    exact factorsFinitelyOfSize_of_isCompactAb _
  have : (Stacks.Injectives.grothendieckModelEquiv.{u} (ModuleCat.{u} A)).functor.Additive :=
    Functor.additive_of_preserves_binary_products _
  exact factorsFinitelyOfSize_of_equivalence _ (ringObject A) _ (ringObjectEquivIso A) hs

attribute [local instance] HasDerivedCategory.standard in
/-- **Regular-module compactness in the standard model.**  `A[0]` is `IsCompactAb` in
`AffineD A = D(A-Mod)` with its standard localization (Hom universe `u+1`), i.e. `Hom(A[0], -)`
preserves every `Type (u+1)`-indexed coproduct that exists: it does so for `Type u`-indexed
coproducts on AxiomMath's locally small model (`Affine.isCompactAb_singleFunctor_regularModule`),
the comparison equivalence `Stacks.Injectives.grothendieckModelEquiv` transports this to the
standard model, and `factorsFinitelyOfSize_enlarge` passes to `Type (u+1)`. -/
theorem isCompactAb_ringObject (A : Type u) [CommRing A] :
    IsCompactAb (ringObject A) := by
  have : LocallySmall.{u} (AffineD A) :=
    Stacks.Injectives.locallySmall_standardDerivedCategory (ModuleCat.{u} A)
  have : HasCoproducts.{u} (AffineD A) :=
    Stacks.SmallDerivedCategory.hasCoproducts_derivedCategory (ModuleCat.{u} A)
  exact isCompactAb_of_factorsFinitelyOfSize _
    (factorsFinitelyOfSize_enlarge _ (factorsFinitelyOfSize_ringObject A))

end StandardModel

end RelativeWeakApprox.Affine
