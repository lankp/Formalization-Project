/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.CompactObjects
public import Preliminaries.DerivedCategories.DerivedCategory.ProjectiveCorepresents
public import Preliminaries.DerivedCategories.Resolution.ProjectiveResolution.KProjective
public import Preliminaries.MoreOnAlgebra.DerivedCategory.GrothendieckModel
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import TriangulatedCategories.Generation.CompactObjects
public import TriangulatedCategories.StacksBridges
public import TriangulatedCategories.WeakApproximability.CompactVanishing

/-!
# The regular module in the derived category of a ring

For a commutative ring `A`, the regular module `A` placed in degree zero is an object of `D(A)`
in the aisle `D^{≤ 0}` of the standard `t`-structure, with no nonzero map into `D^{≤ -1}` and no
positive self-extensions; it is compact and detects zero through its shifts, and the compact
objects of `D(A)` are the perfect complexes.

## Main results

* `DCAG.WeakApproximability.Affine.isZeroDetecting_singleFunctor_regularModule`: `A[0]`
  detects zero through its shifts.
* `DCAG.WeakApproximability.Affine.exists_isLE_and_hom_eq_zero_of_isPerfect`: a perfect
  complex is bounded above and has no nonzero map to `D^{≤ -n}` for `n` large.
* `DCAG.WeakApproximability.Affine.isCompactAb_singleFunctor_regularModule`: `A[0]` is
  compact.
* `DCAG.WeakApproximability.Affine.isCompactAb_iff_isPerfect`: the compact objects of `D(A)`
  are the perfect complexes ([Stacks, Tag 07LT]).
* `DCAG.WeakApproximability.Affine.isCompactAb_of_isPerfect`: perfect complexes are compact
  in Mathlib's standard model of `D(A)`, whose morphisms lie in `Type (u + 1)`.

## Implementation notes

The statements hold at every model of `D(ModuleCat.{u} A)`, as in AxiomMath: the zero detection
and the aisle bounds at a model with morphisms in any universe, the compactness statements at a
model with morphisms in `Type u` (`[HasDerivedCategory.{u} (ModuleCat.{u} A)]`).  The compactness
`IsCompactAb` and the condition `HasCoproducts.{u}` of [GL26, Lemma 2.5] index the coproducts by
the morphism universe, which is `Type u` for the coproducts that `D(A)` has; on Mathlib's standard
model, whose morphisms lie in `Type (u + 1)`, they would ask for coproducts indexed by
`Type (u + 1)`.  AxiomMath's locally small model `ModuleCat.hasDerivedCategory`
([Stacks, Tag 079Q]) is such a model.

On the standard model, compactness asks `Hom(X, -)` to preserve every coproduct indexed by
`Type (u + 1)` that exists.  The standard model is locally `u`-small, so such a coproduct has a
`u`-small set of nonzero summands and is a retract of a coproduct indexed by `Type u`
(`DCAG.CategoricalPreliminaries.small_nonzeroSupport`,
`DCAG.CategoricalPreliminaries.factorsFinitelyOfSize_enlarge`).

## References

* [GL26]
* [Stacks Project, Tags 064D, 079Q, 07LT](https://stacks.math.columbia.edu/tag/079Q)
-/

@[expose] public section

namespace DCAG.WeakApproximability.Affine

open CategoryTheory Limits Pretriangulated

universe w u

variable (A : Type u) [CommRing A]

section AnyModel

variable [HasDerivedCategory.{w} (ModuleCat.{u} A)]

/-- The regular module `A` in degree zero detects zero in `D(A)` through its shifts: it is a
projective separator of `A`-modules (AxiomMath's
`DCAG.Perfect.isWeakTriangulatedGenerator_regularModule`). -/
theorem isZeroDetecting_singleFunctor_regularModule :
    IsZeroDetecting
      ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  (DCAG.CategoricalPreliminaries.isWeakTriangulatedGenerator_singleton_iff _).1
    DCAG.Perfect.isWeakTriangulatedGenerator_regularModule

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
  refine eventuallyHomZero_iff.mpr ⟨1, fun n hn f ↦ singleFunctor_regularModule_hom_eq_zero A ?_ f⟩
  exact DerivedCategory.TStructure.t.le_monotone (by lia) _
    (DerivedCategory.TStructure.t.le_shift 0 n (-n) (by lia) _
      (singleFunctor_regularModule_mem_le_zero A))

variable {A} in
/-- For a perfect complex `K` of `A`-modules there is an integer `n > 0` such that `K` is in
`D^{≤n}` and every map from `K` to an object of `D^{≤-n}` is zero: `K` is represented by a bounded
complex of projective modules, and AxiomMath's
`CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE` applies ([Stacks, Tag 064D]). -/
theorem exists_isLE_and_hom_eq_zero_of_isPerfect {K : DerivedCategory (ModuleCat.{u} A)}
    (hK : DCAG.Perfect.IsPerfect K) :
    ∃ n : ℤ, 0 < n ∧ K.IsLE n ∧
      ∀ Y : DerivedCategory (ModuleCat.{u} A), Y.IsLE (-n) → ∀ g : K ⟶ Y, g = 0 := by
  obtain ⟨P, a, b, hPa, hPb, -, hP, ⟨e⟩⟩ := hK
  have : P.IsKProjective := CochainComplex.isKProjective_of_projective P b
  refine ⟨max 1 (max b (1 - a)), by lia, ?_, fun Y hY g ↦ ?_⟩
  · have : P.IsStrictlyLE (max 1 (max b (1 - a))) := P.isStrictlyLE_of_le b _ (by lia)
    exact (DerivedCategory.TStructure.t.le_iff_isLE _ _).1
      ((DerivedCategory.TStructure.t.le _).prop_of_iso e.symm
        ((DerivedCategory.TStructure.t.le_iff_isLE _ _).2
          ((DerivedCategory.isLE_Q_obj_iff P _).2 inferInstance)))
  · let L := DerivedCategory.Q.objPreimage Y
    let e' : DerivedCategory.Q.obj L ≅ Y := DerivedCategory.Q.objObjPreimageIso Y
    have : L.IsLE (-max 1 (max b (1 - a))) := (DerivedCategory.isLE_Q_obj_iff L _).1
      ((DerivedCategory.TStructure.t.le_iff_isLE _ _).1
        ((DerivedCategory.TStructure.t.le _).prop_of_iso e'.symm
          ((DerivedCategory.TStructure.t.le_iff_isLE _ _).2 hY)))
    rw [← cancel_epi e.inv, ← cancel_mono e'.inv, comp_zero, zero_comp]
    exact (CochainComplex.IsKProjective.hom_eq_zero_of_isStrictlyGE_of_isLE P L a
      (-max 1 (max b (1 - a))) (by lia)).2 _

end AnyModel

section LocallySmall

variable [HasDerivedCategory.{u} (ModuleCat.{u} A)]

/-- `D(A)` has coproducts indexed by `Type u` ([Stacks, Tag 07D9]). -/
instance instHasCoproductsDerivedCategory :
    HasCoproducts.{u} (DerivedCategory (ModuleCat.{u} A)) :=
  DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory _

/-- The regular module `A` in degree zero is a compact object of `D(A)`: AxiomMath's
`DCAG.Perfect.isCompactObject_derived_single` for the compact projective module `A`
([Stacks, Tag 07LT]). -/
theorem isCompactAb_singleFunctor_regularModule :
    IsCompactAb.{u} ((DerivedCategory.singleFunctor (ModuleCat.{u} A) 0).obj (ModuleCat.of A A)) :=
  have : IsCompactObject.{u} (ModuleCat.of A A) := DCAG.Perfect.isCompactObject_regularModule
  DCAG.CategoricalPreliminaries.isCompactAb_of_isCompactObject
    (DCAG.Perfect.isCompactObject_derived_single _ 0)

/-- **Stacks 07LT**: an object of `D(A)` is compact if and only if it is perfect (AxiomMath's
`DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max`). -/
theorem isCompactAb_iff_isPerfect (X : DerivedCategory (ModuleCat.{u} A)) :
    IsCompactAb.{u} X ↔ DCAG.Perfect.IsPerfect X :=
  (DCAG.CategoricalPreliminaries.isCompactObject_iff_isCompactAb X).symm.trans
    (DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max.{u, u} X).symm

end LocallySmall

section StandardModel

attribute [local instance] HasDerivedCategory.standard in
/-- **Perfect complexes are compact in Mathlib's standard model of `D(A)`**, where compactness asks
`Hom(X, -)` to preserve every coproduct indexed by `Type (u + 1)` that exists.  It preserves those
indexed by `Type u` (AxiomMath's `DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max`,
[Stacks, Tag 07LT]), and the standard model is locally `u`-small
(`DCAG.CategoricalPreliminaries.factorsFinitelyOfSize_enlarge`). -/
theorem isCompactAb_of_isPerfect {A : Type u} [CommRing A] {X : DerivedCategory (ModuleCat.{u} A)}
    (hX : DCAG.Perfect.IsPerfect X) : IsCompactAb.{u + 1} X := by
  have : LocallySmall.{u} (DerivedCategory (ModuleCat.{u} A)) :=
    DCAG.Injectives.locallySmall_standardDerivedCategory (ModuleCat.{u} A)
  have : HasCoproducts.{u} (DerivedCategory (ModuleCat.{u} A)) :=
    DCAG.SmallDerivedCategory.hasCoproducts_derivedCategory (ModuleCat.{u} A)
  have : IsCompactObject.{u} X :=
    (DCAG.Perfect.AnyModel.isPerfect_iff_isCompactObject_max.{u, u} X).1 hX
  refine DCAG.CategoricalPreliminaries.isCompactAb_of_factorsFinitelyOfSize _
    (DCAG.CategoricalPreliminaries.factorsFinitelyOfSize_enlarge.{u} X
      (DCAG.CategoricalPreliminaries.factorsFinitelyOfSize_iff.mpr fun J E c hc q ↦ ?_))
  obtain ⟨s, a, rfl⟩ := DCAG.Perfect.exists_sum_cofan_of_isCompactObject X c.inj
    (hc.ofIsoColimit (Cofan.ext (Iso.refl _) fun j ↦ by simp)) q
  exact sum_mem fun j _ ↦ AddSubgroup.subset_closure
    (DCAG.CategoricalPreliminaries.mem_legMaps_iff.mpr ⟨j, a j, rfl⟩)

end StandardModel

end DCAG.WeakApproximability.Affine
