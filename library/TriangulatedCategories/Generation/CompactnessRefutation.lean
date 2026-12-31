/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TriangulatedCategories.Generation.CompactGeneration
public import TriangulatedCategories.WeakApproximability.CompactThick

/-!
# The `Type`-valued compactness `DCAG.CategoricalPreliminaries.IsCompact` is never
satisfied

`DCAG.CategoricalPreliminaries.IsCompact.{w} X`
(`library/TriangulatedCategories/Generation/CompactObjects.lean`) asks that the `Type`-valued
functor
`Hom(X, -)` preserve coproducts indexed by `Type w`.  A coproduct in `Type` is a disjoint union, so
in any category with zero morphisms and a zero object this fails for every `X`: the coproduct
`0 ⨿ 0 ≅ 0` indexed by `ULift Bool` would have to be sent to a two-element set, but `Hom(X, 0)` is a
singleton (`not_isCompact_of_hasZeroObject`).

## The notion of compactness in this library

A statement with `IsCompact` among its hypotheses holds vacuously.

* Compactness is the additive notion `DCAG.WeakApproximability.IsCompactAb` (the
  `AddCommGrpCat`-valued `Hom(X, -)` preserves `Type v`-small coproducts); `IsCompact` is
  kept only as the refuted notion;
* `CategoricalPreliminaries.isZeroDetecting_iff_localizingClosure_eq_top_of_isCompactAb` and
  `CategoricalPreliminaries.singlyCompactlyGenerated_iff`
  (`library/TriangulatedCategories/Generation/ClassicalGenerators.lean`), on compact generators, and
  `CategoricalPreliminaries.isEquivalence_iff_compactRestriction_isEquivalence`
  (`library/TriangulatedCategories/Generation/CompactObjects.lean`), on equivalences, use it.

## Non-vacuity of the hypotheses

* For a commutative ring `A`, the regular module `A[0]` is compact and detects zero in `D(A)`,
  so it singly compactly generates `D(A)`
  (`DCAG.Examples.singlyCompactlyGenerated_singleFunctor_regularModule`,
  `library/DerivedCategoriesInGeometry/Scheme/WeakApproximability/ModuleWeakApproximability.lean`).
-/

public section

namespace DCAG.CategoricalPreliminaries

open CategoryTheory Limits

universe w v u

/-- In any category with zero morphisms and a zero object, no object is
`DCAG.CategoricalPreliminaries.IsCompact.{w}`: the `Type`-valued `Hom(X, -)` cannot send the
coproduct `0 ⨿ 0 ≅ 0` (indexed by `ULift Bool`) to a two-element disjoint union. -/
theorem not_isCompact_of_hasZeroObject {C : Type u} [Category.{v} C] [HasZeroMorphisms C]
    [HasZeroObject C] (X : C) : ¬ IsCompact.{w} X := by
  open ZeroObject in
  intro h
  let J : Type w := ULift.{w} Bool
  let K : Discrete J ⥤ C := Discrete.functor (fun _ ↦ (0 : C))
  have hK := isCompact_iff.1 h J K
  let c : Cocone K := ⟨0, Discrete.natTrans (fun _ ↦ 0)⟩
  have hc : IsColimit c := by
    refine ⟨fun s ↦ 0, fun s j ↦ ?_, fun s m _ ↦ ?_⟩
    · exact (isZero_zero C).eq_of_src _ _
    · exact (isZero_zero C).eq_of_src _ _
  have hc' := isColimitOfPreserves (coyoneda.obj (Opposite.op X)) hc
  -- map the image cocone to `ULift Bool`, sending the `j`-th summand to `j`
  let s : Cocone (K ⋙ coyoneda.obj (Opposite.op X)) :=
    ⟨ULift.{v} Bool, Discrete.natTrans (fun j ↦ TypeCat.ofHom (fun _ ↦ ULift.up j.as.down))⟩
  have hfac := fun j : Discrete J ↦ ConcreteCategory.congr_hom (hc'.fac s j) (0 : X ⟶ K.obj j)
  have h0 := hfac ⟨ULift.up false⟩
  have h1 := hfac ⟨ULift.up true⟩
  simp only [Functor.comp_obj, Functor.flip_obj_obj, yoneda_obj_obj, Functor.const_obj_obj,
    Functor.mapCocone_pt, Functor.mapCocone_ι_app, Discrete.natTrans_app, Functor.flip_obj_map,
    yoneda_map_app, comp_zero, comp_apply, TypeCat.hom_ofHom, TypeCat.Fun.coe_mk, s, c] at h0 h1
  exact Bool.false_ne_true (congrArg ULift.down (h0.symm.trans h1))

end DCAG.CategoricalPreliminaries
