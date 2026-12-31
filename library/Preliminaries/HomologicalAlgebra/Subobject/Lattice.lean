/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Subobject/Lattice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice

/-!
# Images of subobjects under monomorphisms

## Main definitions

* `CategoryTheory.Subobject.mapObjIso`: the image of a subobject `X` under a monomorphism is
  isomorphic to `X`.
-/

@[expose] public section

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C]

/-- The image of the largest subobject of `B` under `B ⟶ X` is `B`. -/
lemma map_arrow_top {X : C} (B : Subobject X) : (map B.arrow).obj ⊤ = B := by
  rw [map_top, mk_arrow]

section Map

variable {Y A : C} (n : Y ⟶ A) [Mono n]

/-- The image of the subobject `X` under a monomorphism `n` is the subobject given by the
composition of `X ⟶ Y` and `n`. -/
lemma map_obj_eq_mk (X : Subobject Y) : (map n).obj X = mk (X.arrow ≫ n) :=
  (congrArg (map n).obj (mk_arrow X).symm).trans (map_mk X.arrow n)

/-- The image of a subobject `X` under a monomorphism is isomorphic to `X`. -/
noncomputable def mapObjIso (X : Subobject Y) : ((map n).obj X : C) ≅ (X : C) :=
  isoOfEq _ _ (map_obj_eq_mk n X) ≪≫ underlyingIso (X.arrow ≫ n)

/-- The isomorphism `mapObjIso n X` is compatible with the inclusions into `A`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_hom_arrow (X : Subobject Y) :
    (mapObjIso n X).hom ≫ X.arrow ≫ n = ((map n).obj X).arrow := by
  simp [mapObjIso, underlyingIso_hom_comp_eq_mk]

end Map

section Pullback

variable [HasPullbacks C] {Y E : C} (q : Y ⟶ E)

/-- For `X' ≤ Y'`, the morphisms from the preimages of `X'` and `Y'` under `q` to `X'` and `Y'`
are compatible with the inclusions. -/
@[reassoc]
lemma ofLE_pullback_comp_pullbackπ {X' Y' : Subobject E} (h : X' ≤ Y') :
    ofLE _ _ ((pullback q).monotone.imp h) ≫ pullbackπ q Y' = pullbackπ q X' ≫ ofLE X' Y' h := by
  rw [← cancel_mono Y'.arrow, Category.assoc, (isPullback q Y').w, ofLE_arrow_assoc,
    Category.assoc, ofLE_arrow, (isPullback q X').w]

end Pullback

end CategoryTheory.Subobject
