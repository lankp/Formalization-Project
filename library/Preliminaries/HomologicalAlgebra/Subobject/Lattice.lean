/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksCore/CategoryTheory/Subobject/Lattice.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subobject.Lattice
public import Preliminaries.HomologicalAlgebra.Subobject.Basic

/-! ## The lattice of subobjects. -/

@[expose] public section

namespace CategoryTheory.Subobject

open Limits

variable {C : Type*} [Category* C]

/-- Pushing the top subobject of `B` forward along `B ↪ X` recovers `B`. -/
lemma map_arrow_top {X : C} (B : Subobject X) : (map B.arrow).obj ⊤ = B := by
  rw [map_top, mk_arrow]

/-! ### Own lemmas: transport of subobjects along a monomorphism and along preimages

For a monomorphism `n : Y ⟶ A` and a subobject `X` of `Y`, `n(X)` is represented by
`X.arrow ≫ n` (`map_obj_eq_mk`), so its underlying object is that of `X` (`mapObjIso`,
compatible with the inclusions: `mapObjIso_hom_arrow`, `mapObjIso_inv_arrow`, and
`mapObjIso_hom_comp_arrow` for `n = B.arrow`, where `n(X) ≤ B`: `map_arrow_obj_le`); the
restrictions of a morphism `q` to preimages are compatible with the inclusions
(`ofLE_pullback_comp_pullbackπ`). Used for the towers of Stacks 011N
(`Preliminaries.HomologicalAlgebra.Homology.SpectralSequence.Tower`). -/

section Map

variable {Y A : C} (n : Y ⟶ A) [Mono n]

/-- Pushing a subobject `X` of `Y` forward along a monomorphism `n : Y ⟶ A` gives the subobject
of `A` represented by `X.arrow ≫ n`. -/
lemma map_obj_eq_mk (X : Subobject Y) : (map n).obj X = mk (X.arrow ≫ n) :=
  (congrArg (map n).obj (mk_arrow X).symm).trans (map_mk X.arrow n)

/-- The underlying object of `n(X)` is that of `X`, for a monomorphism `n`. -/
noncomputable def mapObjIso (X : Subobject Y) : ((map n).obj X : C) ≅ (X : C) :=
  isoOfEq _ _ (map_obj_eq_mk n X) ≪≫ underlyingIso (X.arrow ≫ n)

/-- The identification `n(X) ≅ X` is compatible with the inclusions into `A`. -/
@[reassoc (attr := simp)]
lemma mapObjIso_hom_arrow (X : Subobject Y) :
    (mapObjIso n X).hom ≫ X.arrow ≫ n = ((map n).obj X).arrow := by
  simp [mapObjIso, underlyingIso_hom_comp_eq_mk]

end Map

section Pullback

variable [HasPullbacks C] {Y E : C} (q : Y ⟶ E)

/-- The restrictions of `q` to the preimages of `X' ≤ Y'` are compatible with the inclusions. -/
@[reassoc]
lemma ofLE_pullback_comp_pullbackπ {X' Y' : Subobject E} (h : X' ≤ Y') :
    ofLE _ _ ((pullback q).monotone.imp h) ≫ pullbackπ q Y' = pullbackπ q X' ≫ ofLE X' Y' h := by
  rw [← cancel_mono Y'.arrow, Category.assoc, (isPullback q Y').w, ofLE_arrow_assoc,
    Category.assoc, ofLE_arrow, (isPullback q X').w]

end Pullback

end CategoryTheory.Subobject
