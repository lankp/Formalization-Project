/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage

/-!
# The restriction of a morphism to the preimage of a subfunctor

## Main results

* `CategoryTheory.Subfunctor.isIso_fromPreimage_comp`: the restriction to the preimage of a
  subfunctor stays an isomorphism after composition with an isomorphism.
-/

public section

universe u

open CategoryTheory

namespace CategoryTheory.Subfunctor

/-- Let `T` be a subfunctor of `H` and `g : G ⟶ H` a morphism whose restriction `g⁻¹(T) ⟶ T` is an
isomorphism.  Then so is the restriction of `e ≫ g` for every isomorphism `e : F ⟶ G`. -/
theorem isIso_fromPreimage_comp {C : Type*} [Category* C] {F G H : C ⥤ Type u} (T : Subfunctor H)
    (e : F ⟶ G) [IsIso e] (g : G ⟶ H) [IsIso (T.fromPreimage g)] :
    IsIso (T.fromPreimage (e ≫ g)) := by
  have sq := Subfunctor.isPullback_preimage g T
  have sq' := Subfunctor.isPullback_preimage (e ≫ g) T
  let a := sq.lift (T.fromPreimage (e ≫ g)) ((T.preimage (e ≫ g)).ι ≫ e)
    (sq'.w.trans (Category.assoc _ _ _).symm)
  have h : a ≫ T.fromPreimage g = T.fromPreimage (e ≫ g) := sq.lift_fst _ _ _
  have : IsPullback a (T.preimage (e ≫ g)).ι (T.preimage g).ι e :=
    IsPullback.of_right (h ▸ sq') (sq.lift_snd _ _ _) sq
  have := this.isIso_fst_of_isIso
  exact h ▸ inferInstance

end CategoryTheory.Subfunctor
