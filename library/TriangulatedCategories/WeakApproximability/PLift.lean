/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.Tags.Attribute
public import TriangulatedCategories.WeakApproximability.Basic

/-!
# Lifts through an object property

Let `iStar : D ⥤ DZ` be a functor and `P` a class of objects of `D`.  A *`P`-lift* of a morphism
`f' : E' ⟶ iStar.obj Y` is a morphism `q : E ⟶ Y` with `E ∈ P` together with an isomorphism
`θ : iStar.obj E ≅ E'` such that `iStar.map q = θ.hom ≫ f'` ([LP26, Definition 4.5]).  In the
application `iStar` is the functor `i^*` of a recollement; no property of it is needed here.

The structure `PLift` is defined in `library/TriangulatedCategories/WeakApproximability/Defs.lean`.

## Main definitions

* `DCAG.WeakApproximability.PLift.transportDomain`: the lift of `e.inv ≫ f'` given by a lift
  of `f'` and an isomorphism `e : E' ≅ E''`.

## Main results

* `DCAG.WeakApproximability.PLift.θ_inv_comp_map_q`: The commuting condition with the
  isomorphism on the other side.

## References

* [LP26, Definition 4.5]
-/

@[expose] public section

namespace DCAG.WeakApproximability

open CategoryTheory

universe vZ uZ vD uD

variable {DZ : Type uZ} {D : Type uD}
  [Category.{vZ} DZ] [Category.{vD} D]

namespace PLift

variable {iStar : D ⥤ DZ} {P : ObjectProperty D}
  {E' : DZ} {Y : D} {f' : E' ⟶ iStar.obj Y}

/-- The commuting condition with the isomorphism on the other side. -/
lemma θ_inv_comp_map_q (ℓ : PLift iStar P f') :
    ℓ.θ.inv ≫ iStar.map ℓ.q = f' := by
  simp only [ℓ.comm, Iso.inv_hom_id_assoc]

/-- Transport a lift along an isomorphism `e : E' ≅ E''`.  The new morphism
is `e.inv ≫ f'`. -/
def transportDomain {E'' : DZ} (ℓ : PLift iStar P f') (e : E' ≅ E'') :
    PLift iStar P (e.inv ≫ f') where
  source := ℓ.source
  q := ℓ.q
  θ := ℓ.θ ≪≫ e
  source_mem := ℓ.source_mem
  comm := by
    dsimp
    rw [ℓ.comm]
    simp only [Category.assoc, Iso.hom_inv_id_assoc]

end PLift
end DCAG.WeakApproximability
