/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.WeakApproximability.Basic
public import FourierMukai.Tags.Attribute

/-!
# Definition 4.5: lifts through an object property

This file formalizes Definition 4.5 of Lank--Pauwels, *Gluing weak
approximability along recollements*, and transports a lift along an isomorphism of `E'`.

The functor written `iStar` below is arbitrary.  Instantiating it by the `iStar` field of
`FourierMukai.WeakApproximability.Recollement` gives the definition in [LP26]; no property of the
functor is needed for this definition or its API.  The commuting triangle is rendered by the
equation `iStar.map q = θ.hom ≫ f'`, where `θ : iStar.obj E ≅ E'`.

The structure `PLift` is defined in `FourierMukai/WeakApproximability/Defs.lean`.

## Main definitions

* `FourierMukai.WeakApproximability.PLift.transportDomain`: the lift of `e.inv ≫ f'` given by a lift
  of `f'` and an isomorphism `e : E' ≅ E''`.

## Main results

* `FourierMukai.WeakApproximability.PLift.θ_inv_comp_map_q`: The commuting condition with the
  isomorphism on the other side.

## References

* [LP26, Definition 4.5]
-/

@[expose] public section

namespace FourierMukai.WeakApproximability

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
end FourierMukai.WeakApproximability
