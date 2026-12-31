/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/PullbackRestrictTransport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Restrict

/-!
# Restriction to an open of the target as a base change

* `AlgebraicGeometry.prop_morphismRestrict_iff_pullback_snd`: a property of morphisms that respects
  isomorphisms holds for `f ∣_ U` if and only if it holds for `pullback.snd f U.ι`.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry

/-- A property of morphisms that respects isomorphisms holds for the restriction of `f` to an open
of its target if and only if it holds for the base change of `f` along the inclusion of this open.
-/
lemma prop_morphismRestrict_iff_pullback_snd (P : MorphismProperty Scheme.{u}) [P.RespectsIso]
    {X S : Scheme.{u}} (f : X ⟶ S) (U : S.Opens) :
    P (f ∣_ U) ↔ P (Limits.pullback.snd f U.ι) := by
  rw [← pullbackRestrictIsoRestrict_hom_morphismRestrict f U,
    P.cancel_left_of_respectsIso (pullbackRestrictIsoRestrict f U).hom (f ∣_ U)]

end AlgebraicGeometry

end
