/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Groupoids/GroupoidSchemeDerealization/RestrictionIdentityInverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnGroupoidsInSpaces.GroupoidSchemeDerealization.SpaceRestriction

/-!
# The arrows, identity and inverse of a restriction of a groupoid scheme

The identification `DCAG.Groupoids.GroupoidScheme.restrictionArrowsRealizationIso` of the space
represented by the arrow scheme of the restriction of a groupoid scheme with the arrow space of
the restriction of its realization, and the identity
(`DCAG.Groupoids.GroupoidScheme.restrictionIdentity`) and inverse
(`DCAG.Groupoids.GroupoidScheme.restrictionInverse`) of a restriction at the scheme level,
each determined by its source, target and underlying arrow.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u v

namespace DCAG.Groupoids.GroupoidScheme

open AlgebraicGeometry.Space

variable {S : Scheme.{u}}

set_option synthInstance.maxHeartbeats 400000 in
-- synthesizing `HasPullbacks` for presheaves on the fppf site exceeds the default budget
/-- Pullbacks of presheaves on the big fppf site over `S` (instance search times out
without this shortcut). -/
local instance hasPullbacks_presheaf_RestrictionIdentityInverse (C : BigFppfSite.{u})
    (hS : C.Contains S) :
    HasPullbacks ((BigFppfOver C S hS)ᵒᵖ ⥤ Type u) := inferInstance

local instance (priority := high) hasPullback_presheaf_RestrictionIdentityInverse
    (C : BigFppfSite.{u}) (hS : C.Contains S) {X Y Z : (BigFppfOver C S hS)ᵒᵖ ⥤ Type u}
    (f : X ⟶ Z) (g : Y ⟶ Z) :
    HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit _

/-- The first projection of the arrow scheme of a restriction: an arrow together with the lift
of its target. -/
noncomputable abbrev restrictionArrowsFst (G : GroupoidScheme S) {X : Over S}
    (p : X ⟶ G.objects) : AlgebraicGeometry.restrictionArrows G p ⟶ pullback p G.target :=
  pullback.fst (pullback.snd p G.target) (pullback.fst G.source p)

/-- The second projection of the arrow scheme of a restriction: an arrow together with the lift
of its source. -/
noncomputable abbrev restrictionArrowsSnd (G : GroupoidScheme S) {X : Over S}
    (p : X ⟶ G.objects) : AlgebraicGeometry.restrictionArrows G p ⟶ pullback G.source p :=
  pullback.snd (pullback.snd p G.target) (pullback.fst G.source p)

/-- Yoneda carries the square exhibiting the arrow scheme of a restriction as an iterated fibre
product to a cartesian square of presheaves. -/
theorem isPullback_restrictionArrowsSite (G : GroupoidScheme S) (C : BigFppfSite.{u})
    (hS : C.Contains S) (hR : C.Contains G.arrows.left) {X : Over S} (p : X ⟶ G.objects)
    (hA : C.Contains (pullback p G.target).left) (hB : C.Contains (pullback G.source p).left)
    (hRA : C.Contains (AlgebraicGeometry.restrictionArrows G p).left) :
    IsPullback
      (yoneda.map (schemeSiteMap C hS hRA hA (restrictionArrowsFst G p)))
      (yoneda.map (schemeSiteMap C hS hRA hB (restrictionArrowsSnd G p)))
      (yoneda.map (schemeSiteMap C hS hA hR (pullback.snd p G.target)))
      (yoneda.map (schemeSiteMap C hS hB hR (pullback.fst G.source p))) := by
  refine IsPullback.of_iso_pullback ⟨?_⟩
    (yonedaSchemePullbackIso C hS hA hB hR (pullback.snd p G.target)
      (pullback.fst G.source p) hRA).symm ?_ ?_
  · rw [← yoneda.map_comp, ← yoneda.map_comp, ← schemeSiteMap_comp, ← schemeSiteMap_comp]
    exact congrArg (fun k => yoneda.map (schemeSiteMap C hS hRA hR k)) pullback.condition
  · exact (Iso.inv_comp_eq _).2 (yonedaSchemePullbackIso_hom_fst C hS hA hB hR
      (pullback.snd p G.target) (pullback.fst G.source p) hRA).symm
  · exact (Iso.inv_comp_eq _).2 (yonedaSchemePullbackIso_hom_snd C hS hA hB hR
      (pullback.snd p G.target) (pullback.fst G.source p) hRA).symm

end DCAG.Groupoids.GroupoidScheme

end
