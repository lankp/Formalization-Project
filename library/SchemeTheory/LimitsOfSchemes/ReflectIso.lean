/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/ReflectIso.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.LocalDescentRefine
public import SchemeTheory.LimitsOfSchemes.EventualMapEq
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.LimitsOfSchemes.MorphismDescentGlue

/-!
# Reflection of isomorphisms through the limit

The *reflection of isomorphisms*: a morphism of finitely presented modules at a stage of a
cofiltered system of quasi-compact quasi-separated schemes with affine transition morphisms whose
pullback to the limit is an isomorphism is already an isomorphism at some later stage.  It follows
from [Stacks Project, Tag 01ZR] (2) in its canonically pinned form together with Tag 01ZR (3),
both of which are proved in
`library/SchemeTheory/LimitsOfSchemes/LocalDescentRefine.lean` and
`library/SchemeTheory/LimitsOfSchemes/EventualMapEq.lean`.

## Main results

* `DCAG.AlgebraicGeometry.ModuleLimits.isIso_pullback_map_comp_iff` and
  `...pullback_map_comp_eq_iff`: the iterated pullback of a morphism is an isomorphism, resp.
  equal to the iterated pullback of another, exactly when the pullback along the composite is.

## Implementation notes

**The canonical form of Tag 01ZR (2) is what makes the reflection work, and the existential form
does not.**  Given `ψ : A ⟶ B` at the stage `j` whose pullback to the limit is invertible, descend
the *inverse* of that pullback to a morphism `Φ` at some stage `k` over `j`.  The two composites
`ψ ≫ Φ` and `Φ ≫ ψ` at `k` must then be shown to pull back to identities, and that comparison
divides by the identification of `(c.π.app k)^* (D.map e)^* A` with `(c.π.app j)^* A`.  With the
*canonical* identification `DCAG.AlgebraicGeometry.ModuleLimits.canHom` this is immediate from
`...canHom_naturality` and the fact that `canHom` is an isomorphism; with an unconstrained
existential identification it is not available at all, which is the obstruction recorded in the
implementation notes of
`library/SchemeTheory/LimitsOfSchemes/Invertible.lean`.

**The two applications of Tag 01ZR (3) are sequential, not merged.**  Each of the two composites
needs its own appeal to eventual equality, and the two appeals return different stages.  Rather
than taking a common refinement and equalising the two legs — which would need a further
cofiltered step and a transport for each equation — the second appeal is made *at the stage the
first returned*: the equation for `Φ ≫ ψ` is carried from `k` to that stage by
`pullback_map_comp_eq_iff`, and the equation for `ψ ≫ Φ` is carried forward by applying the
pullback functor to it.  Both then hold at one stage, with no equalisation.

Only after both composites are identities is the three-fold iterated pullback compared with the
pullback along the composite index morphism, and that comparison is made on the *property* of
being an isomorphism rather than on any morphism, by two applications of
`isIso_pullback_map_comp_iff`.

## References

* [Stacks Project, Tag 01ZR](https://stacks.math.columbia.edu/tag/01ZR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe v u

namespace DCAG.AlgebraicGeometry.ModuleLimits

/-! ### Crossing the canonical identification -/

section Canonical

/-- The iterated pullback of a morphism of modules is an isomorphism exactly when the pullback
along the composite is, the two being conjugate by the canonical identification
`DCAG.AlgebraicGeometry.ModuleLimits.canHom`, which is an isomorphism. -/
theorem isIso_pullback_map_comp_iff {W Z X : Scheme.{u}} (q : W ⟶ Z) (g : Z ⟶ X) (pi : W ⟶ X)
    (hpi : q ≫ g = pi) {F F' : X.Modules} (χ : F ⟶ F') :
    IsIso ((Scheme.Modules.pullback q).map ((Scheme.Modules.pullback g).map χ)) ↔
      IsIso ((Scheme.Modules.pullback pi).map χ) := by
  rw [← isIso_comp_left_iff (canHom q g pi hpi F) ((Scheme.Modules.pullback pi).map χ),
    ← canHom_naturality, isIso_comp_right_iff]

end Canonical

end DCAG.AlgebraicGeometry.ModuleLimits

end
