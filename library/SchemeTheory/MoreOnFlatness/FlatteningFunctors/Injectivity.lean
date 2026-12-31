/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/Injectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FlatPullbackStalk
public import SchemeTheory.MoreOnFlatness.ModuleMapBaseChange

/-!
# Injectivity of a homomorphism of modules after a base change

Let `X` be a scheme over `S` and `u : F ⟶ G` a homomorphism of quasi-coherent
`𝒪_X`-modules.  For a scheme `T` over `S` the condition is that the inverse image of `u` on
`X ×_S T` is injective.  It is stable under flat base change.

## Main definitions

* `DCAG.Flatness.ModuleMapBaseChangeSituation.IsInjectiveAfterBaseChange`

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isInjectiveAfterBaseChange_of_flat_hom`

## References

* [Stacks Project, Tag 05MH](https://stacks.math.columbia.edu/tag/05MH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

/-- The condition that `u` is injective after the base change to `T`. -/
@[stacks 05MH "the injectivity condition"]
abbrev IsInjectiveAfterBaseChange (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) : Prop :=
  Mono (D.baseChangeMap T)

/-- Let `P` be a property of morphisms that is invariant under isomorphism.  The base change of `u`
to `T'` has `P` if and only if the inverse image on `X ×_S T'` of the base change of `u` to `T` has.
-/
theorem baseChangeMap_iff_pullback_map (D : ModuleMapBaseChangeSituation.{u}) {T T' : Over D.S}
    (g : T' ⟶ T) (P : MorphismProperty (D.baseChange T').Modules) [P.RespectsIso] :
    P (D.baseChangeMap T') ↔
      P ((Scheme.Modules.pullback (D.baseChangeTransition g)).map (D.baseChangeMap T)) :=
  (P.arrow_mk_iso_iff (Arrow.isoMk ((D.baseChangeTransitionIso g).app D.F)
    ((D.baseChangeTransitionIso g).app D.G) (D.baseChangeMap_transition_naturality g))).symm

/-- Injectivity after base change is stable under flat base change. -/
@[stacks 05MH "functoriality of the injectivity condition"]
theorem isInjectiveAfterBaseChange_of_flat_hom (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) (hg : Flat g.left)
    (h : D.IsInjectiveAfterBaseChange T) : D.IsInjectiveAfterBaseChange T' := by
  have := D.baseChangeTransition_flat g hg
  exact (D.baseChangeMap_iff_pullback_map g (.monomorphisms _)).2
    (Scheme.Modules.mono_pullback_map_of_flat (D.baseChangeTransition g) (D.baseChangeMap T) h)

end DCAG.Flatness.ModuleMapBaseChangeSituation
