/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Flatness/FlatteningFunctors/Injectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Widesubcategory
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MoreOnFlatness.FlatteningFunctors.FlatPullbackStalk
public import SchemeTheory.MoreOnFlatness.ModuleMapBaseChange

/-!
# The injectivity functor of a base-changed homomorphism of quasi-coherent modules

Let `f : X ⟶ S` be a morphism of schemes and let `u : F ⟶ G` be a homomorphism of
quasi-coherent modules on `X`.  Besides the three conditions on the base change `u_T` treated
in `SchemeTheory.MoreOnFlatness.ModuleMapBaseChange` — being an isomorphism, an
epimorphism, or zero — there is a fourth: being a monomorphism.  It differs from the others in
that it is stable only under a *flat* further base change, because the pullback functor on
modules is right exact for every morphism but left exact only for a flat one.

Accordingly the injectivity condition defines a subterminal functor on the category of schemes
over `S` whose morphisms are the *flat* morphisms over `S`, which is Mathlib's
`CategoryTheory.WideSubcategory` for the morphism property "flat after forgetting the
structure morphism".

If `u` is an epimorphism then its base change is too, so for a surjective `u` injectivity after
base change coincides with being an isomorphism after base change; in that case the injectivity
functor extends to all of `Over S` and is isomorphic to the isomorphism functor.

## Main definitions

* `DCAG.Flatness.ModuleMapBaseChangeSituation.IsInjectiveAfterBaseChange` is the fourth
  condition.

## Main results

* `DCAG.Flatness.ModuleMapBaseChangeSituation.isInjectiveAfterBaseChange_of_flat_hom`:
  injectivity after base change is stable under a flat further base change.

## Implementation notes

Left exactness of the pullback functor along a flat morphism is not used in the form
`CategoryTheory.Limits.PreservesFiniteLimits`; what is needed is only that it preserves
monomorphisms, and that is
`AlgebraicGeometry.Scheme.Modules.mono_pullback_map_of_flat`, proved stalkwise.

## References

* [Stacks Project, Tag 05MH](https://stacks.math.columbia.edu/tag/05MH)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace DCAG.Flatness.ModuleMapBaseChangeSituation

/-- The condition that the base-changed homomorphism is injective. -/
@[stacks 05MH "the injectivity condition"]
abbrev IsInjectiveAfterBaseChange (D : ModuleMapBaseChangeSituation.{u}) (T : Over D.S) : Prop :=
  Mono (D.baseChangeMap T)

/-- Being injective after base change is preserved by every *flat* further base change: the
transition morphism of base changes is then flat, so pulling back along it preserves
monomorphisms, and the comparison isomorphism carries the base-changed homomorphism over `T`
to the one over `T'`. -/
@[stacks 05MH "functoriality of the injectivity condition"]
theorem isInjectiveAfterBaseChange_of_flat_hom (D : ModuleMapBaseChangeSituation.{u})
    {T T' : Over D.S} (g : T' ⟶ T) (hg : Flat g.left)
    (h : D.IsInjectiveAfterBaseChange T) : D.IsInjectiveAfterBaseChange T' := by
  have hq : Flat (D.baseChangeTransition g) := D.baseChangeTransition_flat g hg
  have hmap : Mono
      ((Scheme.Modules.pullback (D.baseChangeTransition g)).map (D.baseChangeMap T)) :=
    Scheme.Modules.mono_pullback_map_of_flat (D.baseChangeTransition g) (D.baseChangeMap T) h
  have hiso : IsIso ((D.baseChangeTransitionIso g).hom.app D.G) := inferInstance
  have hcomp : Mono ((D.baseChangeTransitionIso g).hom.app D.F ≫ D.baseChangeMap T') := by
    rw [D.baseChangeMap_transition_naturality g]
    exact mono_comp _ _
  exact (MorphismProperty.cancel_left_of_respectsIso
    (MorphismProperty.monomorphisms _) _ _).mp hcomp

end DCAG.Flatness.ModuleMapBaseChangeSituation

end
