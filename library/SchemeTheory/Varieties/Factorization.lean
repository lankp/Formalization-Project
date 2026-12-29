/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/LiftInvertible/Factorization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.StarCoverReducible
public import SchemeTheory.Varieties.ClosedLift.Basic

/-!
# Lifting invertible modules along a composite, and the surjective factorization

[Stacks, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY) asserts that `Pic X → Pic Z` is
surjective for a closed immersion `i : Z ⟶ X` into a scheme with Noetherian underlying space of
dimension at most one. The property "every invertible module on the source is the pullback of an
invertible module on the target" is named here, for one morphism at a time, as
`DCAG.AlgebraicGeometry.InvertibleClosedLift.LiftsInvertibleModules`, and the basic fact about it is
that it
is **closed under composition**: the comparison `f^*g^* ≅ (g ∘ f)^*` is Mathlib's
`AlgebraicGeometry.Scheme.Modules.pullbackComp`, which is available in Tag 09NY's own
`RingedSpaceModuleAdjunction.modulePullback` spelling because the two functors agree by `rfl`.

Composition is what turns the already-proved **surjective** case of Tag 09NY
(`DCAG.LiftInvertible.exists_modulePullback_iso_of_surjective`) into a reduction tool: if `i`
factors as `Z ⟶ W ⟶ X` with `W ⟶ X` a *surjective* closed immersion, then Tag 09NY for `i`
follows from Tag 09NY for `Z ⟶ W`. Only the topology of `X` is used, so the intermediate scheme
`W` may be as non-reduced as one likes.

## Main definitions

* `DCAG.AlgebraicGeometry.InvertibleClosedLift.LiftsInvertibleModules`: Tag 09NY's conclusion for a
  single morphism.

## Main results

* `DCAG.AlgebraicGeometry.InvertibleClosedLift.LiftsInvertibleModules.comp`: the property composes.
* `DCAG.LiftInvertible.picPullbackSurjective_of_surjective`: the surjective case of Tag
  09NY, read as this property.
* `DCAG.LiftInvertible.picPullbackSurjective_comp_of_surjective`: **the reduction**. For a
  surjective closed immersion `k : W ⟶ X` into a Noetherian `X` of dimension at most one, Tag
  09NY for `j ≫ k` follows from Tag 09NY for `j`.

## References

* [Stacks Project, Tag 09NY](https://stacks.math.columbia.edu/tag/09NY)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

open DCAG.AlgebraicGeometry.InvertibleClosedLift (LiftsInvertibleModules)

namespace DCAG.LiftInvertible

/-- **The surjective case of Tag 09NY, as `LiftsInvertibleModules`.** This is
`DCAG.LiftInvertible.exists_modulePullback_iso_of_surjective` with its module and
invertibility arguments turned into the binders of the predicate. -/
theorem picPullbackSurjective_of_surjective {X W : Scheme.{u}} (k : W ⟶ X)
    [IsClosedImmersion k] (hsurj : Function.Surjective k.base) [NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1) : LiftsInvertibleModules k :=
  fun L hL =>
    let ⟨M, hM, h⟩ := exists_modulePullback_iso_of_surjective k hsurj hdim L hL
    ⟨M, hM, h⟩

/-- **Tag 09NY reduces along a surjective closed immersion.** Let `X` have Noetherian underlying
space of dimension at most one, let `k : W ⟶ X` be a closed immersion which is **onto**, and let
`j : Z ⟶ W` be any morphism for which Tag 09NY's conclusion holds. Then Tag 09NY's conclusion
holds for `j ≫ k`.

So a closed subscheme `Z ⊆ X` may be enlarged to any closed subscheme `W` with the **same
underlying space as `X`** at no cost: the work is entirely transferred to `Z ⟶ W`. Nothing is
assumed about `W` beyond that; in particular `W` is allowed to be non-reduced, which is what
makes this usable when `X` is.

The tag is withheld: `j` is a hypothesis here, not a conclusion. -/
theorem picPullbackSurjective_comp_of_surjective {X W Z : Scheme.{u}} (j : Z ⟶ W) (k : W ⟶ X)
    [IsClosedImmersion k] (hsurj : Function.Surjective k.base) [NoetherianSpace X]
    (hdim : topologicalKrullDim X ≤ 1) (hj : LiftsInvertibleModules j) :
    LiftsInvertibleModules (j ≫ k) :=
  LiftsInvertibleModules.comp k j (picPullbackSurjective_of_surjective k hsurj hdim) hj

end DCAG.LiftInvertible

end
