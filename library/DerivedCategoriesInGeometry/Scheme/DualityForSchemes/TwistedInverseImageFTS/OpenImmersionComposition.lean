/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/OpenImmersionComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism

/-!
# The upper shriek functors of open immersions compose like derived pullbacks

For an open immersion `j`, the upper shriek functor `j^!` at any compactification is the derived
pullback `Lj^*` on `D⁺_QCoh` ([Stacks, Tag 0AU0]). This file proves that these identifications
carry the composition isomorphisms `k^! ≅ j^! ∘ i^!` of [Stacks, Tag 0ATX] for `k = j ≫ i` to the
composition isomorphisms `Lk^* ≅ Lj^* ∘ Li^*` of derived pullback.

## References

* [Stacks Project, Tag 0AU0](https://stacks.math.columbia.edu/tag/0AU0)
* [Stacks Project, Tag 0ATX](https://stacks.math.columbia.edu/tag/0ATX)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(𝒪_X)` for a scheme.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

section OpenCompactifications

variable {S : Scheme.{u}} [CompactSpace S] [QuasiSeparatedSpace S] [IsNoetherian S]

/-- **`f^! = Lf^*` for an open immersion** at the compactification of `f` by its target
([Stacks, Tag 0AU0]): `a_𝟙 ≅ 𝟭` followed by the derived pullback, with the unit of the identity
taken as the one compatible with composition. -/
def upperShriekOpenIso {X Y : FTS S} (f : X ⟶ Y) [IsOpenImmersion f.left] :
    schemeShriek f (openCompactification f) ≅ quasiCoherentDerivedPullback' f.left :=
  Functor.isoWhiskerRight (twistedInverseImageIdIsoOfComp Y.left) _ ≪≫ Functor.leftUnitor _

variable {W U X : FTS S} (h : W ⟶ U) (j : U ⟶ X) [IsOpenImmersion h.left] [IsOpenImmersion j.left]

/-- The underlying morphism of a composition of open immersions of `FTS S` is an open immersion. -/
instance isOpenImmersion_comp_left : IsOpenImmersion (h ≫ j).left :=
  inferInstanceAs (IsOpenImmersion (h.left ≫ j.left))

end OpenCompactifications

end DCAG.Duality

end
