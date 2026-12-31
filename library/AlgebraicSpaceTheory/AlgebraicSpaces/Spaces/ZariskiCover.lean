/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ZariskiCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms

/-!
# Zariski coverings of algebraic spaces

A *Zariski covering* of an algebraic space over a scheme `S` is a family of open subspaces whose
coproduct maps onto it, locally for the fppf topology.

## Main definitions

* `AlgebraicGeometry.Space.IsZariskiCover`: a family of subfunctors is a Zariski covering.

## References

* [Stacks Project, Tag 02YY](https://stacks.math.columbia.edu/tag/02YY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 02YY.** A family `U` of subfunctors of `F` is a *Zariski covering* of `F` if every
member is an open subspace and the morphism from their coproduct to `F` is locally surjective for
the fppf topology. -/
@[stacks 02YY]
abbrev IsZariskiCover (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (I : Type u) (U : I → Subfunctor F) : Prop :=
  (∀ i, IsOpenSubspace B S hS (U i)) ∧
    Presheaf.IsLocallySurjective (BigFppfOver.topology B S hS)
      (Sigma.desc fun i ↦ (U i).ι)

end AlgebraicGeometry.Space
