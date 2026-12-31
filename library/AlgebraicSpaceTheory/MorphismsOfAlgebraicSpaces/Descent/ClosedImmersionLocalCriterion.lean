/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/ClosedImmersionLocalCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.AlgebraicSpaces.Descent.ClosedImmersionEffectiveDescent

/-!
# Closed immersions of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isClosedImmersion_tfae`: five equivalent conditions for a morphism of
  algebraic spaces to be a closed immersion.

## References

* [Stacks Project, Tag 03M4](https://stacks.math.columbia.edu/tag/03M4)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- **Stacks 03M4, closed immersions.** For a morphism of algebraic spaces over `S` the following
are equivalent: it is a closed immersion; every base change of it to an object of the site is one;
every base change of it to an affine object of the site is one; its base change along some
surjective étale chart of the target is one; its base changes to the members of some Zariski
covering of the target are closed immersions. -/
@[stacks 03M4 "closed immersions", ega "I 4.2.4" "(b)"]
theorem isClosedImmersion_tfae
    {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hF : IsAlgebraicSpace B S hS F)
    (hG : IsAlgebraicSpace B S hS G) (f : F ⟶ G) :
    List.TFAE [
      IsClosedImmersion B S hS f,
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsClosedImmersion B S hS (pullback.snd f g)),
      (∀ (Z : BigFppfOver B S hS) (g : yoneda.obj Z ⟶ G),
        IsAffine ((BigFppfOver.toScheme B S hS).obj Z) →
          IsClosedImmersion B S hS (pullback.snd f g)),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ G),
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Surjective.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        (MorphismProperty.presheaf (MorphismProperty.inverseImage
          (@Etale.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS))) g ∧
        IsClosedImmersion B S hS (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor G),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsClosedImmersion B S hS (pullback.snd f (U i).ι))
    ] :=
  presheaf_tfae B S hS _ _root_.AlgebraicGeometry.IsClosedImmersion.isZariskiLocalAtTarget
    (isEffectiveDescentAlongSurjectiveEtale_isClosedImmersion B S hS) hF hG f

end AlgebraicGeometry.Space

end
