/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AffineHomEtaleDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Descent.AffineHomEffectiveDescent

/-!
# Affine morphisms of algebraic spaces

## Main results

* `AlgebraicGeometry.Space.isAffineHom_tfae_of_isAlgebraicSpace`: five equivalent conditions for a
  morphism of algebraic spaces to be affine.

## References

* [Stacks Project, Tag 03WE](https://stacks.math.columbia.edu/tag/03WE)
* [Stacks Project, Tag 03WG](https://stacks.math.columbia.edu/tag/03WG)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MorphismProperty

universe u

namespace AlgebraicGeometry.Space

/-- **Stacks 03WG.** For a morphism `f : X ⟶ Y` of algebraic spaces over `S` the following are
equivalent: `f` is representable and affine; `f` is affine (`AlgebraicGeometry.Space.IsAffineHom`);
the base change of `f` to every affine object of the site that is étale over `Y` is an affine object
of the site; the base change of `f` along some surjective étale chart of `Y` is affine; the base
changes of `f` to the members of some Zariski covering of `Y` are affine. -/
@[stacks 03WG,
  stacks 03WE "items (1) and (2): affine as a representable morphism iff every base change to"]
theorem isAffineHom_tfae_of_isAlgebraicSpace
    (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : X ⟶ Y)
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y) :
    List.TFAE [
      (yoneda.relativelyRepresentable f ∧
        (MorphismProperty.inverseImage
          (@_root_.AlgebraicGeometry.IsAffineHom.{u} : MorphismProperty Scheme.{u})
          (BigFppfOver.toScheme B S hS)).presheaf f),
      IsAffineHom B S hS f,
      (∀ (V : BigAffineFppf B S hS)
        (g : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj V) ⟶ Y),
        IsEtale B S hS g →
          ∃ (W : BigAffineFppf B S hS)
            (p : yoneda.obj ((BigAffineFppf.inclusion B S hS).obj W) ⟶ X)
            (q : (BigAffineFppf.inclusion B S hS).obj W ⟶
              (BigAffineFppf.inclusion B S hS).obj V),
            IsPullback p (yoneda.map q) f g),
      (∃ (V : BigFppfOver B S hS) (g : yoneda.obj V ⟶ Y),
        IsSurjective B S hS g ∧
        IsEtale B S hS g ∧
        IsAffineHom B S hS (pullback.snd f g)),
      (∃ (I : Type u) (U : I → Subfunctor Y),
        IsZariskiCover B S hS I U ∧
        ∀ i, IsAffineHom B S hS (pullback.snd f (U i).ι))] :=
  isAffineHom_tfae B S hS f hX hY
    (isEffectiveDescentAlongSurjectiveEtale_isAffineHom B S hS)

end AlgebraicGeometry.Space

end
