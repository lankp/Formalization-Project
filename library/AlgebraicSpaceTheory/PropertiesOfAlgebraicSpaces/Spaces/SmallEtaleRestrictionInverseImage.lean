/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleRestrictionInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleToposMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SpacesEtalePostcomp
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The inverse image along an étale morphism

Let `f : X ⟶ Y` be an étale morphism of algebraic spaces over `S`.  Composition with `f` is left
adjoint to base change along `f`, as functors between the spaces-étale sites.  So the inverse image
of the morphism of spaces-étale topoi is restriction along composition with `f`.

## Main definitions

* `CategoryTheory.Over.beckChevalleyIso`: the base change isomorphism of a cartesian square, between
  functors of slice categories.
* `AlgebraicGeometry.Space.spacesEtalePostcompBaseChangeAdjunction`: the adjunction between
  composition and base change.
* `AlgebraicGeometry.Space.spacesEtalePostcompSheafAdjunction`: the same for the restriction
  functors on sheaves.
* `AlgebraicGeometry.Space.spacesToposMorphismInverseImageIso`: the inverse image as a restriction.

## References

* [Stacks Project, Tag 00XR](https://stacks.math.columbia.edu/tag/00XR)
* [Stacks Project, Tag 03LP](https://stacks.math.columbia.edu/tag/03LP)
* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₀ u₀ u

/-! ### Base change in slice categories -/

namespace CategoryTheory.Over

variable {C : Type u₀} [Category.{v₀} C] {X X' Y Y' : C} {i : X' ⟶ X} {f' : X' ⟶ Y'}
  {f : X ⟶ Y} {g : Y' ⟶ Y}

/-- The base change isomorphism `beckChevalleyIso` at an object `W` over `Y'`. -/
noncomputable def beckChevalleyObjIso (sq : IsPullback i f' f g) [HasPullbacksAlong f]
    [HasPullbacksAlong f'] (W : Over Y') :
    (Over.pullback f' ⋙ Over.map i).obj W ≅ (Over.map g ⋙ Over.pullback f).obj W :=
  Over.isoMk (((IsPullback.of_hasPullback W.hom f').flip.paste_horiz sq).flip.isoPullback)
    (by simp)

/-- For a cartesian square, base change along `f'` followed by composition with `i` is composition
with `g` followed by base change along `f`. -/
noncomputable def beckChevalleyIso (sq : IsPullback i f' f g) [HasPullbacksAlong f]
    [HasPullbacksAlong f'] :
    Over.pullback f' ⋙ Over.map i ≅ Over.map g ⋙ Over.pullback f :=
  NatIso.ofComponents (beckChevalleyObjIso sq) (by
    intro W W' a
    ext
    apply pullback.hom_ext <;>
      simp [beckChevalleyObjIso])

end CategoryTheory.Over

/-! ### Composition and base change -/

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {U V : AlgebraicSpaces B S hS}

/-- Composition with an étale morphism `h` is left adjoint to base change along `h`, on the
spaces-étale sites. See also [SGA, 3 I 1.6]. -/
noncomputable def spacesEtalePostcompBaseChangeAdjunction (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    spacesEtalePostcomp B S hS h hh ⊣ (spacesBaseChange B S hS h).functor :=
  Adjunction.restrictFullyFaithful (Over.mapPullbackAdj h)
    (ObjectProperty.fullyFaithfulι _) (ObjectProperty.fullyFaithfulι _)
    (ObjectProperty.liftCompιIso _ _ _).symm (ObjectProperty.liftCompιIso _ _ _).symm

/-- On sheaves, restriction along composition with an étale morphism `h` is left adjoint to
restriction along base change along `h`. -/
noncomputable def spacesEtalePostcompSheafAdjunction (A : Type*) [Category A] (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    (spacesEtalePostcomp B S hS h hh).sheafPushforwardContinuous A
        (SpacesEtale.topology B S hS U) (SpacesEtale.topology B S hS V) ⊣
      (spacesBaseChange B S hS h).functor.sheafPushforwardContinuous A
        (SpacesEtale.topology B S hS V) (SpacesEtale.topology B S hS U) :=
  (spacesEtalePostcompBaseChangeAdjunction B S hS h hh).sheafPushforwardContinuous (E := A)
    (SpacesEtale.topology B S hS U) (SpacesEtale.topology B S hS V)

/-- The inverse image of the morphism of spaces-étale topoi of an étale morphism `h` is restriction
along composition with `h`. -/
@[stacks 03LQ "on the spaces-étale topoi"]
noncomputable def spacesToposMorphismInverseImageIso (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    ((spacesBaseChange_isMorphismOfSites B S hS h).morphismOfTopoi).inverseImage ≅
      (spacesEtalePostcomp B S hS h hh).sheafPushforwardContinuous (Type (u + 1))
        (SpacesEtale.topology B S hS U) (SpacesEtale.topology B S hS V) :=
  Adjunction.leftAdjointUniq
    ((spacesBaseChange_isMorphismOfSites B S hS h).morphismOfTopoi).adj
    (spacesEtalePostcompSheafAdjunction B S hS (Type (u + 1)) h hh)

end AlgebraicGeometry.Space

end
