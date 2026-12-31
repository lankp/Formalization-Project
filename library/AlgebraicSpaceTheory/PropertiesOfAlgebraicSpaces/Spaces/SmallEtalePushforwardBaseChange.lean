/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtalePushforwardBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# Étale base change for direct images of sheaves of sets

## Main definitions

* `CategoryTheory.Equivalence.conjugateCompIso`: the composition of two functors, each conjugated by
  equivalences, is the conjugate of their composition.
* `AlgebraicGeometry.Space.spacesEtaleBaseChangeSquare`: for a cartesian square with `g` étale, base
  change along `f'` followed by composition with `i` is composition with `g` followed by base change
  along `f`.
* `AlgebraicGeometry.Space.spacesPushforwardBaseChangeIso`: Étale base change for direct images of
  sheaves of sets on étale spaces.
* `AlgebraicGeometry.Space.smallToposMorphismInverseImageConjIso`: the inverse image along an
  étale morphism is restriction along composition, conjugated by the equivalences of the small étale
  sites with the sites of étale spaces.
* `AlgebraicGeometry.Space.smallEtalePushforwardBaseChangeIso`: Étale base change for direct images
  of sheaves of sets on the small étale sites.

## References

* [Stacks Project, Tag 03LQ](https://stacks.math.columbia.edu/tag/03LQ)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe v₁ u₁ v₂ u₂ v₃ u₃ v₄ u₄ v₅ u₅ v₆ u₆ u

/-! ### Conjugation by equivalences -/

namespace CategoryTheory.Equivalence

variable {A : Type u₁} [Category.{v₁} A] {A' : Type u₂} [Category.{v₂} A']
  {D : Type u₃} [Category.{v₃} D] {D' : Type u₄} [Category.{v₄} D']
  {E : Type u₅} [Category.{v₅} E] {E' : Type u₆} [Category.{v₆} E']

/-- The composition of two functors, each conjugated by equivalences, is the conjugate of their
composition. -/
noncomputable def conjugateCompIso (eA : A ≌ A') (eD : D ≌ D') (eE : E ≌ E') (F : A ⥤ D)
    (G : D ⥤ E) :
    (eA.inverse ⋙ F ⋙ eD.functor) ⋙ (eD.inverse ⋙ G ⋙ eE.functor) ≅
      eA.inverse ⋙ (F ⋙ G) ⋙ eE.functor :=
  Functor.isoWhiskerLeft (eA.inverse ⋙ F)
    (Functor.isoWhiskerRight eD.unitIso.symm (G ⋙ eE.functor))

end CategoryTheory.Equivalence

/-! ### Base change on the spaces-étale sites -/

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X X' Y Y' : AlgebraicSpaces B S hS} (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- For a cartesian square with `g` étale, base change along `f'` followed by composition with `i`
is composition with `g` followed by base change along `f`. -/
noncomputable def spacesEtaleBaseChangeSquare (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    (spacesBaseChange B S hS f').functor ⋙
        spacesEtalePostcomp B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg) ≅
      spacesEtalePostcomp B S hS g hg ⋙ (spacesBaseChange B S hS f).functor :=
  let w : ((spacesBaseChange B S hS f').functor ⋙
        spacesEtalePostcomp B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg)) ⋙
        SpacesEtale.inclusion B S hS X ≅
      (spacesEtalePostcomp B S hS g hg ⋙ (spacesBaseChange B S hS f).functor) ⋙
        SpacesEtale.inclusion B S hS X :=
    Functor.isoWhiskerLeft (SpacesEtale.inclusion B S hS Y') (Over.beckChevalleyIso sq)
  Functor.fullyFaithfulCancelRight (SpacesEtale.inclusion B S hS X) w

/-- Étale base change for direct images of sheaves of sets on étale spaces. -/
noncomputable def spacesPushforwardBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    (spacesEtalePostcomp B S hS i
          (isEtale_of_isPullback B S hS f' i g f sq.flip hg)).sheafPushforwardContinuous
          (Type (u + 1)) (SpacesEtale.topology B S hS X') (SpacesEtale.topology B S hS X) ⋙
        (spacesBaseChange B S hS f').functor.sheafPushforwardContinuous (Type (u + 1))
          (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X') ≅
      (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type (u + 1))
          (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X) ⋙
        (spacesEtalePostcomp B S hS g hg).sheafPushforwardContinuous (Type (u + 1))
          (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y) :=
  haveI := Functor.isContinuous_comp (spacesEtalePostcomp B S hS g hg)
    (spacesBaseChange B S hS f).functor (SpacesEtale.topology B S hS Y')
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  Functor.sheafPushforwardContinuousComp'
      (spacesEtaleBaseChangeSquare B S hS i f' f g sq hg) (Type (u + 1))
      (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X')
      (SpacesEtale.topology B S hS X) ≪≫
    (Functor.sheafPushforwardContinuousComp (spacesEtalePostcomp B S hS g hg)
      (spacesBaseChange B S hS f).functor (Type (u + 1))
      (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y)
      (SpacesEtale.topology B S hS X)).symm

/-! ### Base change on the small étale topoi -/

variable {U V : AlgebraicSpaces B S hS}

/-- The inverse image along an étale morphism is restriction along composition, conjugated by the
equivalences of the small étale sites with the sites of étale spaces. -/
noncomputable def smallToposMorphismInverseImageConjIso (h : U ⟶ V)
    (hh : IsEtale B S hS h.hom) :
    (smallToposMorphism B S hS h).inverseImage ≅
      (smallEtaleToposEquiv B S hS V).inverse ⋙
        (spacesEtalePostcomp B S hS h hh).sheafPushforwardContinuous (Type (u + 1))
          (SpacesEtale.topology B S hS U) (SpacesEtale.topology B S hS V) ⋙
        (smallEtaleToposEquiv B S hS U).functor :=
  Functor.isoWhiskerLeft (smallEtaleToposEquiv B S hS V).inverse
    (Functor.isoWhiskerRight (spacesToposMorphismInverseImageIso B S hS h hh)
      (smallEtaleToposEquiv B S hS U).functor)

/-- Étale base change for direct images of sheaves of sets on the small étale sites. -/
@[stacks 03LR "part (1), sheaves of sets"]
noncomputable def smallEtalePushforwardBaseChangeIso (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) :
    (smallToposMorphism B S hS i).inverseImage ⋙
        (smallToposMorphism B S hS f').pushforward ≅
      (smallToposMorphism B S hS f).pushforward ⋙
        (smallToposMorphism B S hS g).inverseImage :=
  let hi := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  let eX := smallEtaleToposEquiv B S hS X
  let eX' := smallEtaleToposEquiv B S hS X'
  let eY := smallEtaleToposEquiv B S hS Y
  let eY' := smallEtaleToposEquiv B S hS Y'
  let P := (spacesEtalePostcomp B S hS i hi).sheafPushforwardContinuous
    (Type (u + 1)) (SpacesEtale.topology B S hS X') (SpacesEtale.topology B S hS X)
  let Q := (spacesEtalePostcomp B S hS g hg).sheafPushforwardContinuous (Type (u + 1))
    (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS Y)
  let D' := (spacesBaseChange B S hS f').functor.sheafPushforwardContinuous (Type (u + 1))
    (SpacesEtale.topology B S hS Y') (SpacesEtale.topology B S hS X')
  let D := (spacesBaseChange B S hS f).functor.sheafPushforwardContinuous (Type (u + 1))
    (SpacesEtale.topology B S hS Y) (SpacesEtale.topology B S hS X)
  Functor.isoWhiskerRight (smallToposMorphismInverseImageConjIso B S hS i hi)
      (smallToposMorphism B S hS f').pushforward ≪≫
    Equivalence.conjugateCompIso eX eX' eY' P D' ≪≫
    Functor.isoWhiskerLeft eX.inverse (Functor.isoWhiskerRight
      (spacesPushforwardBaseChangeIso B S hS i f' f g sq hg) eY'.functor) ≪≫
    (Equivalence.conjugateCompIso eX eY eY' D Q).symm ≪≫
    Functor.isoWhiskerLeft (smallToposMorphism B S hS f).pushforward
      (smallToposMorphismInverseImageConjIso B S hS g hg).symm

end AlgebraicGeometry.Space

end
