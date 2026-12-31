/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ImmersionBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Category
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
import Preliminaries.Tags.StacksAttribute

/-!
# Base change and composition of immersions of algebraic spaces

Open immersions and closed immersions of algebraic spaces over a scheme `S` are stable under base
change. Open immersions, closed immersions and immersions are stable under composition.

## Main definitions

* `AlgebraicGeometry.Space.openImmersionProperty`,
  `AlgebraicGeometry.Space.closedImmersionProperty`: open and closed immersions, as properties of
  morphisms of algebraic spaces over `S`.

## Main results

* `AlgebraicGeometry.Space.isOpenImmersion_of_isPullback`,
  `AlgebraicGeometry.Space.isClosedImmersion_of_isPullback`: base change.
* `AlgebraicGeometry.Space.isOpenImmersion_comp`, `AlgebraicGeometry.Space.isClosedImmersion_comp`,
  `AlgebraicGeometry.Space.isImmersion_comp`: composition.

## References

* [Stacks Project, Tag 02YV](https://stacks.math.columbia.edu/tag/02YV)
* [Stacks Project, Tag 02YW](https://stacks.math.columbia.edu/tag/02YW)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry

universe u

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- For every property `P` of morphisms of schemes, the morphisms of algebraic spaces which are
representable with `P` are stable under base change. -/
private theorem presheaf_inverseImage_snd (P : MorphismProperty Scheme.{u})
    {F G H Q : AlgebraicSpaces B S hS} {f : F ⟶ H} {g : G ⟶ H} {fst : Q ⟶ F} {snd : Q ⟶ G}
    (sq : IsPullback fst snd f g)
    (hf : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf f.hom) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf snd.hom :=
  (MorphismProperty.relative_isStableUnderBaseChange
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS))).of_isPullback
    (AlgebraicSpaces.isPullback_hom B S hS sq) hf

/-- If `P` is multiplicative, then the morphisms of presheaves which are representable with `P` are
stable under composition. -/
private theorem presheaf_inverseImage_comp (P : MorphismProperty Scheme.{u}) [P.IsMultiplicative]
    {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {f : F ⟶ G} {g : G ⟶ H}
    (hf : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf f)
    (hg : (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf g) :
    (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).presheaf (f ≫ g) :=
  have : P.IsStableUnderComposition :=
    MorphismProperty.IsMultiplicative.toIsStableUnderComposition
  have :
      (MorphismProperty.inverseImage P (BigFppfOver.toScheme B S hS)).IsStableUnderComposition :=
    MorphismProperty.IsStableUnderComposition.inverseImage (P := P) (BigFppfOver.toScheme B S hS)
  MorphismProperty.comp_mem _ f g hf hg

/-- **[Stacks, Tag 02YW], closed immersions.** A base change of a closed immersion of algebraic
spaces over `S` is a closed immersion. -/
@[stacks 02YW "closed immersions", ega "I 4.3.2" "closed immersion"]
theorem isClosedImmersion_of_isPullback {F G H P : AlgebraicSpaces B S hS}
    {f : F ⟶ H} {g : G ⟶ H} {fst : P ⟶ F} {snd : P ⟶ G} (sq : IsPullback fst snd f g)
    (hf : IsClosedImmersion B S hS f.hom) :
    IsClosedImmersion B S hS snd.hom :=
  presheaf_inverseImage_snd B S hS _ sq hf

/-- **[Stacks, Tag 02YW], open immersions.** A base change of an open immersion of algebraic spaces
over `S` is an open immersion. -/
@[stacks 02YW "open immersions", ega "I 4.3.2" "open immersion"]
theorem isOpenImmersion_of_isPullback {F G H P : AlgebraicSpaces B S hS}
    {f : F ⟶ H} {g : G ⟶ H} {fst : P ⟶ F} {snd : P ⟶ G} (sq : IsPullback fst snd f g)
    (hf : IsOpenImmersion B S hS f.hom) :
    IsOpenImmersion B S hS snd.hom :=
  presheaf_inverseImage_snd B S hS _ sq hf

/-- The property of morphisms of algebraic spaces over `S` of being an open immersion. -/
abbrev openImmersionProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsOpenImmersion B S hS f.hom

/-- The property of morphisms of algebraic spaces over `S` of being a closed immersion. -/
abbrev closedImmersionProperty : MorphismProperty (AlgebraicSpaces B S hS) :=
  fun _ _ f ↦ IsClosedImmersion B S hS f.hom

/-- The class of open immersions of algebraic spaces over `S` is stable under base change. -/
instance : (openImmersionProperty B S hS).IsStableUnderBaseChange where
  of_isPullback sq hf := isOpenImmersion_of_isPullback B S hS sq hf

/-- The class of closed immersions of algebraic spaces over `S` is stable under base change. -/
instance : (closedImmersionProperty B S hS).IsStableUnderBaseChange where
  of_isPullback sq hf := isClosedImmersion_of_isPullback B S hS sq hf

/-- **[Stacks, Tag 02YV], part (1).** A composite of open immersions is an open immersion. -/
@[stacks 02YV "part (1): open immersions", ega "I 4.2.5" "open immersions"]
theorem isOpenImmersion_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsOpenImmersion B S hS f) (hg : IsOpenImmersion B S hS g) :
    IsOpenImmersion B S hS (f ≫ g) :=
  presheaf_inverseImage_comp B S hS _ hf hg

/-- **[Stacks, Tag 02YV], part (2).** A composite of closed immersions is a closed immersion. -/
@[stacks 02YV "part (2): closed immersions", ega "I 4.2.5" "closed immersions",
  ega "I 4.1.6" "closed subprescheme"]
theorem isClosedImmersion_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsClosedImmersion B S hS f) (hg : IsClosedImmersion B S hS g) :
    IsClosedImmersion B S hS (f ≫ g) :=
  presheaf_inverseImage_comp B S hS _ hf hg

/-- **[Stacks, Tag 02YV], part (3).** A composite of immersions is an immersion. -/
@[stacks 02YV "part (3): immersions", ega "I 4.2.5" "immersions", ega "I 4.1.6" "subprescheme case"]
theorem isImmersion_comp {F G H : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (f : F ⟶ G) (g : G ⟶ H)
    (hf : IsImmersion B S hS f) (hg : IsImmersion B S hS g) :
    IsImmersion B S hS (f ≫ g) :=
  presheaf_inverseImage_comp B S hS _ hf hg

/-- The class of open immersions of algebraic spaces over `S` is stable under composition. -/
instance : (openImmersionProperty B S hS).IsStableUnderComposition where
  comp_mem f g hf hg := isOpenImmersion_comp B S hS f.hom g.hom hf hg

/-- The class of closed immersions of algebraic spaces over `S` is stable under composition. -/
instance : (closedImmersionProperty B S hS).IsStableUnderComposition where
  comp_mem f g hf hg := isClosedImmersion_comp B S hS f.hom g.hom hf hg

end Space

end AlgebraicGeometry
