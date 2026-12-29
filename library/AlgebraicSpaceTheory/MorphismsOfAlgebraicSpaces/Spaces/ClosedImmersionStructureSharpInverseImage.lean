/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionStructureSharpInverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionChartBaseChangeDense
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionStructureMap
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.SheafOfDifferentials
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePullback
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafOfDifferentialsComp

/-!
# The inverse-image form of the structure map of a closed immersion is locally surjective

Let `f : X ⟶ Y` be a closed immersion of algebraic spaces over a scheme `S`.  The surjectivity
clause of [Stacks Project, Tag 03MB] says that the structure map `f^♯ : 𝒪_Y ⟶ f_*𝒪_X` is locally
surjective on the small étale site of `Y`; that is
`AlgebraicGeometry.Space.isLocallySurjective_structureSharp`.  This file proves the same for the
*inverse-image* form `f^♯ : f^{-1}𝒪_Y ⟶ 𝒪_X` on the small étale site of `X`.

The two forms are adjunct: the transpose of the inverse-image form along `f^{-1} ⊣ f_*` is the
direct-image form, and the transpose is the unit of the adjunction followed by the direct image
of the inverse-image form.  The direct-image form is an epimorphism, so the direct image of the
inverse-image form is one too, being the second factor of an epimorphism; and for a closed
immersion the direct image is fully faithful by [Stacks Project, Tag 04E5], part (1), so it is
faithful and therefore reflects epimorphisms.  On a site with sheafification an epimorphism of
sheaves of sets is locally surjective, which closes the circle.

This is the hypothesis `hsharp` carried by the statements of
`StacksFrontier/AlgebraicGeometry/Spaces/SheafOfDifferentialsImmersion.lean` and
`StacksFrontier/AlgebraicGeometry/Spaces/ConormalSequenceDifferentialsEpi.lean`, discharged for a
closed immersion.  Those statements quantify the hypothesis over all *immersions*, which this
file does not reach: the reduction of an immersion to a closed immersion is Stacks 04CE and
06EC, which this development does not carry — the same gap the implementation notes of
`StacksFrontier/AlgebraicGeometry/Spaces/ConormalModule.lean` record.

## Main results

* `AlgebraicGeometry.Space.isLocallySurjective_structureSharpSet`: the direct-image form of the
  structure map is locally surjective on underlying sheaves of sets.

## Implementation notes

**Why local surjectivity is transported by hand between coefficient categories.**  A morphism
of sheaves valued in a concrete category is locally surjective when the image sieve of each
section is covering, and the image sieve only sees the underlying function.  The structure maps
of sheaves of commutative rings, of rings and of sets at the same morphism of algebraic spaces
have the same components, so each local surjectivity statement is the other one with the
coefficient category changed, and the transport is `CategoryTheory.Presheaf.imageSieve_mem`
applied to the same section.  This is the pattern of
`DCAG.Sites.isLocallySurjective_addGroupSheafMap` in
`library/AlgebraicSpaceTheory/MoreOnMorphismsOfSpaces/Spaces/LiftDifferenceDescent.lean`.

**Why the argument runs through epimorphisms and not through covers.**  A direct proof would
choose, for a chart `V` of `X` and a section of `𝒪_X` over it, a cover of `V` by charts base
changed from `Y` on which the section lifts — that is, it would redo the cover-density argument
of [Stacks Project, Tag 04E5].  Taking epimorphisms instead uses that argument once, in the
shape in which this development already has it:
`AlgebraicGeometry.Space.fullyFaithfulSmallEtalePushforwardOfIsClosedImmersion`.  Reflecting the
epimorphism along the faithful direct image is what replaces the choice of cover; the unit of
the adjunction is used only to exhibit the direct-image form as a composite, by
`CategoryTheory.Adjunction.homEquiv_unit`.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [Stacks Project, Tag 04E5](https://stacks.math.columbia.edu/tag/04E5)
* [Stacks Project, Tag 05Z9](https://stacks.math.columbia.edu/tag/05Z9)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    {X Y : AlgebraicSpaces B S hS}

/-- **The direct-image form of the structure map of a closed immersion is locally surjective on
underlying sheaves of sets.**  Local surjectivity only sees the underlying function, so this is
the surjectivity clause of [Stacks Project, Tag 03MB],
`AlgebraicGeometry.Space.isLocallySurjective_structureSharp`, with the ring operations
forgotten. -/
theorem isLocallySurjective_structureSharpSet (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) :
    Sheaf.IsLocallySurjective (structureSharpSet B S hS f) :=
  have := isLocallySurjective_structureSharp B S hS f hf
  { imageSieve_mem := fun {_V} y =>
      Presheaf.imageSieve_mem (SmallEtale.topology B S hS Y.1)
        (structureSharp B S hS f).hom y }

/-- The direct-image form of the structure map of a closed immersion is an epimorphism of
sheaves of sets. -/
theorem epi_structureSharpSet (f : X ⟶ Y) (hf : IsClosedImmersion B S hS f.hom) :
    Epi (structureSharpSet B S hS f) :=
  have := isLocallySurjective_structureSharpSet B S hS f hf
  inferInstance

end AlgebraicGeometry.Space

end
