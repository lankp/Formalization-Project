/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Morphisms/FlatIsomorphismLocusOnBase.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.Morphisms.IsomorphismLocusOnBase
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Open
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiFiniteBaseChange
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.Flat.Descent

/-!
# The open locus on the base over which a flat morphism becomes surjective, or an isomorphism

Consider a commutative triangle of algebraic spaces over a scheme `S`: a morphism `f : X ⟶ Y`
together with morphisms `p : X ⟶ Z` and `q : Y ⟶ Z` such that `f ≫ q = p`. If `f` itself is
flat and locally of finite presentation and `q` is closed, there is an open subspace of `Z`
through which a morphism `Z' ⟶ Z` factors exactly when the base change of `f` along it is
surjective; if moreover `p` is locally of finite type and universally closed and `q` is
separated and locally of finite type, there is an open subspace of `Z` through which `Z' ⟶ Z`
factors exactly when the base change of `f` along it is an isomorphism.

Neither statement is a special case of Stacks 05XD, which assumes instead that `p` is flat and
locally of finite presentation and deduces flatness of the base changes of `f` only over the
flat locus of Stacks 05X3; here it is `f` that is flat, and `p` is only assumed locally of
finite type. Since `f` is flat outright that locus is all of `Z`, so neither result needs
Stacks 05X3 (`AlgebraicGeometry.Space.flatLocusOpenAndStableUnderBaseChange`) at all. The
intended instance is an `f` which is étale, hence flat and locally of finite presentation.

## Implementation notes

The surjectivity locus is the set of points of `Z` whose fibre in `|Y|` lies in the image of
`f`, cut out as an open subspace through the correspondence of Stacks 03BZ. It is open because
`q` is closed and because `f`, being flat and locally of finite presentation, is universally
open by Stacks 042S and so open on points; containment of the image of the points of `Z'` in it
is surjectivity of the base change. This is the argument of Stacks 05XC with the flat locus
`W₀` of Stacks 05XB replaced by the whole of `Z`, which is what flatness of `f` itself buys.

The isomorphism locus is the intersection of that locus with the one of Stacks 05XA, over which
the base change is a closed immersion, the intersection being formed on point sets. A
surjective flat closed immersion is an isomorphism, which is
`AlgebraicGeometry.Space.isIso_of_isClosedImmersion_of_isFlat_of_isSurjective`, and the
flatness its use needs is flatness of the base change of `f`, which here is read off from
flatness of `f` by the base-change statement for the every-étale-chart condition behind
Stacks 03XH; conversely an isomorphism is surjective, flat and a closed immersion.

No hypothesis is carried: every input is an unconditional result of the library.

## References

* [Stacks Project, Tag 03BZ](https://stacks.math.columbia.edu/tag/03BZ)
* [Stacks Project, Tag 042S](https://stacks.math.columbia.edu/tag/042S)
* [Stacks Project, Tag 05XA](https://stacks.math.columbia.edu/tag/05XA)
* [Stacks Project, Tag 05XC](https://stacks.math.columbia.edu/tag/05XC)
* [Stacks Project, Tag 05XD](https://stacks.math.columbia.edu/tag/05XD)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Flatness of a morphism of algebraic spaces over `S` is inherited by its base change along
an arbitrary morphism of presheaves: flatness of morphisms of schemes is stable under base
change and composition, holds for étale morphisms and descends along a surjective flat
morphism of sources. -/
theorem isFlat_of_isPullback_of_isAlgebraicSpace
    {W X' Y' Z' : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {a : W ⟶ Z'} {b : W ⟶ X'} {g : Z' ⟶ Y'} {f : X' ⟶ Y'}
    (sq : IsPullback a b g f) (hX' : IsAlgebraicSpace B S hS X')
    (hY' : IsAlgebraicSpace B S hS Y') (hf : IsFlat B S hS f) :
    IsFlat B S hS a :=
  holdsOnEveryEtaleChart_of_isPullback_of_descent B S hS
    AlgebraicGeometry.Flat.isStableUnderBaseChange inferInstance
    (fun i hi => by let := hi; infer_instance)
    (fun α k hα hαet hflat => by
      let := hα
      let := hαet
      let : AlgebraicGeometry.Flat α := inferInstance
      let := hflat
      exact flat_of_comp_of_surjective_flat α k)
    sq hX' hY' hf

end AlgebraicGeometry.Space

end
