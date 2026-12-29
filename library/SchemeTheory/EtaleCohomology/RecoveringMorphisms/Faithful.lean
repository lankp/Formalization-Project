/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/RecoveringMorphisms/Faithful.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.Canonical
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange

/-!
# Faithfulness of the small étale ringed topos of a scheme

Let `X` and `Y` be schemes of a big étale site `B`. A morphism `a : X ⟶ Y` induces a morphism
of small étale ringed topoi `(a_small, a_small^♯)`: the direct image is base change of étale
`Y`-schemes along `a`, read on sheaves, and the structure map pulls a global function on an
étale `V / Y` back along the projection `X ×_Y V ⟶ V`.

Stacks 04LW says that this construction is *faithful*: two morphisms `a, b : X ⟶ Y` whose
induced morphisms of ringed topoi are 2-isomorphic are equal.

The argument is the one of the source. A 2-isomorphism is in particular an isomorphism
`t : a_* ≅ b_*` of the direct-image functors. The small étale topology is subcanonical, so a
sheaf of the form `h_V` corepresents the sections of the direct image over `V`; an isomorphism
of direct images therefore comes from an isomorphism `X ×_Y V ≅ X ×_Y V` of étale `X`-schemes,
for every étale `V / Y`. Taking for `V` an open subscheme `U ⊆ Y`, both fibre products are
open subschemes of `X`, with images `a⁻¹(U)` and `b⁻¹(U)`; an isomorphism over `X` between
them forces `a⁻¹(U) = b⁻¹(U)`. Hence `a` and `b` agree on underlying topological spaces.
The compatibility of `t` with the two structure maps, read at such a `U` on a section
`s ∈ 𝒪_Y(U)`, then says that `a^♯(s)` and `b^♯(s)` agree in `𝒪_X(a⁻¹(U)) = 𝒪_X(b⁻¹(U))`,
which is the remaining half of `a = b`.

## Main definitions

* `AlgebraicGeometry.baseChangeProjection` and `AlgebraicGeometry.smallEtaleProjection` are the
  projection `X ×_Y V ⟶ V` of a base change, as a transformation of functors on the slice
  category and on the small étale site.
* `AlgebraicGeometry.structureSharp` is the structure map `a_small^♯ : 𝒪_Y ⟶ a_{small,*} 𝒪_X`
  of the small étale sites of a morphism of schemes.

## Implementation notes

The hypotheses are the *data* of a 2-isomorphism of ringed topoi, spelled out: an isomorphism
of the direct-image functors together with the commutation with the two structure maps. Nothing
is assumed about the inverse images — a morphism of ringed topoi carries an exact inverse image,
but a 2-morphism between two of them is a transformation of the direct images and an equation,
and those are what is assumed here. So a 2-isomorphism in the 2-category of ringed topoi gives
these hypotheses by taking its underlying transformation and its compatibility square, and the
conclusion `a = b` is an equality of morphisms of schemes.

Sheaves are taken with values in `Type u`, the universe of the morphisms of the small étale
site and of the sections of its structure sheaf; this is the universe in which the structure
map lives, so it is the one in which the compatibility square can be read.

The schemes are objects of a big étale site `B`, as everywhere in this chapter: the small étale
site of a scheme is only defined relative to such a choice.

## References

* [Stacks Project, Tag 04LW](https://stacks.math.columbia.edu/tag/04LW)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u})

/-- The projection `X ×_Y V ⟶ V` of a base change along `a : X ⟶ Y`, as a transformation of
the two forgetful functors of slice categories. -/
public def baseChangeProjection {X Y : B.Scheme} (a : X ⟶ Y) :
    Over.pullback a ⋙ Over.forget X ⟶ Over.forget Y :=
  Functor.whiskerRight (Over.mapPullbackAdj a).counit (Over.forget Y)

/-- The projection `X ×_Y V ⟶ V` from the base change of an étale `Y`-scheme along
`a : X ⟶ Y`, as a transformation of functors on the small étale site of `Y`. -/
public def smallEtaleProjection {X Y : B.Scheme} (a : X ⟶ Y) :
    smallEtaleBaseChange B a ⋙ SmallEtale.toScheme B X.obj X.property ⟶
      SmallEtale.toScheme B Y.obj Y.property :=
  Functor.whiskerLeft (SmallEtale.inclusion B Y.obj Y.property)
    (Functor.whiskerRight (baseChangeProjection B a) B.inclusion)

/-- The structure map `a_small^♯ : 𝒪_Y ⟶ a_{small,*} 𝒪_X` of a morphism of schemes, on the
small étale sites: at an étale `V / Y` it pulls a global function on `V` back along the
projection `X ×_Y V ⟶ V`. -/
public def structureSharp {X Y : B.Scheme} (a : X ⟶ Y) :
    SmallEtale.commRingStructureSheaf B Y.obj Y.property ⟶
      ((smallEtaleBaseChange B a).sheafPushforwardContinuous CommRingCat.{u}
          (SmallEtale.topology B Y.obj Y.property)
          (SmallEtale.topology B X.obj X.property)).obj
        (SmallEtale.commRingStructureSheaf B X.obj X.property) :=
  ⟨Functor.whiskerRight (NatTrans.op (smallEtaleProjection B a)) Scheme.Γ⟩

end AlgebraicGeometry

end
