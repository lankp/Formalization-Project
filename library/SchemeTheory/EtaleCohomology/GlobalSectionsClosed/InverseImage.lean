/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/GlobalSectionsClosed/InverseImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.Sites.AffineEtale
public import Preliminaries.Tags.StacksAttribute

/-!
# Base change and inverse image for the small étale site

A morphism of schemes `f : X ⟶ Y` does not usually induce a functor on small étale sites in the
naive direction: an étale `X`-scheme is not an étale `Y`-scheme. What it does induce is base
change, `smallEtaleBaseChange f : Y.Etale ⥤ X.Etale`, sending an étale `Y`-scheme `W` to
`W ×_Y X`; this is the underlying site functor of the geometric morphism
`f_small : X_étale ⟶ Y_étale`, and it runs opposite to the morphism of topoi. The inverse-image
functor `smallEtaleInverseImage f` on sheaves of types is then the left Kan extension along the
opposite of base change, followed by sheafification — the standard presentation of `f^{-1}` as a
left adjoint built from a site functor.

Base change preserves the final object: `W = Y` pulls back to `Y ×_Y X ≅ X`. This is recorded
here as `isTerminalSmallEtaleBaseChangeObj`, because it is what makes the comparison map on
global sections canonical: the morphism in `X.Etale` from the final object to the base change of
the final object of `Y.Etale` exists and is unique, so there is no choice to be made.

## Main definitions

* `DCAG.EtaleCohomology.smallEtaleBaseChange` — base change between small étale sites, the
  functor `V/Y ↦ X ×_Y V/X` of Tag 04I1.

## References

* [Stacks Project, Tag 0A0C](https://stacks.math.columbia.edu/tag/0A0C)
* [Stacks Project, Tag 03XB](https://stacks.math.columbia.edu/tag/03XB)
* [Stacks Project, Tag 04I1](https://stacks.math.columbia.edu/tag/04I1)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u v

namespace DCAG.EtaleCohomology

/-- Base change along `f : X ⟶ Y`, as a functor from the small étale site of `Y` to that of
`X`: an étale scheme `W` over `Y` is sent to the fibre product `W ×_Y X`, which is étale over
`X` because étale morphisms are stable under base change. This is the functor
`u : Y_étale → X_étale, V/Y ↦ X ×_Y V/X` of Tag 04I1, with the fibre product written in the
other order (see `smallEtaleBaseChangeObjIso`). -/
@[stacks 04I1]
public def smallEtaleBaseChange {X Y : Scheme.{u}} (f : X ⟶ Y) : Y.Etale ⥤ X.Etale :=
  letI : MorphismProperty.HasPullbacksAlong
      (@Etale : MorphismProperty Scheme.{u}) f := ⟨fun _ _ ↦ inferInstance⟩
  letI : MorphismProperty.IsStableUnderBaseChangeAlong
      (@Etale : MorphismProperty Scheme.{u}) f :=
    ⟨fun pb hg ↦ MorphismProperty.IsStableUnderBaseChange.of_isPullback pb hg⟩
  MorphismProperty.Over.pullback (@Etale : MorphismProperty Scheme.{u}) ⊤ f

end DCAG.EtaleCohomology
