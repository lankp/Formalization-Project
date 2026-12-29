/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Topologies/Etale/SmallToBigTopos.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms

/-!
# The small étale topos inside a big étale topos

For a morphism `f : T ⟶ S` in a big étale site, postcomposition with `f` sends the small étale
category of `T` into the big étale category over `S`. This functor is both continuous and
cocontinuous, so it induces a morphism of topoi

`i_f : Sh(T_ét) ⟶ Sh((Sch/S)_ét)`

whose inverse image is simply restriction along the functor. Because the functor also preserves
fibre products and equalizers, the inverse image has in addition a *left* adjoint `i_{f,!}`,
itself left exact.

## Main results

* `CategoryTheory.Functor.sheafPullbackCocontinuousIsoSheafPushforwardContinuous` — the formula
  identifying inverse image with restriction.

## Implementation notes

The morphism of topoi is assembled from the general construction for a cocontinuous functor,
and continuity is recorded separately because it is what identifies inverse image with
restriction and what makes the lower shriek exist. The displayed formula on sections is then
the general isomorphism of inverse image with restriction along a functor that is both
continuous and cocontinuous; stating it that way retains naturality in both the sheaf and the
small étale object.

Cocontinuity is the substantive half. A covering of the image object pulls back to a covering
of the source because an object of the big étale category over `S` lying over an object of the
small étale category of `T` is itself étale over `T` — the structure morphisms compose, and
étale morphisms are closed under composition and cancellable on the left. The precoverage
identifications `*_precoverage_eq_comap` are what let this be checked at the level of
precoverages rather than of generated topologies, and the two injectivity lemmas for presieves
transported along the fully faithful inclusions are what make those identifications
well-posed.

Left exactness of the lower shriek comes from preservation of fibre products and equalizers by
the functor itself, which holds because the small étale category has a final object and fibre
products, and the slice forgetful functor preserves connected limits.

## References

* [Stacks Project, Lemma 34.4.3 (Tag 021F)](https://stacks.math.columbia.edu/tag/021F)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

variable (B : AlgebraicGeometry.BigEtaleSite.{u}) (T S : B.Scheme) (f : T ⟶ S)

include f

private instance smallEtale_hasBinaryProducts :
    HasBinaryProducts (SmallEtale B T.obj T.property) :=
  hasBinaryProducts_of_hasTerminal_and_pullbacks _

private instance smallEtale_hasEqualizers :
    HasEqualizers (SmallEtale B T.obj T.property) :=
  hasEqualizers_of_hasPullbacks_and_binary_products

private instance smallEtaleInclusion_preservesTerminalShape :
    PreservesLimitsOfShape (Discrete PEmpty.{1})
      (SmallEtale.inclusion B T.obj T.property) :=
  preservesLimitsOfShape_pempty_of_preservesTerminal _

private instance smallEtaleInclusion_preservesBinaryProducts :
    PreservesLimitsOfShape (Discrete WalkingPair)
      (SmallEtale.inclusion B T.obj T.property) :=
  preservesBinaryProducts_of_preservesTerminal_and_pullbacks _

private instance smallEtaleInclusion_preservesEqualizers :
    PreservesLimitsOfShape WalkingParallelPair
      (SmallEtale.inclusion B T.obj T.property) :=
  preservesEqualizers_of_preservesPullbacks_and_binaryProducts _

private instance overMap_preservesLimitsOfConnectedShape
    (I : Type*) [SmallCategory I] [IsConnected I]
    [HasLimitsOfShape I (Over (B.obj T.obj T.property))]
    [HasLimitsOfShape I (Over (B.obj S.obj S.property))] :
    PreservesLimitsOfShape I (Over.map f) := by
  have h : PreservesLimitsOfShape I
      ((Over.map f) ⋙ Over.forget (B.obj S.obj S.property)) := by
    rw [Over.mapForget_eq]
    infer_instance
  exact preservesLimitsOfShape_of_reflects_of_preserves _
    (Over.forget (B.obj S.obj S.property))

end AlgebraicGeometry
