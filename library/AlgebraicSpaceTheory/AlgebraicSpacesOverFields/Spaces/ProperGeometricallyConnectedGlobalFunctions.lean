/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperGeometricallyConnectedGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Extension
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.GenericPointsFiniteComponents
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentablePresheafFieldPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SiteContainsSpec
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.ChowLemmaAffineBase
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.DegreeZero.Basic
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesFormallySmooth
public import Preliminaries.MoreOnAlgebra.CompleteLocalRing.PowerSeriesPresentation
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.GroupoidSchemes.Modules.CoherentPullbackPushforward
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.TopologiesOnSchemes.Etale.Existence
public import SchemeTheory.Varieties.ProperSectionsGeom.Basic

/-!
# Idempotent functions on a connected algebraic space

## Main results

* `AlgebraicGeometry.Space.isIdempotentElem_eq_zero_or_one_of_connectedPoints`: they are `0` and `1`

## References

* [Stacks Project, Tag 0DMY](https://stacks.math.columbia.edu/tag/0DMY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

section Chart

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

include hF in
/-- Let `F` be an algebraic space with `|F|` connected.  A global function `s` with `s² = s` is `0`
or `1`. -/
theorem isIdempotentElem_eq_zero_or_one_of_connectedPoints (hconn : ConnectedPoints B S hS F)
    (s : globalFunctions B S hS F) (hs : IsIdempotentElem s) : s = 0 ∨ s = 1 := by
  let := pointTopology B S hS F
  have hcl := isClopen_sectionSupport B S hS F hF s hs
  have hval (U : (SmallEtale B S hS F)ᵒᵖ) : IsIdempotentElem (s.val U) :=
    congrArg (fun t : globalFunctions B S hS F ↦ t.val U) hs.eq
  rcases isClopen_iff.mp hcl with h | h
  · left
    apply Subtype.ext
    funext U
    refine (Scheme.isIdempotentElem_eq_of_basicOpen _ _ (hval U)).2 fun x hx ↦ ?_
    obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS U.unop.obj.left x
    have := (mem_sectionSupport_iff B S hS F s U.unop p).mpr hx
    rw [h] at this
    exact this
  · right
    apply Subtype.ext
    funext U
    refine (Scheme.isIdempotentElem_eq_of_basicOpen _ _ (hval U)).1 fun x ↦ ?_
    obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS U.unop.obj.left x
    exact (mem_sectionSupport_iff B S hS F s U.unop p).mp (h ▸ Set.mem_univ _)

end Chart

end AlgebraicGeometry.Space
