/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ProperGeometricallyConnectedGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.ProperSectionsGeom.ReducedSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.GeometricallyConnected
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RestrictSmallerBase
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PrimeResidueFieldSite
public import Mathlib.Data.List.TFAE
public import Mathlib.FieldTheory.PurelyInseparable.AdjoinPthRoots
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import Mathlib.SetTheory.Cardinal.ENat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EtaleSiteOfFppfSite
public import SchemeTheory.Varieties.Geometrically.Reduced
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.FieldTheory.IsPerfectClosure
public import SchemeTheory.Varieties.Geometrically.ReducedBaseChange
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Basic
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteAffineProper
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.PointsOfFibresCardinality
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.QuasiCompactMonomorphicPoint
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.QuasiCompact
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.PointsAndCoverings.ChangeOfBaseScheme
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactAffineMorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresentable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactComposition
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.QuasiCompactPointsConditions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSurjection
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.AlgebraicSpacesOverFields.Spaces.IntegralSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.UnibranchCriteria
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Fibres.ConnectedNeighborhoods
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperPermanence
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.PropertiesOfSchemes.CoherentFinite.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCoherenceWitness.ChowStalk
public import SchemeTheory.CohomologyOfSchemes.ProperCoherentImage.Devissage
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.Algebra.Category.Ring.Constructions
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSite
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.AffineDiagonal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import Mathlib.CategoryTheory.Sites.CoversTop.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleModelCoveringSet
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Surjective
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedGlobalFunctions
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SurjectiveFpqcLocalAtTarget
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.GlobalFunctionsAtlas
public import AlgebraicSpaceTheory.TopologiesOnAlgebraicSpaces.Spaces.Topologies.PhCoveringProperSurjective
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase

/-!
# Global functions of a proper, geometrically reduced and connected algebraic space

Let `X` be a proper algebraic space over a field `k` which is geometrically reduced and
geometrically connected. Then `k = H⁰(X, 𝒪_X)`: the canonical map from `k` to the ring of global
regular functions of `X` is bijective. This is the case of [Stacks, Tag 0DMY] used in the proof
of [Stacks, Tag 0E0S], and it is proved here without the finiteness of cohomology of proper
algebraic spaces ([Stacks, Tag 08AS]).

Over an algebraically closed field `K`, Chow's lemma ([Stacks, Tag 089J]) gives a proper
surjection `X' ⟶ X_K` from a scheme proper over `K`. Pullback of global functions along it is
injective because `X_K` is reduced, so `Γ(X_K)` embeds into the finite dimensional `Γ(X')`
([Stacks, Tag 0BUG] (1)); being reduced, finite dimensional and without nontrivial idempotents
(as `|X_K|` is connected), it is `K`. To descend to `k` one base changes to an algebraic closure
`K` of `k` and reads a global function on an affine étale chart `W` of `X` and on its base change
`W_K = W ×_k K`: an element of `Γ(W)` which becomes a constant of `K` in `Γ(W) ⊗_k K` is a
constant of `k`.

## Implementation notes

Base change to a field `K` is restriction along the localization functor, so the fields quantified
over are those whose spectrum lies in the chosen big fppf site; the algebraic closure of `k` does
(`AlgebraicGeometry.BigFppfSite.contains_spec_algebraicClosure`). No declaration here carries a
Stacks attribute: Tag 0DMY asserts more (finite dimensionality and the componentwise splitting for
every proper `X`), and Tag 0E0S is the relative statement this feeds.

## References

* [Stacks Project, Tag 0DMY](https://stacks.math.columbia.edu/tag/0DMY)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
* [Stacks Project, Tag 0BUG](https://stacks.math.columbia.edu/tag/0BUG)
* [Stacks Project, Tag 0E0S](https://stacks.math.columbia.edu/tag/0E0S)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

section Chart

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

include hF in
/-- On an algebraic space whose point space is connected, every idempotent global function is
`0` or `1`: its support is clopen, hence empty or everything, and an idempotent function on a
scheme with empty, respectively full, basic open is `0`, respectively `1`. -/
theorem isIdempotentElem_eq_zero_or_one_of_connectedPoints (hconn : ConnectedPoints B S hS F)
    (s : globalFunctions B S hS F) (hs : IsIdempotentElem s) : s = 0 ∨ s = 1 := by
  let := pointTopology B S hS F
  have hcl := isClopen_sectionSupport B S hS F hF s hs
  have hval (U : (SmallEtale B S hS F)ᵒᵖ) : IsIdempotentElem (s.val U) :=
    congrArg (fun t : globalFunctions B S hS F => t.val U) hs.eq
  rcases isClopen_iff.mp hcl with h | h
  · left
    apply Subtype.ext
    funext U
    refine (Scheme.isIdempotentElem_eq_of_basicOpen _ _ (hval U)).2 fun x hx => ?_
    obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS U.unop.obj.left x
    have := (mem_sectionSupport_iff B S hS F s U.unop p).mpr hx
    rw [h] at this
    exact this
  · right
    apply Subtype.ext
    funext U
    refine (Scheme.isIdempotentElem_eq_of_basicOpen _ _ (hval U)).1 fun x => ?_
    obtain ⟨p, rfl⟩ := surjective_pointsToScheme B S hS U.unop.obj.left x
    exact (mem_sectionSupport_iff B S hS F s U.unop p).mp (h ▸ Set.mem_univ _)

end Chart

end AlgebraicGeometry.Space

end
