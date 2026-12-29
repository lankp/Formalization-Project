/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SteinConnectedFibreCore.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Fibres.IdempotentExtensionApproximation
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.AssociatedSheafIsos
public import SchemeTheory.CohomologyOfSchemes.AmpleH1Vanishing.SectionsEpi
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionPoints
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CohomologyDegreeZero
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Separated
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureMapSharp
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ConormalAlgebraDegreeZero
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import SchemeTheory.TopologiesOnSchemes.CartesianOfGlobalPresentation
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentCokernels
public import Preliminaries.CommutativeAlgebra.Etale.LocalStructure
public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.ProperFlatBaseChange
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Induction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperSmallerBase
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SmallerBaseEquivalence
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChowTwistWitness
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Proper
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Support.SelfProduct
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.UniversallyClosedPermanence

/-!
# The fibres of a proper morphism to a scheme whose clopen sets descend are connected

Let `g : X ⟶ h_W` be a proper morphism from an algebraic space to the presheaf represented by a
scheme `W` of the site, and suppose that for every étale morphism `T ⟶ W` from a scheme of the
site, every open and closed set of points of `X ×_W T` is the preimage of a set of points of
`T`.  Then for every point `w ∈ W` the set-theoretic fibre `{x ∈ |X| : g(x) = w}` is
preconnected (`AlgebraicGeometry.Space.isPreconnected_fibre_of_forall_isClopen_eq_preimage`).

This is the heart of the connectedness clause of the Stein factorization of a proper morphism
of algebraic spaces, Stacks 0A1C: for the first factor `f' : X ⟶ Y'` of the Stein factorization,
`f'_*𝒪_X = 𝒪_{Y'}`, and that is exactly what makes clopen sets of points descend
(`AlgebraicGeometry.Space.exists_eq_preimage_of_isClopen_of_isIso_fSharp`).

## Implementation notes

The source proves the connectedness by absolute Noetherian approximation of the proper
algebraic space (Stacks 0A0X) and the Noetherian case through the theorem on formal functions
for algebraic spaces (Stacks 0A1B, 08B1).  Neither is available here for algebraic spaces, and
the argument below replaces them by Chow's lemma for algebraic spaces and the scheme case.

Suppose the fibre `Z` over `w` is split by two disjoint opens `u` and `v` of `|X|`.  Over an
affine open `W' ∋ w` Chow's lemma (Stacks 089J) gives a proper surjective `p : X'' ⟶ X_{W'}`
with `X''` a scheme, proper over `W'`.  The trace `C` of `u` on the scheme fibre `X''_{w}` is
open and closed.  For a proper morphism of schemes such a set extends, after an étale base change
`T' ⟶ W'` at a point `v'` over `w`, to an open and closed subset `A` of `X''_{T'}`
(`AlgebraicGeometry.exists_etale_isClopen_extension_of_isProper`, which rests on Stacks 0G7X and
00UK).  The images of `A` and of its complement under the proper surjective
`p_{T'} : X''_{T'} ⟶ X_{T'}` are closed and cover `|X_{T'}|`; they meet in a closed set not
lying over `v'`, because over `v'` membership in `A` is membership in `u` of the image in `X`.
Removing the image of that closed set from `T'` leaves an étale neighbourhood `T₂` of `v'` over
which the two images form a clopen partition of `|X_{T₂}|` with points over `v'` on both sides —
the images of the points of `Z ∩ u` and of `Z ∩ v`.  By hypothesis the partition descends to
`T₂`, which is absurd at `v'`.

## References

* [Stacks Project, Tag 0A1C](https://stacks.math.columbia.edu/tag/0A1C)
* [Stacks Project, Tag 089J](https://stacks.math.columbia.edu/tag/089J)
* [Stacks Project, Tag 0G7X](https://stacks.math.columbia.edu/tag/0G7X)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- An affine scheme locally of finite type over a scheme of the site is a scheme of the site. -/
theorem contains_spec_of_locallyOfFiniteType {Y : Scheme.{u}} (hY : B.Contains Y)
    {R : CommRingCat.{u}} (f : Spec R ⟶ Y) [LocallyOfFiniteType f] : B.Contains (Spec R) :=
  Scheme.size_lt_of_locallyOfFiniteType_of_affineCover B.aleph0_lt_cutoff
    B.cutoff_isStrongPrelimit f (fun _ : PUnit => ⟨⊤, isAffineOpen_top (Spec R)⟩) (by simp)
    ((Cardinal.mk_le_aleph0.trans (Scheme.aleph0_le_size _)).trans
      (Cardinal.self_le_power _ Cardinal.one_le_aleph0)) hY

end AlgebraicGeometry.Space

end
