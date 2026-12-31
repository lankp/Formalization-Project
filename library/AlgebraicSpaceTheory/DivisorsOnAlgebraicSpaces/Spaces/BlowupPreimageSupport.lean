/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupPreimageSupport.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules; docstrings.
-/
module

public import AlgebraicSpaceTheory.ChowGroupsOfSpaces.Spaces.Chow.PreimagePointSet
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.AdmissibleBlowupDominating
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupIsomorphismOffCentre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.EtaleLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.RelativeDimension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Chow.IntegralClosedSubspaceMaps
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Flat
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Etale

/-!
# The points of a closed subspace with given inverse image under a blowup

Let `b : X' ⟶ X` be the blowup of an algebraic space in a closed subspace `Z`, with exceptional
divisor `E`, and let `W ⊆ X` be a closed subspace with inverse image `Z' + dE`.  Then every point of
`W` lies in `|Z| ∪ |b|(|Z'|)`.  This is the statement on supports in the proof of Stacks 0860.

## Main results

* `AlgebraicGeometry.Space.subspacePointSet_subset_union_image_of_preimage_eq`: the inclusion
  `|W| ⊆ |Z| ∪ |b|(|Z'|)`.

## References

* [Stacks Project, Tag 0860](https://stacks.math.columbia.edu/tag/0860)
* [Stacks Project, Tag 085T](https://stacks.math.columbia.edu/tag/085T)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
variable {X X' : AlgebraicSpaces B S hS}

/-- Let `b : X' ⟶ X` be the blowup of `X` in `Z` with exceptional divisor `E`, and `W ⊆ X` a closed
subspace with `b⁻¹(W) = Z' + dE`.  Then `|W| ⊆ |Z| ∪ |b|(|Z'|)`. -/
theorem subspacePointSet_subset_union_image_of_preimage_eq
    {Z : ClosedSubspaces B S hS X.1} {b : X' ⟶ X} (hb : IsBlowupAlong B S hS Z b)
    (Z' : ClosedSubspaces B S hS X'.1) (W : ClosedSubspaces B S hS X.1) (d : ℕ)
    (hWpre : preimageClosedSubspace b W =
      sumClosedSubspacesList X' (fun _ : Unit ↦ preimageClosedSubspace b Z) Z'
        (List.replicate d ())) :
    subspacePointSet B S hS X.1 W.1 ⊆
      subspacePointSet B S hS X.1 Z.1 ∪
        pointsMap B S hS X'.1 b.hom '' subspacePointSet B S hS X'.1 Z'.1 := by
  intro x hxW
  by_cases hxZ : x ∈ subspacePointSet B S hS X.1 Z.1
  · exact Or.inl hxZ
  obtain ⟨u, hu⟩ : x ∈ subspacePointSet B S hS X.1
      (openComplementOfClosedSubspace B S hS X Z).1 := by
    rwa [subspacePointSet_openComplement]
  have := isIso_fromPreimage_openComplement hb
  obtain ⟨v, hv⟩ := pointsMap_surjective_of_isIso B S hS
    ((openComplementOfClosedSubspace B S hS X Z).1.fromPreimage b.hom) u
  set x' := pointsMap B S hS _
    ((openComplementOfClosedSubspace B S hS X Z).1.preimage b.hom).ι v with hx'
  have hbx' : pointsMap B S hS X'.1 b.hom x' = x := by
    rw [hx', ← hu, ← hv, ← pointsMap_comp_apply, ← pointsMap_comp_apply,
      Subfunctor.fromPreimage_ι]
  have mem_preimage (T : ClosedSubspaces B S hS X.1) :
      x' ∈ subspacePointSet B S hS X'.1 (preimageClosedSubspace b T).1 ↔
        x ∈ subspacePointSet B S hS X.1 T.1 := by
    rw [← hbx']
    exact Set.ext_iff.1 (subspacePointSet_preimage B S hS b.hom T.1) x'
  by_cases hx'Z' : x' ∈ subspacePointSet B S hS X'.1 Z'.1
  · exact Or.inr ⟨x', hx'Z', hbx'⟩
  · exact absurd (hWpre ▸ (mem_preimage W).2 hxW) (Set.disjoint_singleton_left.1
      (disjoint_subspacePointSet_sumClosedSubspacesList X' _ Z' {x'}
        (Set.disjoint_singleton_left.2 hx'Z')
        (fun _ ↦ Set.disjoint_singleton_left.2 (mt (mem_preimage Z).1 hxZ)) _))

end AlgebraicGeometry.Space

end
