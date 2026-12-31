/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.Permanence
public import SchemeTheory.Divisors.ReflexiveStalk.Basic
public import SchemeTheory.Divisors.NormInvertible.Recognition
public import SchemeTheory.Descent.FlatBaseChange
public import SchemeTheory.ConstructionsOfSchemes.Constructions.ProjectiveSpaceCoordinates
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.PointsMono
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.OpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.EtaleLocalProperty
public import DerivedCategoriesInGeometry.AlgebraicSpace.WeakApproximability.OpenPushforward
public import SchemeTheory.Descent.LocalProperties.Noetherian
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.Openness.Notions

/-!
# The open subspace of an algebraic space with a given open set of points

Used in the proof of GL26 Proposition 12.8 (`prop:relatively_perfect_locus`,
`FourierMukaiTheory/Openness/Locus/RelativelyPerfect.lean`), over algebraic spaces.

The open subspace with set of points `W ⊆ |X|` is AxiomMath's `openPointsSubspace B S hS X W hW`,
and `openPointsSubspaceHom B S hS X W hW` is its inclusion in `X`, an open immersion, hence flat.
Also from AxiomMath: `openSubspaceOfPoints`, `isOpenSubspace_openSubspaceOfPoints`,
`range_pointsMap_ι_openSubspaceOfPoints`,
`noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian`, `exists_atlas_iff_forall_etale`,
`isLocallyNoetherian_isLocal_etale`, `isEtale_comp`, `pointsMap_injective_of_mono`,
`isOpenMap_pointsMap_of_isOpenImmersion`.

## Main definitions

* `openPointsSubspaceLift`: a morphism `t : Z ⟶ X` with `|t|(|Z|) ⊆ W` factors through it.

## Main results

For an algebraic space `X` and an open subset `W ⊆ |X|` (Stacks 03BZ):

* `isQuasiCompactSpace_openPointsSubspace`: for `X` Noetherian it is quasi-compact
  (Stacks 04ZF: `|X|` is a Noetherian topological space, so `W` is compact;
  `AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range`).
* `isAbsolutelyQuasiSeparated_openPointsSubspace`: for `X` quasi-separated it is quasi-separated.
* `isNoetherianSpace_openPointsSubspace`: for `X` Noetherian it is Noetherian (Stacks 03E8, 0465).
* `isOpenEmbedding_ptsMap_openPointsSubspaceHom`: `|openPointsSubspace B S hS X W hW| ⟶ |X|` is an
  open embedding (Stacks 06RV).

## References

* [GL26] Proposition 12.8.
* [Stacks Project](https://stacks.math.columbia.edu), Tags 03BZ, 03E8, 0465, 04ZF, 06RV.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.Openness

open DCAG.AlgebraicSpace

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {X : AlgebraicSpaces B S hS} (W : Set (Pts X)) (hW : IsOpen W)

/-- A morphism `t : Z ⟶ X` with `|t|(|Z|) ⊆ W` has its image in the subfunctor cut out by
`W`. -/
theorem range_le_openSubspaceOfPoints {Z : AlgebraicSpaces B S hS} (t : Z ⟶ X)
    (h : Set.range (ptsMap t) ⊆ W) :
    Subfunctor.range t.hom ≤ openSubspaceOfPoints B S hS X.1 W := by
  rintro V _ ⟨a, rfl⟩
  rw [mem_openSubspaceOfPoints_iff, ← yonedaEquiv_symm_naturality_right, pointsMap_comp,
    Set.range_comp]
  exact (Set.image_subset_range _ _).trans h

/-- A morphism `t : Z ⟶ X` with `|t|(|Z|) ⊆ W` factors through the open subspace with point set
`W` (Stacks 03BZ). -/
def openPointsSubspaceLift {Z : AlgebraicSpaces B S hS} (t : Z ⟶ X)
    (h : Set.range (ptsMap t) ⊆ W) : Z ⟶ openPointsSubspace B S hS _ W hW :=
  ObjectProperty.homMk (Subfunctor.lift t.hom (range_le_openSubspaceOfPoints W t h))

/-- If the image of `|t|` lies in the open set `W`, the morphism
`openPointsSubspaceLift W hW t h` to the open subspace of `X` with points `W`, followed by the
inclusion into `X`, is `t`. -/
theorem openPointsSubspaceLift_ι {Z : AlgebraicSpaces B S hS} (t : Z ⟶ X)
    (h : Set.range (ptsMap t) ⊆ W) : openPointsSubspaceLift W hW t h ≫
      openPointsSubspaceHom B S hS _ W hW = t :=
  ObjectProperty.hom_ext _
    (Subfunctor.lift_ι t.hom (range_le_openSubspaceOfPoints W t h))

/-- An open subspace of a Noetherian algebraic space is quasi-compact (Stacks 04ZF: `|X|` is a
Noetherian topological space; Stacks 06RV,
`AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range`). -/
theorem isQuasiCompactSpace_openPointsSubspace
    (hX : IsNoetherianSpace X) :
    IsQuasiCompactSpace B S hS (openPointsSubspace B S hS _ W hW).1 := by
  have : TopologicalSpace.NoetherianSpace (points B S hS X.1) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X.1 X.2 hX.1 hX.2.2
  refine (AlgebraicGeometry.Space.isQuasiCompactSpace_of_isCompact_range B S hS) X.2
    (isOpenSubspace_openSubspaceOfPoints B S hS X.2 W hW) ?_
  exact TopologicalSpace.NoetherianSpace.isCompact _

/-- An open subspace of a quasi-separated algebraic space is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_openPointsSubspace
    (hX : IsQuasiSeparatedSpace X) :
    IsQuasiSeparatedSpace (openPointsSubspace B S hS _ W hW) :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS
    (openPointsSubspace B S hS _ W hW).2 hX
    (isQuasiSeparated_of_mono B S hS (openSubspaceOfPoints B S hS X.1 W).ι inferInstance)

/-- **An open subspace of a Noetherian algebraic space is Noetherian**: it is quasi-compact
(`isQuasiCompactSpace_openPointsSubspace`), quasi-separated, and locally Noetherian because every
scheme étale over it is étale over `X` (Stacks 03E8, 0465; an open immersion is étale). -/
theorem isNoetherianSpace_openPointsSubspace
    (hX : IsNoetherianSpace X) :
    IsNoetherianSpace (openPointsSubspace B S hS _ W hW) :=
  ⟨isQuasiCompactSpace_openPointsSubspace W hW hX,
    isAbsolutelyQuasiSeparated_openPointsSubspace W hW hX.2.1,
    (exists_atlas_iff_forall_etale B S hS _ (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)
      (openPointsSubspace B S hS _ W hW).2).2 fun V g hg ↦
      (exists_atlas_iff_forall_etale B S hS X.1 (fun V : Scheme.{u} ↦ IsLocallyNoetherian V)
        X.2).1 hX.2.2 V (g ≫ (openPointsSubspaceHom B S hS _ W hW).hom)
        ((isEtale_iff_presheaf_of_yoneda B S hS _).1
          (isEtale_comp B S hS ((isEtale_iff_presheaf_of_yoneda B S hS g).2 hg)
            (isEtale_of_isOpenImmersion B S hS (isOpenImmersion_openPointsSubspaceHom W hW))))⟩

/-- `|openPointsSubspace B S hS X W hW| ⟶ |X|` is an open embedding (Stacks 06RV: the inclusion is a
monomorphism, so injective on points; an open immersion is open on points). -/
theorem isOpenEmbedding_ptsMap_openPointsSubspaceHom :
    Topology.IsOpenEmbedding (ptsMap (openPointsSubspaceHom B S hS _ W hW)) :=
  Topology.IsOpenEmbedding.of_continuous_injective_isOpenMap
    (continuous_pointsMap B S hS _)
    (pointsMap_injective_of_mono B S hS (openSubspaceOfPoints B S hS X.1 W).ι)
    (isOpenMap_pointsMap_of_isOpenImmersion B S hS _ (isOpenImmersion_openPointsSubspaceHom W hW))

end DCAG.Openness
