/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedLocality/InvertibilityAlongDerivedPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ConnectivityOnABasis
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# Isomorphisms in the derived category are local for the derived pullback

## Main results

* `DCAG.Cohomology.isIso_of_isIso_derivedPullback_ofRestrict`: a morphism of `D(𝒪_X)` whose derived
  pullbacks to the members of an open cover are isomorphisms is an isomorphism.

## References

* [Stacks Project, Tag 079W](https://stacks.math.columbia.edu/tag/079W)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

universe u

namespace DCAG.Cohomology

attribute [local instance] HasDerivedCategory.standard

/-- A morphism of `D(𝒪_X)` whose derived pullbacks along the inclusions of the members of an open
cover are isomorphisms is an isomorphism. -/
theorem isIso_of_isIso_derivedPullback_ofRestrict {X : AlgebraicGeometry.RingedSpace.{u, u}}
    {ι : Type*} (U : ι → Opens X.carrier) (hU : iSup U = ⊤)
    {E F : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))} (φ : E ⟶ F)
    (h : ∀ i, IsIso ((derivedPullback (X.ofRestrict (U i).isOpenEmbedding)).map φ)) :
    IsIso φ :=
  isIso_of_isIso_jStar_mapDerivedCategory_map (structureSheafRing X) U hU φ fun i ↦
    (NatIso.isIso_map_iff
      (DerivedOpenImmersion.derivedPullbackOpenRestrictionIso X (U i)) φ).mp (h i)

end DCAG.Cohomology

end
