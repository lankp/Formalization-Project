/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.ApproximationSteps
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.LocallyNoetherianFiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.QuasiCompactSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePermanence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.NoetherianSpaces
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceCorrespondence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.OpenSubspaceGeneralizations
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction

/-!
# Immersions into a Noetherian algebraic space are quasi-compact

## Main results

* `AlgebraicGeometry.Space.isQuasiCompactSpace_of_isImmersion_of_isNoetherian`: the source of an
  immersion into a Noetherian algebraic space is quasi-compact.
* `AlgebraicGeometry.Space.isQuasiCompact_of_isImmersion_of_isNoetherian`: such an immersion is
  quasi-compact.
* `AlgebraicGeometry.Space.isQuasiCompact_ι_of_isNoetherian`: the case of an open subspace.

## References

* [Stacks Project, Tag 04ZF](https://stacks.math.columbia.edu/tag/04ZF)
* [Stacks Project, Tag 073B](https://stacks.math.columbia.edu/tag/073B)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] pointTopology

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The source of an immersion into a Noetherian algebraic space is quasi-compact. -/
theorem isQuasiCompactSpace_of_isImmersion_of_isNoetherian
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hN : IsNoetherian B S hS X) (i : Y ⟶ X)
    (hi : IsImmersion B S hS i) :
    IsQuasiCompactSpace B S hS Y := by
  have hXnoeth : NoetherianSpace (points B S hS X) :=
    noetherianSpace_of_isQuasiCompact_of_isLocallyNoetherian B S hS X hX hN.1 hN.2.2
  have hYnoeth : NoetherianSpace (points B S hS Y) :=
    (isEmbedding_pointsMap_of_isImmersion B S hS hX i hi).isInducing.noetherianSpace
  exact (isQuasiCompactSpace_iff_compactSpace_points B S hS Y hY).mpr
    (NoetherianSpace.compactSpace _)

/-- An immersion into a Noetherian algebraic space is quasi-compact. -/
theorem isQuasiCompact_of_isImmersion_of_isNoetherian
    {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAlgebraicSpace B S hS Y) (hN : IsNoetherian B S hS X) (i : Y ⟶ X)
    (hi : IsImmersion B S hS i) :
    IsQuasiCompact B S hS i :=
  isQuasiCompact_of_isQuasiCompactSpace B S hS hX hN.2.1
    (isQuasiCompactSpace_of_isImmersion_of_isNoetherian B S hS hX hY hN i hi) i

/-- The inclusion of an open subspace of a Noetherian algebraic space is quasi-compact. -/
theorem isQuasiCompact_ι_of_isNoetherian
    {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)
    (hN : IsNoetherian B S hS X) {O : Subfunctor X} (hO : IsOpenSubspace B S hS O) :
    IsQuasiCompact B S hS O.ι :=
  isQuasiCompact_of_isImmersion_of_isNoetherian B S hS hX hO.1 hN O.ι
    (isImmersion_of_isOpenImmersion B S hS hO.2)

end AlgebraicGeometry.Space
