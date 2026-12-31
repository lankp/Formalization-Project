/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/FinitePresentationApproximationSmall.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FieldExtensionDescent.StructureMorphismBaseChange
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.FiltrationElementarySquares
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.ClosedImmersionDescent.EventualImmersion
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.FiniteTypeOverIntegers
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientKernelPair
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.GluedEtaleQuotientLimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.RelativeFinitePresentationApproximation
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SchemeStage
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.SeparatedMorphismDescent
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeApproximation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.AlternatingCech.DiagonalComplementQuasiSeparated
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CompactRange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.LocallyCompactPoints
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.ElementaryDistinguishedSquarePushout

/-!
# Morphisms from quasi-compact spaces factor through quasi-compact opens

A morphism of algebraic spaces with quasi-compact source factors through a quasi-compact open
subspace of the target.

## Main results

* `AlgebraicGeometry.Space.exists_quasiCompact_openSubspace_factor`: a morphism from a quasi-compact
  algebraic space factors through a quasi-compact open subspace of the target.

## References

* [Stacks Project, Tag 09NS](https://stacks.math.columbia.edu/tag/09NS)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism from a quasi-compact algebraic space factors through a quasi-compact open subspace of
the target. -/
theorem exists_quasiCompact_openSubspace_factor {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) (hY : IsAlgebraicSpace B S hS Y)
    (hXqc : IsQuasiCompactSpace B S hS X) (f : X ⟶ Y) :
    ∃ V : Subfunctor Y, IsOpenSubspace B S hS V ∧ (∃ fV : X ⟶ V.toFunctor, fV ≫ V.ι = f) ∧
      IsQuasiCompactSpace B S hS V.toFunctor := by
  classical
  let := pointTopology B S hS X
  let := pointTopology B S hS Y
  have _ : CompactSpace (points B S hS X) :=
    (isQuasiCompactSpace_iff_compactSpace_points B S hS X hX).mp hXqc
  have hK : IsCompact (Set.range (pointsMap B S hS X f)) :=
    Set.image_univ ▸ isCompact_univ.image (continuous_pointsMap B S hS f)
  choose N hNo hNc hNy using fun y : points B S hS Y ↦
    ((hasBasis_nhds_isOpen_isCompact B S hS Y hY y).mem_iff.mp Filter.univ_mem).imp fun _ h ↦ h.1
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover N hNo
    (fun y _ ↦ Set.mem_iUnion.mpr ⟨y, hNy y⟩)
  let W : Set (points B S hS Y) := ⋃ i ∈ t, N i
  have hWo : IsOpen W := isOpen_biUnion fun i _ ↦ hNo i
  have hWc : IsCompact W := t.finite_toSet.isCompact_biUnion fun i _ ↦ hNc i
  let V := openSubspaceOfPoints B S hS Y W
  have hV : IsOpenSubspace B S hS V := isOpenSubspace_openSubspaceOfPoints B S hS hY W hWo
  have hrange : Set.range (pointsMap B S hS V.toFunctor V.ι) = W :=
    range_pointsMap_ι_openSubspaceOfPoints B S hS W
  exact ⟨V, hV, (factorsThrough_openSubspace_iff_points B S hS hY hX V hV f).mpr (hrange ▸ ht),
    isQuasiCompactSpace_of_isCompact_range B S hS hY hV (hrange ▸ hWc)⟩

end AlgebraicGeometry.Space

end
