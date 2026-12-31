/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingClosedSubspaces
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.FittingGeneratorOpenSubspace
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionIdealCorrespondence
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionKerIdealFibre
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionRange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealLattice
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GlobalSectionsAlgebra
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsBaseChange

/-!
# Points and ideals of closed subspaces

The ideal of a closed immersion of algebraic spaces is quasi-coherent, and its zero locus contains
the points of the closed subspace.  The points of a scheme-theoretic union of closed subspaces are
the union of their points.

## Main results

* `AlgebraicGeometry.Space.isQuasicoherentOnSite_kerIdeal_structureSharp`: the ideal
  $\ker(i^\sharp)$ of a closed immersion is quasi-coherent.
* `AlgebraicGeometry.Space.range_pointsMap_subset_idealZeroLocus_kerIdeal`:
  $|i|(|Z|) \subseteq V(\ker(i^\sharp))$.
* `AlgebraicGeometry.Space.range_pointsMap_ι_schemeTheoreticUnion`: $|Y \cup W| = |Y| \cup |W|$.
* `AlgebraicGeometry.Space.exists_closedSubspace_range_eq_iUnion`: finite unions.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 03MB, 0CYZ.
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) {Z X : AlgebraicSpaces B S hS}

/-- The ideal cutting out a closed immersion is quasi-coherent (Stacks 03MB). -/
theorem isQuasicoherentOnSite_kerIdeal_structureSharp (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    (SheafOfModules.kerIdeal
      (structureSharp B S hS i)).toSheafOfModules.IsQuasicoherentOnSite := by
  have h := ((closedImmersion_quasicoherentIdeal_correspondence B S hS X).1 i hi).2.2.2
  rwa [ker_pushforwardStructureProjection] at h

/-- The point set of a closed immersion lies in the zero locus of the ideal cutting it out. -/
theorem range_pointsMap_subset_idealZeroLocus_kerIdeal (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    Set.range (pointsMap B S hS Z.1 i.hom) ⊆
      idealZeroLocus B S hS X (SheafOfModules.kerIdeal (structureSharp B S hS i)) := by
  rintro _ ⟨z, rfl⟩
  refine (mem_idealZeroLocus_iff B S hS X _ _).2 fun V hV ⟨y, hy⟩ ↦ ?_
  have h₁ := (mem_kerIdeal_structureSharp_iff B S hS i hi.rep V 1).1 (hV.ge trivial)
  have := Scheme.isEmpty_of_one_eq_zero ((map_one _).symm.trans h₁)
  have hy' : y ∈ pointsMap B S hS _ V.1.hom ⁻¹' Set.range (pointsMap B S hS Z.1 i.hom) :=
    ⟨z, hy.symm⟩
  rw [preimage_range_pointsMap_eq_range_pointsMap_snd B S hS hi.rep V.1.hom] at hy'
  obtain ⟨w, -⟩ := hy'
  exact isEmptyElim (pointsToScheme B S hS _ w)

/-- **The points of a scheme-theoretic union** of two closed subspaces are the union of their
points: the ideal of the union is the intersection of the two ideals (Stacks 0CYZ). -/
theorem range_pointsMap_ι_schemeTheoreticUnion (X : AlgebraicSpaces B S hS)
    (Y W : ClosedSubspaces B S hS X.1) :
    Set.range (pointsMap B S hS (schemeTheoreticUnion B S hS X.1 X.2 Y W).1.toFunctor
        (schemeTheoreticUnion B S hS X.1 X.2 Y W).1.ι) =
      Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) ∪
        Set.range (pointsMap B S hS W.1.toFunctor W.1.ι) := by
  simp only [range_pointsMap_ι_eq_idealZeroLocus, definingIdealSheaf_schemeTheoreticUnion]
  refine Set.Subset.antisymm (fun x hx ↦ ?_) (Set.union_subset
    (idealZeroLocus_antitone B S hS X inf_le_left) (idealZeroLocus_antitone B S hS X inf_le_right))
  by_contra h
  rw [Set.mem_union, not_or] at h
  obtain ⟨V, hV, y, rfl⟩ := not_not.1 h.1
  obtain ⟨V', g, hV', y', rfl⟩ :=
    (mem_idealUnitLocus_iff_exists_over B S hS X _ V y).1 (not_not.1 h.2)
  refine hx ⟨V', eq_top_iff.2 fun a ha ↦ ?_, y', ?_⟩
  · exact ⟨(SheafOfModules.Submodule.unit_obj_eq_top_of_map _ g.op hV).ge ha, hV'.ge ha⟩
  · exact (pointsMap_chart_hom B S hS X.1 g y').symm

/-- The image of a closed immersion, as a closed subspace, has the points of the image. -/
theorem range_pointsMap_ι_closedSubspaceOfIsClosedImmersion (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) :
    Set.range (pointsMap B S hS (closedSubspaceOfIsClosedImmersion B S hS i hi).1.toFunctor
        (closedSubspaceOfIsClosedImmersion B S hS i hi).1.ι) =
      Set.range (pointsMap B S hS Z.1 i.hom) :=
  have := mono_of_isClosedImmersion B S hS i.hom hi
  range_pointsMap_ι_range B S hS i.hom

/-- **A finite union of closed subspaces**: for finitely many (at least one) closed subspaces of an
algebraic space there is a closed subspace containing them all whose points are the union of
theirs (their scheme-theoretic union). -/
theorem exists_closedSubspace_range_eq_iUnion (X : AlgebraicSpaces B S hS) (n : ℕ)
    (W : Fin (n + 1) → ClosedSubspaces B S hS X.1) :
    ∃ Y : ClosedSubspaces B S hS X.1, (∀ r, (W r).1 ≤ Y.1) ∧
      Set.range (pointsMap B S hS Y.1.toFunctor Y.1.ι) =
        ⋃ r, Set.range (pointsMap B S hS (W r).1.toFunctor (W r).1.ι) := by
  induction n with
  | zero =>
    refine ⟨W 0, fun r ↦ ?_, ?_⟩
    · rw [Fin.fin_one_eq_zero r]
    · refine Set.Subset.antisymm (Set.subset_iUnion_of_subset 0 subset_rfl)
        (Set.iUnion_subset fun r ↦ ?_)
      rw [Fin.fin_one_eq_zero r]
  | succ n ih =>
    obtain ⟨Y, hY, hYr⟩ := ih fun r ↦ W r.castSucc
    refine ⟨schemeTheoreticUnion B S hS X.1 X.2 Y (W (Fin.last _)), fun r ↦ ?_, ?_⟩
    · induction r using Fin.lastCases with
      | last => exact le_schemeTheoreticUnion_right B S hS X.2 Y _
      | cast r => exact (hY r).trans (le_schemeTheoreticUnion_left B S hS X.2 Y _)
    · rw [range_pointsMap_ι_schemeTheoreticUnion, hYr]
      ext x
      simp only [Set.mem_union, Set.mem_iUnion, Fin.exists_fin_succ']

end AlgebraicGeometry.Space
