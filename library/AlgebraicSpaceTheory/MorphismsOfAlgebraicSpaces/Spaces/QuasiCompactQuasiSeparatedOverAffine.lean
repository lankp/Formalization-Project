/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiCompactQuasiSeparatedOverAffine.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Decent
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.Reasonable
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.OpenSubspaceImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.DenseSchematicLocusEquivalence
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FactorThroughOpenSubspace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ZariskiCoveringPoints
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.ConditionComparisons
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Affine

/-!
# Finiteness conditions over an affine algebraic space

An affine algebraic space is quasi-separated. The source of a quasi-compact morphism to an affine
algebraic space is quasi-compact, and the source of a quasi-separated one is quasi-separated.

## References

* [Stacks Project, Tag 03BS](https://stacks.math.columbia.edu/tag/03BS)
* [Stacks Project, Tag 03E3](https://stacks.math.columbia.edu/tag/03E3)
* [Stacks Project, Tag 03HE](https://stacks.math.columbia.edu/tag/03HE)
* [Stacks Project, Tag 03HL](https://stacks.math.columbia.edu/tag/03HL)
* [Stacks Project, Tag 03JX](https://stacks.math.columbia.edu/tag/03JX)
* [Stacks Project, Tag 04ZH](https://stacks.math.columbia.edu/tag/04ZH)
* [Stacks Project, Tag 073E](https://stacks.math.columbia.edu/tag/073E)
* [Stacks Project, Tag 073K](https://stacks.math.columbia.edu/tag/073K)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- An affine algebraic space is quasi-separated. -/
theorem IsAffineSpace.isAbsolutelyQuasiSeparated
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (h : IsAffineSpace B S hS F) :
    IsAbsolutelyQuasiSeparated B S hS F := by
  obtain ⟨T, hT, ⟨e⟩⟩ := h
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj T) := hT
  exact isAbsolutelyQuasiSeparated_of_isQuasiSeparatedScheme B S hS F
    ⟨T, inferInstance, ⟨Functor.representableByEquiv.symm e.symm⟩⟩

variable {X Y : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- Let `X ⟶ Y` be quasi-compact and `Y` affine. Then `X` is quasi-compact. -/
theorem isQuasiCompactSpace_of_isQuasiCompact_of_isAffineSpace (f : X ⟶ Y)
    (hY : IsAffineSpace B S hS Y) (hf : IsQuasiCompact B S hS f) :
    IsQuasiCompactSpace B S hS X := by
  have _ : IsIso (pullback.snd (𝟙 Y) f) := inferInstance
  exact (hf Y hY.isAlgebraicSpace hY.isQuasiCompactSpace (𝟙 Y)).of_iso B S hS
    (asIso (pullback.snd (𝟙 Y) f))

/-- Let `X ⟶ Y` be quasi-separated and `Y` affine. Then `X` is quasi-separated. -/
theorem isAbsolutelyQuasiSeparated_of_isQuasiSeparated_of_isAffineSpace
    (f : X ⟶ Y) (hX : IsAlgebraicSpace B S hS X)
    (hY : IsAffineSpace B S hS Y) (hf : IsQuasiSeparated B S hS f) :
    IsAbsolutelyQuasiSeparated B S hS X :=
  isAbsolutelyQuasiSeparated_of_isQuasiSeparated B S hS hX
    (IsAffineSpace.isAbsolutelyQuasiSeparated B S hS hY) hf

end AlgebraicGeometry.Space

end
