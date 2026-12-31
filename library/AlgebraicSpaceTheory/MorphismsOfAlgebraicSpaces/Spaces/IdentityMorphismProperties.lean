/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdentityMorphismProperties.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import SchemeTheory.Descent.EtaleLocal.FinitePresentationLocalAtSource

/-!
# Properties of the identity

The identity of an algebraic space is flat and locally of finite presentation.

## References

* [Stacks Project, Tag 03ML](https://stacks.math.columbia.edu/tag/03ML)
* [Stacks Project, Tag 03MJ](https://stacks.math.columbia.edu/tag/03MJ)
* [Stacks Project, Tag 03XP](https://stacks.math.columbia.edu/tag/03XP)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The identity of an algebraic space is flat. -/
theorem isFlat_id {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) : IsFlat B S hS (𝟙 X) := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@_root_.AlgebraicGeometry.Flat.{u} : MorphismProperty Scheme.{u})
    Flat.isEtaleLocalOnSourceAndTarget hX hX (𝟙 X)).mpr ?_
  refine ⟨U, U, a, a, 𝟙 U, haEtale, haEtale, haSurj, by simp, ?_⟩
  simp only [CategoryTheory.Functor.map_id]
  infer_instance

/-- The identity of an algebraic space is locally of finite presentation. -/
theorem isLocallyOfFinitePresentation_id {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (hX : IsAlgebraicSpace B S hS X) : IsLocallyOfFinitePresentation B S hS (𝟙 X) := by
  obtain ⟨U, a, haSurj, haEtale⟩ := hX.exists_atlas
  refine (holdsOnEveryEtaleChart_iff_surjectiveChart B S hS
    (@AlgebraicGeometry.LocallyOfFinitePresentation.{u} : MorphismProperty Scheme.{u})
    LocallyOfFinitePresentation.isEtaleLocalOnSourceAndTarget hX hX (𝟙 X)).mpr ?_
  refine ⟨U, U, a, a, 𝟙 U, haEtale, haEtale, haSurj, by simp, ?_⟩
  simp only [CategoryTheory.Functor.map_id]
  infer_instance

end AlgebraicGeometry.Space

end
