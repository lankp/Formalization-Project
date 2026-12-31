/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasiSeparatedCriteria.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Diagonal
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Immersions
public import AlgebraicSpaceTheory.Bootstrap.Spaces.Groupoids.RepresentableByAlgebraicSpaces
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartLocality
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteType
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.MapDescent
public import Mathlib.CategoryTheory.Limits.FunctorCategory.Shapes.Pullbacks
public import Preliminaries.CommutativeAlgebra.Flat.Nilpotent
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.Descent.FpqcQuasiFinite
public import SchemeTheory.Descent.SchemeProperty.FpqcLocal
public import SchemeTheory.MorphismsOfSchemes.Descent.Germs.EtaleQuasiFinite
public import SchemeTheory.Schemes.ResidueFieldMapFromSpec
public import SchemeTheory.TopologiesOnSchemes.Spaces.Presentation.BigFppfSite

/-!
# Base change of quasi-separated morphisms

## Main results

* `AlgebraicGeometry.Space.isQuasiSeparated_of_isPullback`: **Stacks 03KL, (3)**, the base change of
  a quasi-separated morphism is quasi-separated.
* `AlgebraicGeometry.Space.isOpenImmersion_of_isIso`: an isomorphism is an open immersion.

## References

* [Stacks Project, Tag 03HF](https://stacks.math.columbia.edu/tag/03HF)
* [Stacks Project, Tag 03KL](https://stacks.math.columbia.edu/tag/03KL)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

variable {F G : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-- **Stacks 03KL, (3).** The base change of a quasi-separated morphism is quasi-separated. -/
theorem isQuasiSeparated_of_isPullback {P A C : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    {fst : P ⟶ A} {snd : P ⟶ F} {a : A ⟶ C} {b : F ⟶ C}
    (sq : IsPullback fst snd a b) (ha : IsQuasiSeparated B S hS a) :
    IsQuasiSeparated B S hS snd := by
  let P : MorphismProperty ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) := fun _ _ f ↦ IsQuasiCompact B S hS f
  have : P.IsStableUnderBaseChange := ⟨fun sq hg ↦ isQuasiCompact_of_isPullback B S hS sq hg⟩
  exact MorphismProperty.IsStableUnderBaseChange.of_isPullback (P := P.diagonal) sq ha

/-- An isomorphism of presheaves is an open immersion. -/
theorem isOpenImmersion_of_isIso (f : F ⟶ G) [IsIso f] : IsOpenImmersion B S hS f :=
  MorphismProperty.presheaf_of_isIso _ f

end AlgebraicGeometry.Space

end
