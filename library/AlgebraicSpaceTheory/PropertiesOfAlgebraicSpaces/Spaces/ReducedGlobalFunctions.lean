/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ReducedGlobalFunctions.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.LimitClosedImmersion
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismToAffineScheme
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentEtaleChart
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ReducedClosedSubspace
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Mathlib.RingTheory.Etale.Finite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import SchemeTheory.MorphismsOfSchemes.Unramified.Fibers

/-!
# Restriction of global functions to a surjective chart

## Main results

* `AlgebraicGeometry.Space.injective_globalFunctionsChartRestriction_of_isSurjective`: the
  restriction of the global functions of an algebraic space to a surjective étale chart is
  injective.

## References

* [Stacks Project, Tag 0BGS](https://stacks.math.columbia.edu/tag/0BGS)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- A global function on an algebraic space is determined by its value on a surjective étale
chart. -/
theorem injective_globalFunctions_val_of_isSurjective (hF : IsAlgebraicSpace B S hS F)
    (V : SmallEtale B S hS F) (hV : IsSurjective B S hS V.obj.hom) :
    Function.Injective fun s : globalFunctions B S hS F ↦ s.val (op V) := by
  intro x y hxy
  exact (SmallEtale.coversTop_of_isSurjective B S hS F hF V hV).sections_ext
    ⟨structurePresheaf B S hS F ⋙ CategoryTheory.forget CommRingCat.{u},
      (isSheaf_iff_isSheaf_of_type _ _).2 (isSheaf_globalSections B S hS F)⟩
    fun _ ↦ hxy

/-- The restriction of the global functions of an algebraic space to a surjective étale chart is
injective. -/
theorem injective_globalFunctionsChartRestriction_of_isSurjective
    (X : AlgebraicSpaces B S hS) (V : SmallEtale B S hS X.obj)
    (hV : IsSurjective B S hS V.obj.hom) :
    Function.Injective (globalFunctionsChartRestriction B S hS X V) :=
  injective_globalFunctions_val_of_isSurjective B S hS X.obj X.property V hV

end Space

end AlgebraicGeometry
