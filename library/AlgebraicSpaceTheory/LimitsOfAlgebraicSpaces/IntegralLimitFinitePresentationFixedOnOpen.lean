/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Limits/IntegralLimitFinitePresentationFixedOnOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralAlgebraFiniteColimit
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.IntegralFiniteSystemFixedOnOpen
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjectsQcqs
public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.RelativeSpecPointsColimit
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageAlgebraModule
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralAffine
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.IntegralDirectImageAlgebra
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.RelativeSpecFiniteFinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardAlgebraChartIntegral
public import SchemeTheory.EtaleCohomology.Descent.PropertyC

/-!
# The projections of a system of relative spectra

The relative spectra of a diagram of quasi-coherent algebras on an algebraic space `Y` project to
`Y`. These projections form a natural transformation to the constant diagram.

## Main definitions

* `AlgebraicGeometry.Space.relativeSpecPointsπNatTrans`: the projections of the relative spectra of
  a diagram of algebras, as a natural transformation to the constant diagram on the base.

## References

* [Stacks Project, Tag 081W](https://stacks.math.columbia.edu/tag/081W)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The projections of the relative spectra of a diagram of algebras, as a natural transformation to
the constant diagram on the base. -/
@[simps]
def relativeSpecPointsπNatTrans {Y : AlgebraicSpaces B S hS} {I : Type*} [Category I]
    (E : I ⥤ AlgebraSheaf.{u, u} B S hS Y.1 Y.2) :
    E.op ⋙ relativeSpecPointsFunctor B S hS Y ⟶ (Functor.const Iᵒᵖ).obj Y.1 where
  app i := relativeSpecPointsπ B S hS (E.obj i.unop)
  naturality i j g := by
    change relativeSpecPointsMap B S hS (E.map g.unop) ≫ relativeSpecPointsπ B S hS _ =
      relativeSpecPointsπ B S hS _ ≫ 𝟙 _
    rw [relativeSpecPointsMap_comp_π, Category.comp_id]

end AlgebraicGeometry.Space

end
