/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/RelativeDualizing/DimensionFunctionScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.DimensionFunction
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DimensionFunctionSpecialization
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import SchemeTheory.Schemes.Modules.TildeExactness

/-!
# Dimension functions given by dualizing complexes on affine opens

Let `K` be a dualizing complex on a locally Noetherian scheme `X`.  On an affine open `U` it is the
complex of sheaves of a dualizing complex `ω` over `Γ(X, U)`.  A function on `X` that is on these
opens the dimension function of `ω` is a dimension function on `X`.

## Main definitions

* `DCAG.Duality.IsDualizingModelOn`: the complex `ω` gives `K` on `U`.
* `DCAG.Duality.IsDualizingDimensionFunction`: the function `δ` is on affine opens the dimension
  function of such complexes.

## Main results

* `DCAG.Duality.exists_dimensionFunction_of_isDualizingDimensionFunction`: such a function is a
  dimension function.

## References

* [Stacks Project, Tag 0A7Z](https://stacks.math.columbia.edu/tag/0A7Z)
* [Stacks Project, Tag 0AWF](https://stacks.math.columbia.edu/tag/0AWF)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u w

attribute [local instance 10000] HasDerivedCategory.standard

namespace DCAG.Duality

variable {X : Scheme.{u}} [IsLocallyNoetherian X] [HasDerivedCategory.{w} X.Modules]

omit [IsLocallyNoetherian X] [HasDerivedCategory X.Modules] in
/-- The map from an affine open to the spectrum of its sections is an open embedding. -/
theorem isOpenEmbedding_primeIdealOf {U : X.Opens} (hU : IsAffineOpen U) :
    Topology.IsOpenEmbedding (fun y : U ↦ hU.primeIdealOf y) :=
  (Scheme.homeoOfIso hU.isoSpec).isOpenEmbedding

/-- The complex `ω` is a dualizing complex over `Γ(X, U)`, and its complex of sheaves on the affine
open `U ≅ Spec Γ(X, U)` is `K|_U`. -/
def IsDualizingModelOn (K : DerivedCategory X.Modules) {U : X.Opens} (hU : IsAffineOpen U)
    (ω : DerivedCategory (ModuleCat.{u} Γ(X, U))) : Prop :=
  letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  Dualizing.IsDualizingComplex ω ∧
    Nonempty ((Scheme.Modules.restrictFunctor U.ι).mapDerivedCategory.obj K ≅
      (tilde.functor Γ(X, U) ⋙
        Scheme.Modules.restrictFunctor hU.isoSpec.hom).mapDerivedCategory.obj ω)

/-- Every point has an affine neighbourhood `U` with a dualizing complex `ω` over `Γ(X, U)` that
gives `K` on `U` and has the dimension function `δ` on `U`. -/
def IsDualizingDimensionFunction (K : DerivedCategory X.Modules) (δ : X → ℤ) : Prop :=
  ∀ x : X, ∃ (U : X.Opens) (hU : IsAffineOpen U), x ∈ U ∧
    letI : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
    ∃ ω : DerivedCategory (ModuleCat.{u} Γ(X, U)), IsDualizingModelOn K hU ω ∧
      ∀ y : U, δ y = Dualizing.dualizingDimension.{u, u} ω (hU.primeIdealOf y)

/-- A function that is on affine opens the dimension function of dualizing complexes that give `K`
is a dimension function on `X` ([Stacks, Tags 0AWF, 0A7Z]). -/
theorem exists_dimensionFunction_of_isDualizingDimensionFunction
    (K : DerivedCategory X.Modules) (δ : X → ℤ) (hδ : IsDualizingDimensionFunction K δ) :
    ∃ d : DimensionFunction X, ∀ x : X, d x = δ x := by
  refine TopologicalSpace.exists_dimensionFunction_of_cover δ fun x ↦ ?_
  obtain ⟨U, hU, hxU, ω, ⟨hω, -⟩, hδU⟩ := hδ x
  have hA : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  refine ⟨(U : Set X), U.isOpen, hxU,
    (Dualizing.dualizingDimensionFunction.{u, u} ω hω).comp (isOpenEmbedding_primeIdealOf hU),
    fun y ↦ ?_⟩
  rw [TopologicalSpace.DimensionFunction.comp_apply,
    Dualizing.dualizingDimensionFunction_apply]
  exact (hδU y).symm

end DCAG.Duality
