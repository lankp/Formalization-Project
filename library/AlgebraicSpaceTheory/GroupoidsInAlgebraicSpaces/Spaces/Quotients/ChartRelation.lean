/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Quotients/ChartRelation.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.OpenCoverAlgebraic
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.SiteGluingBySize
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Restriction

/-!
# Restricting a relation to a scheme

Let `j : R ⟶ U ×_Z U` be a pre-equivalence relation of presheaves over `Z` on the big fppf site of a
scheme, and `a : h_{U₀} ⟶ U` a surjective étale morphism from a scheme.
Restricting `j` along `a` does not change the quotient sheaf.

## Main definitions

* `AlgebraicGeometry.Space.chartInSlice`, `AlgebraicGeometry.Space.chartInSliceMap`: the morphism
  `a` in the slice over `Z`.

## Main results

* `AlgebraicGeometry.Space.isIso_restrictQuotientSheafMap_chartInSliceMap`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 043D, 046P
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}

/-- The presheaf of `U₀` over `Z`, with the composite of `a : h_{U₀} ⟶ U` and the structure map. -/
abbrev chartInSlice (U : Over Z) {U₀ : BigFppfOver B S hS} (a : yoneda.obj U₀ ⟶ U.left) :
    Over Z :=
  Over.mk (a ≫ U.hom)

/-- A morphism `a : h_{U₀} ⟶ U` as a morphism over `Z`. -/
abbrev chartInSliceMap (U : Over Z) {U₀ : BigFppfOver B S hS} (a : yoneda.obj U₀ ⟶ U.left) :
    chartInSlice U a ⟶ U :=
  Over.homMk a rfl

/-- The restriction of a pre-equivalence relation on `U` along a surjective étale morphism from a
scheme to `U` has the same quotient sheaf: the map of quotient sheaves is an isomorphism. -/
theorem isIso_restrictQuotientSheafMap_chartInSliceMap
    (j : PreRelation R U) (hj : IsPreEquivalenceRelation j)
    {U₀ : BigFppfOver B S hS} (a : yoneda.obj U₀ ⟶ U.left)
    (hasurj : (MorphismProperty.inverseImage (@Surjective.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a)
    (haet : (MorphismProperty.inverseImage (@Etale.{u} : MorphismProperty Scheme.{u})
      (BigFppfOver.toScheme B S hS)).presheaf a) :
    IsIso (restrictQuotientSheafMap j (chartInSliceMap U a)) :=
  isIso_restrictQuotientSheafMap j (chartInSliceMap U a) hj
    (isLocallySurjective_of_surjective_etale B S hS a hasurj haet)

end AlgebraicGeometry.Space

end
