/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedTilde.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.DerivedCategories.DerivedCategory.BoundedBelowSerreImage
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import SchemeTheory.Schemes.PseudoCoherentRelative.TildeExact

/-!
# Derived sheafification on an affine scheme is exact

For a commutative ring `R` the functor `D(R) ⥤ D_QCoh(𝒪_{Spec R})` induced by `M ↦ M̃` is
triangulated.

## Main results

* `AlgebraicGeometry.derivedTilde_isTriangulated`: derived sheafification is triangulated.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe w₁ w₂ u

namespace AlgebraicGeometry

/-- Derived sheafification `D(R) ⥤ D_QCoh(𝒪_{Spec R})` is a triangulated functor. -/
instance derivedTilde_isTriangulated (R : CommRingCat.{u})
    [HasDerivedCategory.{w₁} (ModuleCat.{u} R)] [HasDerivedCategory.{w₂} (Spec R).Modules] :
    (derivedTilde R).IsTriangulated := by
  rw [Functor.isTriangulated_iff_comp_right (derivedTildeCompι R)]
  infer_instance

end AlgebraicGeometry

end
