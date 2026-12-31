/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/ProjectionFormulaDischarged.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Sheaves.Cohomology.DerivedPushforward.ProjectionFormulaQuasiCoherent
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.Composition

/-!
# The projection formula for complexes with quasi-coherent cohomology

For a quasi-compact and quasi-separated morphism of schemes, the projection formula holds for
complexes with quasi-coherent cohomology, [Stacks, Tag 08EU].

## Main results

* `AlgebraicGeometry.projectionFormulaIsIsoOnQuasicoherent`: this statement.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-- The projection formula for quasi-coherent cohomology [Stacks, Tag 08EU]: for `p : V ⟶ W`
quasi-compact and quasi-separated, and `E` on `V` and `A` on `W` with quasi-coherent cohomology
sheaves, the map `R p_* E ⊗^𝐋 A ⟶ R p_*(E ⊗^𝐋 L p^* A)` is an isomorphism. -/
theorem projectionFormulaIsIsoOnQuasicoherent {V W : Scheme.{u}} (p : V ⟶ W)
    (hqc : QuasiCompact p) (hqs : QuasiSeparated p)
    (E : DerivedCategory V.Modules) (A : DerivedCategory W.Modules)
    (hE : ∀ j : ℤ, ((DerivedCategory.homologyFunctor V.Modules j).obj E).IsQuasicoherent)
    (hA : ∀ j : ℤ, ((DerivedCategory.homologyFunctor W.Modules j).obj A).IsQuasicoherent) :
    IsIso (DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap
      p.toLRSHom.toShHom E A) :=
  DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_quasiCoherent p E hE A hA

end AlgebraicGeometry

end
