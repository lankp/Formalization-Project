/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AmpleNonvanishing/QuasicoherentComplexRepresentative.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDiagonalEquivalence

/-!
# Objects of `D_QCoh(𝒪_X)` as complexes of quasi-coherent modules

On a quasi-compact scheme with affine diagonal the functor `D(QCoh(𝒪_X)) ⥤ D_QCoh(𝒪_X)` is an
equivalence ([Stacks, Tag 08DB]). Every object of `D_QCoh(𝒪_X)` is therefore the class of a cochain
complex of quasi-coherent `𝒪_X`-modules.

## Main results

* `DCAG.AmpleNonvanishing.exists_quasicoherentComplex_iso`: an object of `D_QCoh(𝒪_X)` is the class
  of a complex of quasi-coherent modules.

## References

* [Stacks Project, Tag 06VT](https://stacks.math.columbia.edu/tag/06VT)
* [Stacks Project, Tag 08DB](https://stacks.math.columbia.edu/tag/08DB)
* [Stacks Project, Tag 0BQR](https://stacks.math.columbia.edu/tag/0BQR)
-/

@[expose] public noncomputable section

attribute [local instance] SheafOfModules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open DCAG.AlgebraicGeometry.QuasicoherentDerived

universe u

namespace DCAG.AmpleNonvanishing

/-- [Stacks, Tag 08DB], as the cocycle argument of [Stacks, Tag 0BQR] uses it. On a quasi-compact
scheme with affine diagonal every object `K` of `D_QCoh(𝒪_X)` is isomorphic in `D(𝒪_X)` to the class
of a cochain complex `G` of quasi-coherent `𝒪_X`-modules. -/
theorem exists_quasicoherentComplex_iso (X : Scheme.{u}) [CompactSpace X]
    [IsAffineHom (pullback.diagonal (terminal.from X))]
    (K : (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).FullSubcategory) :
    ∃ G : CochainComplex
        (SheafOfModules.isQuasicoherent X.ringCatSheaf).FullSubcategory ℤ,
      Nonempty (K.1 ≅ DerivedCategory.Q.obj
        (((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapHomologicalComplex
          (ComplexShape.up ℤ)).obj G)) := by
  let := DCAG.DerivedQCoh.derivedQuasicoherentComparison_isEquivalence_of_affineDiagonal X
  set F := derivedQuasicoherentComparison.{u} X with hF
  let E := F.objPreimage K
  refine ⟨DerivedCategory.Q.objPreimage E, ⟨?_⟩⟩
  refine (DerivedCategoryB.derivedCategoryB
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).ι.mapIso
    (F.objObjPreimageIso K).symm ≪≫ ?_
  exact (derivedQuasicoherentComparisonCompι.{u} X).app E ≪≫
    (SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategory.mapIso
      (DerivedCategory.Q.objObjPreimageIso E).symm ≪≫
    ((SheafOfModules.isQuasicoherent X.ringCatSheaf).ι.mapDerivedCategoryFactors).app _

end DCAG.AmpleNonvanishing
