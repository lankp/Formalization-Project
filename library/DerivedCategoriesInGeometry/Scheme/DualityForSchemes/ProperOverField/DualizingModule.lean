/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/ProperOverField/DualizingModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStructureSheaf
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.CohomologyComparison
public import Preliminaries.ModulesOnSites.GrothendieckAbelian

/-!
# Quasi-coherent modules in degree zero and their cohomology

Let `X` be a proper scheme over a field `k` and `F` a quasi-coherent `𝒪_X`-module.

## Main definitions

* `DCAG.Duality.singleQuasiCoherentDegreeZero`: the object `F[0]` of `D_QCoh(𝒪_X)`.
* `DCAG.Duality.hypercohomologyNegNegIso`: `H^{-(-n)}(X, F[0]) ≅ H^n(X, F)`.

## References

* [Stacks Project, Tag 0FVV](https://stacks.math.columbia.edu/tag/0FVV)
-/

@[expose] public noncomputable section

-- The locally small models of the derived categories.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

variable {k : Type u} [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k)) [IsProper f]

/-- A quasi-coherent module placed in degree zero, as an object of `D_QCoh(𝒪_X)`. -/
def singleQuasiCoherentDegreeZero (F : X.Modules) [F.IsQuasicoherent] :
    quasiCoherentDerivedCategory X :=
  ⟨(DerivedCategory.singleFunctor X.Modules 0).obj F,
    DerivedPushforward.derivedCategoryB_singleFunctor_obj F inferInstance⟩

/-- `H^{-(-n)}(X, F[0]) ≅ H^n(X, F)`, naturally in `F`. -/
def hypercohomologyNegNegIso (n : ℕ) :
    DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f ⋙
        DerivedCategory.homologyFunctor (ModuleCat k) (-(-(n : ℤ))) ≅
      cohomologyOverFieldFunctor k f n :=
  Functor.isoWhiskerLeft (DerivedCategory.singleFunctor X.Modules 0 ⋙ derivedGlobalSectionsOver f)
      (eqToIso (by rw [neg_neg])) ≪≫
    hypercohomologySingleIsoCohomologyOverField f n

end DCAG.Duality
