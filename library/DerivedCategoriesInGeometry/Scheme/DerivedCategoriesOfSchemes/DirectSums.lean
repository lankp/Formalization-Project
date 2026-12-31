/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/DerivedPushforward/DirectSums.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Schemes.DerivedQCoh.QuasiCoherentAbelian
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre

/-!
# Direct sums of complexes with quasi-coherent cohomology

For a scheme `X` the subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` is closed under direct sums, so it has
them [Stacks, Tag 08DT].

## Main results

* `DCAG.Duality.DerivedPushforward.derivedQuasicoherent_isClosedUnderCoproducts`: `D_QCoh(𝒪_X)` is
  closed under direct sums.
* `DCAG.Duality.DerivedPushforward.hasCoproducts_quasiCoherentDerivedCategory`: `D_QCoh(𝒪_X)` has
  direct sums.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
-/

-- The locally small model of `D(𝒪_X)`, not a global instance.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite

universe u

namespace DCAG.Duality.DerivedPushforward

open DCAG.AlgebraicGeometry.QuasicoherentColimits
open DCAG.AlgebraicGeometry.QuasicoherentWeakSerre

variable (X : Scheme.{u})

/-- A direct sum of quasi-coherent `𝒪_X`-modules is quasi-coherent. -/
theorem isQuasicoherent_sigmaObj {J : Type u} (M : J → X.Modules)
    (hM : ∀ j, SheafOfModules.isQuasicoherent X.ringCatSheaf (M j)) :
    SheafOfModules.isQuasicoherent X.ringCatSheaf (∐ M) :=
  have (j : J) : (M j).IsQuasicoherent := hM j
  isQuasicoherent_sigma M

/-- The subcategory `D_QCoh(𝒪_X)` of `D(𝒪_X)` is closed under direct sums [Stacks, Tag 08DT]. -/
theorem derivedQuasicoherent_isClosedUnderCoproducts (J : Type u) :
    (DerivedCategoryB.derivedCategoryB (A := X.Modules)
      (SheafOfModules.isQuasicoherent X.ringCatSheaf)).IsClosedUnderColimitsOfShape
      (Discrete J) :=
  DCAG.Duality.derivedCategoryB_isClosedUnderCoproducts _ _ (isQuasicoherent_isWeakSerre X)
    (isQuasicoherent_sigmaObj X)

/-- The category `D_QCoh(𝒪_X)` has direct sums indexed by a type in the universe of `X`. -/
instance hasColimitsOfShape_discrete_quasiCoherentDerivedCategory (J : Type u) :
    HasColimitsOfShape (Discrete J) (DCAG.Duality.quasiCoherentDerivedCategory X) :=
  have := derivedQuasicoherent_isClosedUnderCoproducts X J
  inferInstance

/-- The category `D_QCoh(𝒪_X)` has direct sums. -/
theorem hasCoproducts_quasiCoherentDerivedCategory :
    HasCoproducts.{u} (DCAG.Duality.quasiCoherentDerivedCategory X) :=
  fun J ↦ hasColimitsOfShape_discrete_quasiCoherentDerivedCategory X J

end DCAG.Duality.DerivedPushforward

end
