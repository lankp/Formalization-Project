/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/QuasiCoherentAdjoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs,
and revised to its conventions.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffinePushforwardAnyModel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Duality.QuasiCoherentAdjoint.HomologyCoproducts
public import Preliminaries.CohomologyOfSheaves.ToRingedSite
public import Preliminaries.DerivedCategories.ComponentIso
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import Preliminaries.SitesAndSheaves.GlobalSections
public import Preliminaries.ModulesOnSites.Sheaf.EvaluationConservative
public import SchemeTheory.CohomologyOfSchemes.CoherentDevissage.Ideals
public import SchemeTheory.CohomologyOfSchemes.Duality.DerivedPushforward.QuasicoherentWeakSerre
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.Descent.QuasicoherentAbelian

/-!
# Direct sums in `D_QCoh` of an affine scheme

Complexes on `Spec R` with quasi-coherent cohomology are closed under direct sums, so
`D_QCoh(𝒪_{Spec R})` has direct sums.

## Main results

* `DCAG.Duality.isQuasicoherent_sigmaObj`: a direct sum of quasi-coherent modules is
  quasi-coherent.
* `DCAG.Duality.hasColimitsOfShape_discrete_quasiCoherentDerivedCategory`: `D_QCoh(𝒪_{Spec R})` has
  direct sums.

## References

* [Stacks Project, Tag 08DT](https://stacks.math.columbia.edu/tag/08DT)
-/

@[expose] public noncomputable section

-- The locally small derived categories, which are not global instances.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
  Opposite

universe u

namespace DCAG.Duality

variable (R : CommRingCat.{u})

/-! ### Direct sums of quasi-coherent modules on an affine scheme -/

/-- Quasi-coherent modules on an affine scheme are closed under direct sums. -/
instance isQuasicoherent_isClosedUnderCoproducts (J : Type u) :
    (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf).IsClosedUnderColimitsOfShape
      (Discrete J) := by
  refine IsClosedUnderColimitsOfShape.mk' ?_
  rintro _ ⟨F, hF⟩
  have (j : Discrete J) : (F.obj j).IsQuasicoherent := hF j
  exact DCAG.Descent.isQuasicoherent_colimit F

/-- A direct sum of quasi-coherent modules on an affine scheme is quasi-coherent. -/
theorem isQuasicoherent_sigmaObj {J : Type u} (M : J → (Spec R).Modules)
    (hM : ∀ j, SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf (M j)) :
    SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf (∐ M) :=
  have (j : J) : (M j).IsQuasicoherent := hM j
  DCAG.Descent.isQuasicoherent_sigmaObj M

/-! ### Direct sums in `D_QCoh` of an affine scheme -/

/-- `D_QCoh(𝒪_{Spec R})` is closed under direct sums in `D(𝒪_{Spec R})` ([Stacks, Tag 08DT]). -/
theorem derivedQuasicoherent_isClosedUnderCoproducts (J : Type u) :
    (DerivedCategoryB.derivedCategoryB (A := (Spec R).Modules)
      (SheafOfModules.isQuasicoherent (Spec R).ringCatSheaf)).IsClosedUnderColimitsOfShape
      (Discrete J) :=
  derivedCategoryB_isClosedUnderCoproducts _ _
    (DCAG.AlgebraicGeometry.QuasicoherentWeakSerre.isQuasicoherent_isWeakSerre (Spec R))
    (isQuasicoherent_sigmaObj R)

/-- `D_QCoh(𝒪_{Spec R})` has direct sums ([Stacks, Tag 08DT]). -/
instance hasColimitsOfShape_discrete_quasiCoherentDerivedCategory (J : Type u) :
    HasColimitsOfShape (Discrete J) (quasiCoherentDerivedCategory (Spec R)) :=
  have := derivedQuasicoherent_isClosedUnderCoproducts R J
  inferInstance

end DCAG.Duality
