/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/PerfectIsCompactCover.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AlgebraicGeometry.Duality.CompactGeneration.QcqsPerfectGenerator
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedTildePerfect
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.QcqsCompactGeneration
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.RepresentativeIndependence
public import Preliminaries.MoreOnAlgebra.Perfect.CompactObjectAnyModel
public import SchemeTheory.Divisors.Transform.PerfectComplexCharts

/-!
# Perfect objects of `D_QCoh(𝒪_X)` are compact

Let `X` be a quasi-compact and quasi-separated scheme. An object of `D_QCoh(𝒪_X)` is compact if and
only if it is perfect ([Stacks, Tag 09M1]). This file proves the implication from perfectness to
compactness at the locally small model `AlgebraicGeometry.Scheme.Modules.hasDerivedCategory` of
the derived category, where compactness is tested against direct sums indexed by the morphism
universe; the converse is `DCAG.Duality.SupportedGeneration.isPerfect_of_isCompactObject`.

## Main results

* `DCAG.Duality.PerfectCompact.isPerfect_derivedRestrict` — restriction along an open immersion
  preserves perfectness, at the locally small model.
* `DCAG.Duality.PerfectCompact.isCompactObject_of_isPerfect_spec` — the affine case.
* `DCAG.Duality.PerfectCompact.isCompactObject_of_step` — compactness is local for a cover by a
  quasi-compact open and an affine open.
* `DCAG.Duality.PerfectCompact.isCompactObject_of_isPerfect` — a perfect object of
  `D_QCoh(𝒪_X)` is compact, for `X` quasi-compact and quasi-separated.

## References

* [Stacks Project, Tag 09M1](https://stacks.math.columbia.edu/tag/09M1)
* [Stacks Project, Tag 08EB](https://stacks.math.columbia.edu/tag/08EB)
-/

-- This file uses the locally small derived-category models below, which are not
-- global instances (see `Preliminaries.MoreOnAlgebra.DerivedCategory.LocallySmall`):
-- `D(R)` for `R`-modules.
-- `D(R)` for sheaves of modules on a small site.
-- `D(𝒪_X)` for a scheme.
attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] SheafOfModules.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty
open CategoryTheory.Pretriangulated ZeroObject

universe u

namespace DCAG.Duality.PerfectCompact

open DCAG.Duality.OpenImmersion DCAG.Duality.QcqsGeneration

section Standard

attribute [local instance 10000] HasDerivedCategory.standard

end Standard

section Step

open DCAG.Koszul.Truncation

variable {Y : Scheme.{u}} [QuasiSeparatedSpace Y] [CompactSpace Y]
  {U : Scheme.{u}} [CompactSpace U] [QuasiSeparatedSpace U] (jU : U ⟶ Y) [IsOpenImmersion jU]
  {A : Type u} [CommRing A] (jV : Spec (CommRingCat.of A) ⟶ Y) [IsOpenImmersion jV]
  {r : ℕ} (f : Fin r → A) (iU : (openComplement f).toScheme ⟶ U) [IsOpenImmersion iU]
  (hsq : IsPullback iU (openComplement f).ι jU jV)
  (hcov : ∀ y : Y, (∃ x, jU x = y) ∨ (∃ x, jV x = y))

end Step

/-- An object of `D_QCoh(𝒪_Y)` over the empty scheme is zero. -/
theorem isZero_of_isEmpty {Y : Scheme.{u}} [IsEmpty Y]
    (K : DCAG.Duality.quasiCoherentDerivedCategory Y) : IsZero K :=
  isZero_fullSubcategory_of_isZero_obj ((DerivedCategory.isZero_iff_forall_isZero_homology _).2
    fun _ => SheafOfModules.isZero_of_isZero_stalk
      Y.ringCatSheaf _ fun y => isEmptyElim y)

end DCAG.Duality.PerfectCompact

end
