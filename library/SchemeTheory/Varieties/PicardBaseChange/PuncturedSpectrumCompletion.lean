/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/PicardBaseChange/PuncturedSpectrumCompletion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.AdicCompletion.LocalRing
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PropertiesOfSchemes.InvertiblePullback.Basic
public import Preliminaries.SheavesOfModules.NonvanishingTrivialization.Basic
public import SchemeTheory.PicardSchemesOfCurves.GaloisDescent.Pullback
public import SchemeTheory.Varieties.PicardBaseChange.MulIsomorphism
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleBraidingSelf
public import Preliminaries.ModulesOnSites.Sheaf.Monoidal
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import Preliminaries.SheavesOfModules.Divisors.TensorPower
public import Preliminaries.SheavesOfModules.Ample.DescentStep
public import Mathlib.RingTheory.Ideal.Operations
public import Mathlib.CategoryTheory.HomCongr
public import Mathlib.CategoryTheory.Monoidal.Braided.Basic
public import Mathlib.CategoryTheory.Monoidal.CoherenceLemmas
public import Mathlib.Tactic.CategoryTheory.Monoidal.Basic
public import Mathlib.Data.Int.Init
public import Preliminaries.SheavesOfModules.Ample.AmpleCriteria
public import Preliminaries.ModulesOnSites.Sheaf.MonoidalInduced
public import Preliminaries.SheavesOfModules.PicardBaseChange.InversePairing
public import SchemeTheory.Descent.PullbackSectionsSheaf.UnitComparison
public import SchemeTheory.LimitsOfSchemes.Invertible
public import SchemeTheory.Varieties.PicardBaseChange.Sections
public import Preliminaries.SheavesOfModules.PicardGroup.Descent
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.DirectSumToPi
public import Preliminaries.CommutativeAlgebra.AdicCompletion.Flat.LimitExactness
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.TensorLimit
public import Preliminaries.MoreOnAlgebra.AdicCompletion.Flat.FlatCompletion
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Noetherian
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.ModuleCat.Stalk
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.Coherent
public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.Divisors.AssociatedPoints.Depth
public import SchemeTheory.Divisors.AssociatedPoints.WeaklyAssociated
public import SchemeTheory.CohomologyOfSchemes.CoherentTFAE.Basic
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Quasicoherent
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.RingTheory.Regular.RegularSequence
public import Mathlib.Topology.Sheaves.SheafCondition.UniqueGluing
public import SchemeTheory.PropertiesOfSchemes.Stalk
public import Preliminaries.SheavesOfModules.RingedSpace.Flat
public import Mathlib.RingTheory.Flat.EquationalCriterion
public import Mathlib.RingTheory.Flat.Stability
public import Mathlib.RingTheory.QuotSMulTop
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.SliceRestriction
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.PresentationDescent
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.BasicOpenLocalization
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.Basic.Pushforward
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian
public import Mathlib.RingTheory.KrullDimension.Basic
public import Mathlib.RingTheory.KrullDimension.Zero
import Preliminaries.CommutativeAlgebra.Depth.RingEquiv

/-!
# The Picard group of a punctured spectrum and completion

Let `(A, 𝔪)` be a Noetherian local ring of depth at least two, let `A^` be its completion and let
`U`, resp. `U^`, be the punctured spectrum of `A`, resp. `A^`. Then `Pic(U) ⟶ Pic(U^)` is
injective. The proof runs through the corresponding statement for a faithfully flat base change of
a quasi-compact quasi-separated scheme with semilocal ring of global functions: the depth
hypothesis makes `Γ(U, 𝒪_U) = A`, which is local, and `U^` is the base change of `U` along
`Spec(A^) ⟶ Spec(A)`.

## Main results

* `DCAG.AlgebraicGeometry.PicardBaseChange`
  `.injective_schemePullbackClass_puncturedSpectrumCompletionMap`: **Stacks 0F2G.**

## Implementation notes

The Picard group is `DCAG.Picard.ofScheme` and pullback on it is
`DCAG.Picard.schemePullbackClass`, which are written against
`DCAG.SheafOfModules.IsInvertible`, while the three clauses of Tag 0CDX are written against
`AlgebraicGeometry.SheafOfModules.IsInvertible`; the two are exchanged by
`DCAG.InvertiblePullback.stacksIsInvertible_iff_algebraicGeometryIsInvertible`.

Semilocality of the ring of global functions is finiteness of its maximal spectrum, and the
product of a section of `L` with a section of `L^{⊗ -1}` is
`DCAG.SheafOfModules.Invertible.globalSectionsMulNegOne`, Tag 01CU's coherent multiplication at
the exponents `(1, -1)`.

## References

* [Stacks Project, Tag 0F2G](https://stacks.math.columbia.edu/tag/0F2G)
* [Stacks Project, Tag 0CDY](https://stacks.math.columbia.edu/tag/0CDY)
* [Stacks Project, Tag 0CDX](https://stacks.math.columbia.edu/tag/0CDX)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing TopologicalSpace

universe u

namespace DCAG.AlgebraicGeometry.PicardBaseChange

open DCAG.RingedSpace (structureIsSheaf)
open DCAG.SheafOfModules (tensorPairing unitSection nonvanishingOpen
  mem_nonvanishingLocus_iff bijective_smul_eval_of_le_nonvanishingOpen
  nonempty_iso_unit_of_bijective_smul_on_cover isInvertible_unit isInvertible_tensorSheaf)
open DCAG.SheafOfModules.TensorStalkRingedSpace (ringStalk)
open DCAG.SheafOfModules.Invertible (tensorPower tensorPowerOneIso tensorPowerMulIsoNegOne tensorPowerModule tensorPower_isInvertible tensorProductLeftUnitor)

open DCAG.SheafOfModules.TensorSheafification (structureSheaf)
open scoped TensorProduct

/-! ### Triviality in the Picard group -/

/-- The structure sheaf is the neutral element of the Picard group. -/
theorem classOf_unit_eq_zero (X : RingedSpace.{u, u}) :
    DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X)
      (SheafOfModules.unit (structureSheaf X.presheaf (structureIsSheaf X)))
      (isInvertible_unit X.presheaf (structureIsSheaf X)) = 0 := by
  set c := DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X)
    (SheafOfModules.unit (structureSheaf X.presheaf (structureIsSheaf X)))
    (isInvertible_unit X.presheaf (structureIsSheaf X)) with hc
  have hcc : c + c = c := by
    rw [hc, DCAG.SheafOfModules.picardClass_tensorSheaf X.presheaf (structureIsSheaf X) _ _ _ _
      (@isInvertible_tensorSheaf _ _ _ X.presheaf (structureIsSheaf X) _ _ _ _
        (isInvertible_unit X.presheaf (structureIsSheaf X))
        (isInvertible_unit X.presheaf (structureIsSheaf X)))]
    exact (DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _).2
      ⟨tensorProductLeftUnitor X.presheaf (structureIsSheaf X) _⟩
  exact add_eq_left.mp hcc

/-- A Picard class is zero exactly when the invertible module representing it is trivial. -/
theorem classOf_eq_zero_iff_nonempty_iso_unit {X : RingedSpace.{u, u}}
    (L : SheafOfModules.{u} (structureSheaf X.presheaf (structureIsSheaf X)))
    (hL : DCAG.SheafOfModules.IsInvertible X.presheaf (structureIsSheaf X) L) :
    DCAG.SheafOfModules.picardClass X.presheaf (structureIsSheaf X) L hL = 0 ↔
      Nonempty (L ≅ SheafOfModules.unit (structureSheaf X.presheaf (structureIsSheaf X))) := by
  rw [← classOf_unit_eq_zero X]
  exact DCAG.SheafOfModules.picardClass_eq_iff _ _ _ _ _ _

end DCAG.AlgebraicGeometry.PicardBaseChange

end
