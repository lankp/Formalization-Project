/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/StrictlyPerfect/ExteriorPowerVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.CategoryTheory.Limits.Elements
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.LeftFactorTriangulated
public import Preliminaries.CohomologyOnSites.DerivedTensor.BifunctorReductionMachinery.RightFactorTriangulated
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.ExteriorPowerFiniteFree
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.HomComplexOfAStrictlyPerfectComplex
public import Preliminaries.CohomologyOnSites.StrictlyPerfect.StrictlyPerfectHomQuasiIso
public import Preliminaries.DividedPowerAlgebra.Crystalline.BigSite.TrivialDividedPowers
public import Preliminaries.DividedPowerAlgebra.Ring.Basic
public import Preliminaries.ModulesOnSites.IdealSubsheaf
public import Preliminaries.ModulesOnSites.Sheaf.FreeSheafStalkBasis
public import Preliminaries.ModulesOnSites.Sheaf.TensorExteriorSymmetricAlgebras
public import Preliminaries.SitesAndSheaves.GlobalSections
public import SchemeTheory.CohomologyOfSchemes.HigherDirectImage.Basic

/-!
# Exterior powers of a finite free sheaf of modules
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Sheaf Opposite

universe u

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, u, u})
  [HasWeakSheafify X.J AddCommGrpCat.{u}]
  [X.J.WEqualsLocallyBijective AddCommGrpCat.{u}]
  {F : SheafOfModules.{u} (toRingCat X.J X.O)}

/-- The exterior powers of a finite free sheaf of modules above its rank are zero. -/
@[sga "6 VII 4.1" "special case"]
theorem isZero_exteriorPiece_of_card_lt
    (A : SheafOfModules.TensorExteriorSymmetricAlgebras X.J F) (ι : Type u) [Finite ι]
    (e : F ≅ SheafOfModules.free (R := toRingCat X.J X.O) ι) (n : ℤ)
    (hn : (Nat.card ι : ℤ) < n) :
    IsZero (A.exterior.piece n) := by
  classical
  obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (a := n) (by lia)
  let _ : LinearOrder ι := IsWellOrder.linearOrder WellOrderingRel
  have : IsEmpty ↥(Set.powersetCard ι m) :=
    Set.isEmpty_coe_sort.2 (Set.powersetCard.eq_empty_iff.2 (by exact_mod_cast hn))
  exact IsZero.of_iso
    (_root_.SheafOfModules.isZero_free_of_isEmpty (R := toRingCat X.J X.O)
      ↥(Set.powersetCard ι m))
    (DCAG.SheafOfModules.exteriorPowerFreeIsoOfIso X.J m A e)

/-- The exterior powers of a finite free sheaf of modules are direct summands of finite free ones.
-/
theorem isFiniteFreeSummand_exteriorPiece
    (A : SheafOfModules.TensorExteriorSymmetricAlgebras X.J F) (ι : Type u) [Finite ι]
    (e : F ≅ SheafOfModules.free (R := toRingCat X.J X.O) ι) (n : ℤ) :
    IsFiniteFreeSummand X (A.exterior.piece n) := by
  rcases lt_or_ge n 0 with hn | hn
  · exact IsFiniteFreeSummand.of_isZero X
      (DCAG.SheafOfModules.isZero_exteriorPiece_of_neg A hn)
  · obtain ⟨m, rfl⟩ := Int.eq_ofNat_of_zero_le (a := n) (by lia)
    exact isFiniteFreeSummand_exteriorPower X A ι e m

end AlgebraicGeometry.RingedSite
