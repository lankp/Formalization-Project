/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesChartFraction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.Blowup.IdealFactorization
public import SchemeTheory.Divisors.ReesProjChartBridge

/-!
# Fractions on a chart of the blowup

Let `I` be an ideal sheaf on a scheme `X`, `U` an affine open and `a` a section of `I` over `U`. The
isomorphism of the ring of the chart of the blowup given by `a` with `Γ(X, U)[I/a]` maps the
fraction `x / a ^ n` of a section `x` of degree `n` of the Rees algebra to the fraction of the
function `x`.

## Main results

* `DCAG.Blowup.reesToAffineBlowupEquiv_awayMk`
* `DCAG.Blowup.reesToBase_reesChartGradedHom_of`
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite AlgebraicGeometry
open DCAG.AlgebraicGeometry.ProjPresentation
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.Blowup

/-- The isomorphism with `Γ(X, U)[I/a]` maps the fraction `x / a ^ n` of a section `x` of degree `n`
of the Rees algebra to the fraction of the function `x`. -/
theorem reesToAffineBlowupEquiv_awayMk {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (a : I.ideal U) (n : ℕ)
    (x : (AlgebraicGeometry.reesSituation I).sectionRing U.1)
    (hx : x ∈ (AlgebraicGeometry.reesSituation I).sectionRingGrading U.1 n) :
    AlgebraicGeometry.reesToAffineBlowupEquiv I U a
        (HomogeneousLocalization.Away.mk
          ((AlgebraicGeometry.reesSituation I).sectionRingGrading U.1)
          (AlgebraicGeometry.reesDegreeOne I U a).2 n x (by simpa using hx)) =
      _root_.affineBlowupAlgebra.fraction (S := Localization.Away (a : Γ(X, U.1)))
        (I.ideal U) (a : Γ(X, U.1)) n
        ⟨AlgebraicGeometry.reesToBase I U x,
          AlgebraicGeometry.reesToBase_mem_pow I U n x hx⟩ := by
  have hx' : x ∈ (AlgebraicGeometry.reesSituation I).sectionRingGrading U.1 (n • 1) := by
    simpa using hx
  have hpow : IsLocalization.Away.invSelf (a : Γ(X, U.1)) ^ n =
      IsLocalization.mk' (Localization.Away (a : Γ(X, U.1))) 1
        (⟨(a : Γ(X, U.1)) ^ n, ⟨n, rfl⟩⟩ : Submonoid.powers (a : Γ(X, U.1))) := by
    rw [IsLocalization.Away.invSelf, ← IsLocalization.mk'_pow]
    congr 1
    simp
  refine Subtype.ext ?_
  rw [_root_.affineBlowupAlgebra.fraction_coe]
  change AlgebraicGeometry.reesToLocalization I U a
      (HomogeneousLocalization.Away.mk
        ((AlgebraicGeometry.reesSituation I).sectionRingGrading U.1)
        (AlgebraicGeometry.reesDegreeOne I U a).2 n x hx') = _
  rw [AlgebraicGeometry.reesToLocalization_mk I U a n x hx', Localization.mk_eq_mk', hpow,
    mul_comm, ← IsLocalization.mk'_eq_mul_mk'_one]

/-- The homomorphism `reesChartGradedHom` maps a section of degree `n` to one with the same function
on `U`. -/
theorem reesToBase_reesChartGradedHom_of {X : Scheme.{u}} (I : X.IdealSheafData)
    (U : X.affineOpens) (n : ℕ)
    (y : Γ((reesSheafGradedAlgebra I).piece (n : ℤ), U.1)) :
    AlgebraicGeometry.reesToBase I U
        (reesChartGradedHom I ⟨U.1, U.2⟩
          (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces U.1) n y)) =
      reesPieceAmbient I (n : ℤ) U.1 y := by
  have h1 : reesChartHom I ⟨U.1, U.2⟩
      (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces U.1) n y) =
      DirectSum.of ((reesSituation I).sectionPieces U.1) n y :=
    situationSectionRingEquiv_of (reesGradedAlgebra I) (reesIsCommutative I)
      (reesVanishesInNegativeDegrees I) (reesIsQuasicoherent I) U.1 n y
  have h2 : (reesSituationModel I).sectionHom U
      (DirectSum.of ((reesSituation I).sectionPieces U.1) n y) =
      DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces U.1) n
        ((reesSituationModel I).compare U n y) :=
    (reesSituationModel I).sectionHom_of U n y
  have h3 : AlgebraicGeometry.reesToBase I U
      (DirectSum.of ((AlgebraicGeometry.reesSituation I).sectionPieces U.1) n
        ((reesSituationModel I).compare U n y)) =
      ((AlgebraicGeometry.reesPieceEquiv I U n ((reesSituationModel I).compare U n y) :
        Γ(X, U.1))) :=
    AlgebraicGeometry.reesToBase_of I U n ((reesSituationModel I).compare U n y)
  have h4 := (reesSituationModel I).coe_reesPieceEquiv_compare U n y
  have h5 := reesPieceAffineEquiv_coe I (n : ℤ) (Int.natCast_nonneg n) U y
  change AlgebraicGeometry.reesToBase I U
    ((reesSituationModel I).sectionHom U
      (reesChartHom I ⟨U.1, U.2⟩
        (DirectSum.of ((reesSheafGradedAlgebra I).sectionPieces U.1) n y))) = _
  refine Eq.trans (congrArg (fun z ↦ AlgebraicGeometry.reesToBase I U
    ((reesSituationModel I).sectionHom U z)) h1) ?_
  refine Eq.trans (congrArg (AlgebraicGeometry.reesToBase I U) h2) ?_
  exact h3.trans (h4.trans h5)

end DCAG.Blowup

end
