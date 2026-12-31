/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/Blowup.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SetTheory.Affine
public import SchemeTheory.Divisors.ClassifyingMorphism
public import SchemeTheory.Divisors.ReesSituationComparison
public import SchemeTheory.Divisors.Transform.StandardChart

/-!
# The size of a blowup

The blowup of a scheme `X` in a quasi-coherent ideal has size at most that of `X`. It is covered by
the spectra of the affine blowup algebras `Γ(X, U)[I(U)/a]`, which are subrings of localizations of
`Γ(X, U)`, and there are at most `size X` of them.

## Main results

* `AlgebraicGeometry.Scheme.size_blowUp_le`
* `DCAG.Blowup.size_relativeProj_reesSituation_le`: the same for the relative `Proj` of the Rees
  algebra.

## References

* [Stacks Project, Tag 000P](https://stacks.math.columbia.edu/tag/000P)
* [Stacks Project, Tag 000Q](https://stacks.math.columbia.edu/tag/000Q)
* [Stacks Project, Tag 0804](https://stacks.math.columbia.edu/tag/0804)
* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
-/

@[expose] public section

open AlgebraicGeometry Cardinal CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The affine blowup algebra `Γ(X, U)[I(U)/a]` has at most `max ℵ₀ #Γ(X, U)` elements. -/
theorem mk_blowUpAffineChartRing_le (U : X.affineOpens) (a : I.ideal U) :
    #(blowUpAffineChartRing I U a) ≤ max ℵ₀ #Γ(X, U.1) :=
  (mk_le_of_injective Subtype.val_injective).trans
    (Cardinal.mk_le_of_isLocalization (Submonoid.powers (a : Γ(X, U.1)))
      (Localization.Away (a : Γ(X, U.1))))

/-- Each affine chart of a blowup has size at most that of the base. -/
theorem size_spec_blowUpAffineChartRing_le (U : X.affineOpens) (a : I.ideal U) :
    (Spec (CommRingCat.of (blowUpAffineChartRing I U a))).size ≤ X.size := by
  rw [Scheme.size_Spec]
  exact max_le X.aleph0_le_size ((mk_blowUpAffineChartRing_le I U a).trans
    (max_le X.aleph0_le_size (X.mk_sections_le_size U)))

/-- There are at most `size X` pairs of an affine open `U` and a section of `I(U)`. -/
theorem mk_sigma_ideal_le : #(Σ U : X.affineOpens, I.ideal U) ≤ X.size := by
  calc #(Σ U : X.affineOpens, I.ideal U)
      = Cardinal.sum (fun U : X.affineOpens ↦ #(I.ideal U)) := mk_sigma _
    _ ≤ #X.affineOpens * ⨆ U : X.affineOpens, #(I.ideal U) := sum_le_mk_mul_iSup _
    _ ≤ X.size * X.size := mul_le_mul X.mk_affineOpens_le_size
        (ciSup_le' fun U ↦ (mk_le_of_injective Subtype.val_injective).trans
          (X.mk_sections_le_size U)) (by positivity) (by positivity)
    _ = X.size := mul_eq_self X.aleph0_le_size

/-- The blowup of a scheme in a quasi-coherent ideal has size at most that of the scheme. -/
theorem Scheme.size_blowUp_le : (blowUp I).size ≤ X.size := by
  have : Nonempty (Σ U : X.affineOpens, I.ideal U) :=
    ⟨⟨⟨⊥, isAffineOpen_bot X⟩, 0⟩⟩
  refine (Scheme.size_le_of_iSup_eq_top
    (fun j : Σ U : X.affineOpens, I.ideal U ↦ (blowUpAffineChart I j.1 j.2).opensRange)
    (blowUpAffineChartCover I).iSup_opensRange).trans
    (max_le (mk_sigma_ideal_le I) (ciSup_le' fun j ↦ ?_))
  rw [← Scheme.size_congr (blowUpAffineChart I j.1 j.2).isoOpensRange]
  exact size_spec_blowUpAffineChartRing_le I j.1 j.2

end AlgebraicGeometry

namespace DCAG.Blowup

/-- The relative `Proj` of the Rees algebra of a quasi-coherent ideal has size at most that of the
base. -/
theorem size_relativeProj_reesSituation_le {X : Scheme.{u}} (ℐ : X.IdealSheafData) :
    (DCAG.Blowup.reesSituation ℐ).relativeProj.size ≤ X.size := by
  rw [Scheme.size_congr (reesSituationBlowUpIso ℐ)]
  exact Scheme.size_blowUp_le ℐ

end DCAG.Blowup

end
