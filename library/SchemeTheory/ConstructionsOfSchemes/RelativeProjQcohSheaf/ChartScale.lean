/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/ChartScale.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.AffineScaleRepresentation
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartClassifyingTransport

/-!
# The maps `F_d ⟶ F_{ad}` and the morphisms to the relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, `U` an affine open of `S` and
`d, a ≥ 1`. An element of `F_d(T)` for `𝒜|_U` and its image in `F_{ad}(T)` give the same morphism
from `T` to the relative `Proj` of `𝒜`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.toProj_chartEquiv_scale`: the statement for the
  morphism to `Proj 𝒜(U)`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.Fd.chartHom_scale`: the statement for the morphism
  to the relative `Proj`.

## References

* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.Proj (degreeOpen)
open DCAG.AlgebraicGeometry.MorphismsIntoProj (toProj)
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S) (U : S.Opens)

/-- An element of `F_d(T)` for `𝒜|_U` and its image in `F_{ad}(T)` give the same morphism to
`Proj 𝒜(U)`. -/
theorem Fd.toProj_chartEquiv_scale (hU : IsAffineOpen U) {k a : ℕ} (hk : 0 < k) (ha : 0 < a)
    (T : Scheme.{u}) (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    toProj (A.grading U) (Fd.chartEquiv A U hU (Nat.mul_pos ha hk) T
        (Fd.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha) ξ))
      = toProj (A.grading U) (Fd.chartEquiv A U hU hk T ξ) := by
  have : IsAffine U.toScheme := hU
  have hqc : ∀ n : ℤ, ((situationAlgebra (A.restrict U.ι)).piece n).IsQuasicoherent :=
    fun n ↦ (A.restrict U.ι).isQuasicoherent n
  -- the chart-wise morphism read into `Proj 𝒜(U)`, for an arbitrary degree
  have key : ∀ (m : ℕ) (hm : 0 < m) (η : Fd (situationAlgebra (A.restrict U.ι)) (m : ℤ) T),
      toProj (A.grading U) (Fd.chartEquiv A U hU hm T η)
        = toProj ((A.restrict U.ι).grading (⊤ : U.toScheme.Opens))
            (Quadruple.classifyingHomOfClass hm hqc η.2)
          ≫ eqToHom (restrict_ι_proj A U) := by
    intro m hm η
    change (Quadruple.classifyingHomOfClass hm hqc η.2
        ≫ eqToHom (SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme A U m))
        ≫ (degreeOpen (A.grading U) m).ι = _
    rw [Category.assoc, eqToHom_comp_ι (restrict_ι_proj A U)
      (restrict_ι_degreeOpen_heq A U m)
      (SheafGradedAlgebra.restrict_ι_degreeOpen_toScheme A U m)]
    exact (Category.assoc _ _ _).symm
  rw [key _ (Nat.mul_pos ha hk) _, key _ hk ξ]
  exact congrArg (fun z ↦ z ≫ eqToHom (restrict_ι_proj A U))
    (Quadruple.toProj_classifyingHomOfClass_scale (B := A.restrict U.ι) hk ha T ξ)

/-- An element of `F_d(T)` for `𝒜|_U` and its image in `F_{ad}(T)` give the same morphism to the
relative `Proj` of `𝒜`. -/
theorem Fd.chartHom_scale (P : RelativeProjData A) (hU : IsAffineOpen U) {k a : ℕ}
    (hk : 0 < k) (ha : 0 < a) (T : Scheme.{u})
    (ξ : Fd (situationAlgebra (A.restrict U.ι)) (k : ℤ) T) :
    Fd.chartHom A U P hU (Nat.mul_pos ha hk) T
        (Fd.scale (show (0 : ℤ) < (a : ℤ) by exact_mod_cast ha) ξ)
      = Fd.chartHom A U P hU hk T ξ := by
  rw [Fd.chartHom_eq_comp A U P hU (Nat.mul_pos ha hk) T, Fd.chartHom_eq_comp A U P hU hk T]
  exact (Category.assoc _ _ _).symm.trans
    ((congrArg (fun z ↦ z ≫ P.chart U hU) (Fd.toProj_chartEquiv_scale A U hU hk ha T ξ)).trans
      (Category.assoc _ _ _))

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
