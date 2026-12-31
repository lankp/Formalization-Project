/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjTwistQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import Mathlib.AlgebraicGeometry.Sites.Fpqc
public import Mathlib.CategoryTheory.Limits.Shapes.FunctorToTypes
public import Mathlib.CategoryTheory.Sites.Descent.DescentDataPrime
public import Mathlib.CategoryTheory.Sites.Descent.IsStack
public import Mathlib.CategoryTheory.Sites.PseudofunctorSheafOver
public import Mathlib.CategoryTheory.Sites.SubcanonicalOver
public import Preliminaries.SheavesOfModules.AffineBaseChange.Basic
public import Preliminaries.SheavesOfModules.SectionsColimit.Basic
public import SchemeTheory.CohomologyOfSchemes.AffinePushforward.Basic
public import SchemeTheory.Descent.QuasiCoherent.Effective
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwistGlue.Basic
public import SchemeTheory.ConstructionsOfSchemes.ProjGradedModuleQcoh.Quasicoherent
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.Descent.FpqcQuasicoherent

/-!
# The twists on a relative `Proj` are quasi-coherent

Let `A` be a quasi-coherent graded algebra over `S`. A family of modules on the relative `Proj` of
`A` which restrict to the twisting sheaves on `Proj A(U)`, for `U` affine in `S`, is quasi-coherent.

## Main definitions

* `chartIsoPreimage`: the preimage in the relative `Proj` of an affine open `U` is `Proj A(U)`.

## Main results

* `isQuasicoherent_piece`: if the homogeneous parts of a graded algebra on the relative `Proj`
  restrict to the twisting sheaves over all affine opens of the base, they are quasi-coherent.
* `opensRange_chart`: the image of the open immersion `Proj A(U) ⟶ Proj_S A` is the preimage of `U`.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01MB](https://stacks.math.columbia.edu/tag/01MB)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjTwists

namespace DCAG.AlgebraicGeometry.RelativeProjTwistQcoh

universe u

attribute [local implicit_reducible] TopCat.Sheaf sheafCompose
attribute [local instance_reducible] ProjectiveSpectrum.top

variable {S : Scheme.{u}} {A : SheafGradedAlgebra S}

/-- The image of the open immersion `Proj A(U) ⟶ Proj_S A` is the preimage of `U`. -/
theorem opensRange_chart (U : S.Opens) (hU : IsAffineOpen U) :
    ((relativeProj A).chart U hU).opensRange = (relativeProj A).toBase ⁻¹ᵁ U := by
  simpa using RelativeProjTwistGlue.chart_image_top (relativeProj A) U hU

/-- The preimage in the relative `Proj` of an affine open `U` is `Proj A(U)`. -/
def chartIsoPreimage (U : S.Opens) (hU : IsAffineOpen U) :
    ((relativeProj A).toBase ⁻¹ᵁ U : Scheme.{u}) ≅ AlgebraicGeometry.Proj (A.grading U) :=
  ((relativeProj A).scheme.isoOfEq (opensRange_chart U hU)).symm ≪≫
    ((relativeProj A).chart U hU).isoOpensRange.symm

/-- The isomorphism of the preimage of `U` with `Proj A(U)`, followed by the open immersion, is the
inclusion. -/
theorem chartIsoPreimage_hom_comp (U : S.Opens) (hU : IsAffineOpen U) :
    (chartIsoPreimage (A := A) U hU).hom ≫ (relativeProj A).chart U hU =
      ((relativeProj A).toBase ⁻¹ᵁ U).ι := by
  simp [chartIsoPreimage]

/-- If the homogeneous parts of a graded algebra on the relative `Proj` restrict to the twisting
sheaves over all affine opens of the base, they are quasi-coherent. -/
theorem isQuasicoherent_piece
    {algebra : SchemeGradedAlgebra (relativeProj A).scheme}
    (D : ChartData A algebra) (n : ℤ) : (algebra.piece n).IsQuasicoherent := by
  refine DCAG.Modules.isQuasicoherent_of_restrict (algebra.piece n)
    (fun U : S.affineOpens ↦ (relativeProj A).toBase ⁻¹ᵁ (U.1 : S.Opens))
    (RelativeProjTwistGlue.iSup_toBase_preimage_eq_top (relativeProj A)) ?_
  intro i
  obtain ⟨U, hU⟩ := i
  have : IsOpenImmersion ((relativeProj A).chart U hU) :=
    RelativeProjTwistGlue.isOpenImmersion_chart (relativeProj A) U hU
  have htw : (twistingSheaf (A.grading U) n).IsQuasicoherent := inferInstance
  have hqc := DCAG.Descent.isQuasicoherent_of_iso
    (X := AlgebraicGeometry.Proj (A.grading U)) (D.chartIso U hU n).symm htw
  have hqc' : (Scheme.Modules.restrict (Scheme.Modules.restrict (algebra.piece n)
      ((relativeProj A).chart U hU)) (chartIsoPreimage (A := A) U hU).hom).IsQuasicoherent := by
    have := hqc
    infer_instance
  exact DCAG.Descent.isQuasicoherent_of_iso
    (restrictIsoOfIsoOver (X := (relativeProj A).scheme)
      (Y := AlgebraicGeometry.Proj (A.grading U))
      (algebra.piece n) ((relativeProj A).chart U hU)
      ((relativeProj A).toBase ⁻¹ᵁ U)
      (chartIsoPreimage (A := A) U hU)
      (chartIsoPreimage_hom_comp U hU)) hqc'

end DCAG.AlgebraicGeometry.RelativeProjTwistQcoh

end
