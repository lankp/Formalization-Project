/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjDegreeOne/Chart.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.GradedAlgebraBridge
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.DegreeSection
public import SchemeTheory.ConstructionsOfSchemes.RelativeProjTwists.Statement

/-!
# Sections of the twists of a relative `Proj` over an open of a chart

Over an affine open `U` of the base, the restriction of the twist of degree `n` of a relative `Proj`
to the chart `Proj Γ(U, 𝒜)` is the twisting sheaf `𝒪(n)`. `RelativeProjTwists.ChartData.mapSection`
carries a section of `𝒪(n)` over an open `V` of the chart to a section of the twist over the image
of `V`.

## Main results

* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.mapSection_surjective`: this map is surjective.
* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.mapSection_res`: it commutes with restriction.
* `DCAG.AlgebraicGeometry.RelativeProjDegreeOne.mapSection_smul`: it is semilinear for the
  isomorphism of the functions on `V` with those on its image.

## References

* [Stacks Project, Tag 01NR](https://stacks.math.columbia.edu/tag/01NR)
* [Stacks Project, Tag 01O4](https://stacks.math.columbia.edu/tag/01O4)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry
open AlgebraicGeometry.ProjectiveSpectrum.Proj
open DCAG.AlgebraicGeometry.RelativeProjBridge
open DCAG.AlgebraicGeometry.RelativeProj

namespace DCAG.AlgebraicGeometry.RelativeProjDegreeOne

universe u

/-- The components over an open of the two directions of an isomorphism of sheaves of modules are
inverse to each other. -/
theorem iso_inv_hom_app {C : Type*} [Category* C] {J : GrothendieckTopology C}
    {R : Sheaf J RingCat.{u}} {M N : SheafOfModules.{u} R} (e : M ≅ N)
    (W : Cᵒᵖ) (x : (M.val.obj W : Type u)) :
    (e.inv.val.app W) ((e.hom.val.app W) x) = x :=
  congrArg (fun φ : M ⟶ M ↦ (φ.val.app W) x) e.hom_inv_id

variable {S : Scheme.{u}} {A : SheafGradedAlgebra.{u} S}
  {algebra : RelativeProjTwists.SchemeGradedAlgebra (relativeProj A).scheme}
  (C : RelativeProjTwists.ChartData A algebra)
  (U : S.Opens) (hU : IsAffineOpen U) (n : ℤ)

/-- Every section of the twist over the image of an open `V` of the chart comes from a section of
`𝒪(n)` over `V`. -/
theorem mapSection_surjective
    (V : (AlgebraicGeometry.Proj (A.grading U)).Opens) :
    letI := C.chart_isOpenImmersion U hU
    Function.Surjective (C.mapSection U hU n V) := by
  let := C.chart_isOpenImmersion U hU
  intro t
  refine ⟨(C.chartIso U hU n).hom.val.app (op V)
    ((Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU) (algebra.piece n) V).inv t),
    ?_⟩
  change (Scheme.Modules.restrictAppIso ((relativeProj A).chart U hU) (algebra.piece n) V).hom
      ((C.chartIso U hU n).inv.val.app (op V)
        ((C.chartIso U hU n).hom.val.app (op V) _)) = t
  exact (congrArg _ (iso_inv_hom_app (C.chartIso U hU n) (op V) _)).trans
    (Iso.inv_hom_id_apply _ _)

/-- The map `mapSection` commutes with restriction to a smaller open of the chart. -/
theorem mapSection_res {V₁ V₂ : (AlgebraicGeometry.Proj (A.grading U)).Opens}
    (h : V₂ ≤ V₁) (a : (twistingSheaf (A.grading U) n).val.obj (op V₁)) :
    letI := C.chart_isOpenImmersion U hU
    (algebra.piece n).val.map
        (homOfLE (Scheme.Hom.image_mono ((relativeProj A).chart U hU) h)).op
        (C.mapSection U hU n V₁ a) =
      C.mapSection U hU n V₂
        ((twistingSheaf (A.grading U) n).val.map (homOfLE h).op a) := by
  let := C.chart_isOpenImmersion U hU
  exact (PresheafOfModules.naturality_apply (C.chartIso U hU n).inv.val (homOfLE h).op a).symm

/-- The map `mapSection` is semilinear for the isomorphism of the functions on an open of the chart
with those on its image. -/
theorem mapSection_smul (V : (AlgebraicGeometry.Proj (A.grading U)).Opens)
    (r : Γ(AlgebraicGeometry.Proj (A.grading U), V))
    (a : (twistingSheaf (A.grading U) n).val.obj (op V)) :
    letI := C.chart_isOpenImmersion U hU
    C.mapSection U hU n V
        (((show (AlgebraicGeometry.Proj (A.grading U)).Modules from
            twistingSheaf (A.grading U) n).smul r).asHom.hom a) =
      ((show (relativeProj A).scheme.Modules from algebra.piece n).smul
          ((((relativeProj A).chart U hU).appIso V).inv r)).asHom.hom
        (C.mapSection U hU n V a) := by
  let := C.chart_isOpenImmersion U hU
  exact (congrArg _ (((C.chartIso U hU n).inv.val.app (op V)).hom.map_smul r a)).trans
    (Scheme.Modules.smul_restrictAppIso_hom_apply _ _ _ _ _)

end DCAG.AlgebraicGeometry.RelativeProjDegreeOne

end
