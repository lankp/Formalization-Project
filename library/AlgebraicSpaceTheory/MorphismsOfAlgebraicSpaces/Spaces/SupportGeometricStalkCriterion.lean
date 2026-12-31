/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SupportGeometricStalkCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SupportChartZariski
public import Preliminaries.Tags.StacksAttribute

/-!
# The support of a quasi-coherent module and its geometric stalks

Let `F` be a quasi-coherent module on an algebraic space `X`. The support of the restriction of `F`
to an étale chart is the preimage of the support of `F`. A point of `X` lies in the support of `F`
if and only if the stalk of `F` at a given geometric point above it is not zero.

## References

* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
* [Stacks Project, Tag 07TY](https://stacks.math.columbia.edu/tag/07TY)
* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 04KA](https://stacks.math.columbia.edu/tag/04KA)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The support and the stalk at a geometric point -/

/-- Let `U` be an étale neighbourhood of the geometric point `x̄` with point `u`. The stalk `F_{x̄}`
of a quasi-coherent module `F` is not zero if and only if `u` lies in the support of `F|_U`. -/
theorem nontrivial_geometricModuleStalk_iff_mem_supp_restrictToChart
    (X : AlgebraicSpaces B S hS) {x : GeometricPoint B S hS X.1}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X.1 X.2)
    [F.IsQuasicoherentOnSite] :
    Nontrivial (geometricModuleStalk B S hS X x F) ↔
      chartPoint B S hS X.1 V ∈
        SheafOfModules.supp (restrictToChart B S hS X.2 F V.chart) := by
  let _ := isIso_chartStalkTensorComparison B S hS X.2 V F
  refine Iff.trans ?_
    (nontrivial_chartStalkTensorEtaleLocalRing_iff_mem_supp B S hS X.1 X.2 V F)
  exact (Equiv.ofBijective _ (ConcreteCategory.bijective_of_isIso
    (chartStalkTensorComparison B S hS X.2 V F))).nontrivial_congr.symm

/-! ### The support on an étale chart -/

/-- Let `F` be a quasi-coherent `𝒪_X`-module and `φ : U ⟶ X` an étale chart. The support of `φ^*F`
on the scheme `U` is the preimage of the support of `F`. -/
@[stacks 07TY "the support of a quasi-coherent module pulled back along an étale chart"]
theorem supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent
    (X : AlgebraicSpaces B S hS) (U : SmallEtale B S hS X.1)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite] :
    SheafOfModules.supp (restrictToChart B S hS X.2 F U) =
      (fun u ↦ pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))
          U.obj.hom
          ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm u)) ⁻¹'
        supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) := by
  have key (y : GeometricPoint B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))) :
      Nontrivial (geometricModuleStalk B S hS X (geometricPointMap U.obj.hom y) F) ↔
        pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U) y.image ∈
          SheafOfModules.supp (restrictToChart B S hS X.2 F U) :=
    nontrivial_geometricModuleStalk_iff_mem_supp_restrictToChart B S hS X
      (SmallEtaleNeighborhood.ofChartGeometricPoint B S hS X U y) F
  ext u
  have hyu : pointsToScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm u) = u :=
    (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).apply_symm_apply u
  constructor
  · intro hu
    obtain ⟨ybar, hybar⟩ := exists_geometricRepresentative B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U))
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj U)).symm u)
    refine (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F _).mpr
      ⟨geometricPointMap U.obj.hom ybar, ?_, (key ybar).mpr ?_⟩
    · exact (geometricPointMap_image U.obj.hom ybar).trans (congrArg _ hybar)
    · rwa [hybar, hyu]
  · intro hu
    obtain ⟨xbar, hlies, hnt⟩ :=
      (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X F _).mp hu
    obtain ⟨ybar, hyb, hval⟩ := exists_geometricPoint_lift_of_isEtale B S hS
      (isAlgebraicSpace_yoneda B S hS ((SmallEtale.toOver B S hS X.1).obj U)) X.2
      U.obj.hom (isEtale_chartToSpace B S hS X U) xbar _ hlies.symm
    have hxy : geometricPointMap U.obj.hom ybar = xbar := Subtype.ext hval
    have hmem := (key ybar).mp (hxy ▸ hnt)
    rwa [hyb, hyu] at hmem

/-! ### A geometric point above a given point -/

/-- Let `F` be a quasi-coherent `𝒪_X`-module and `x̄` a geometric point above the point `x` of `X`.
The point `x` lies in the support of `F` if and only if `F_{x̄}` is not zero. -/
@[stacks 07TZ "part (2), first equivalence: the support against the stalk at a geometric point"]
theorem mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk_of_liesOver
    (X : AlgebraicSpaces B S hS) (F : Modules.{u, u} B S hS X.1 X.2)
    [F.IsQuasicoherentOnSite] (x : GeometricPoint B S hS X.1)
    (pt : points B S hS X.1) (hx : x.LiesOver pt) :
    pt ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj F) ↔
      Nontrivial (geometricModuleStalk B S hS X x F) := by
  have := isCofiltered_smallEtaleNeighborhood B S hS X.1 X.2 x
  obtain ⟨V⟩ := (IsCofiltered.nonempty : Nonempty (SmallEtaleNeighborhood x))
  have hpt : pointsMap B S hS (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj V.chart))
      V.chart.obj.hom
      ((pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj V.chart)).symm
        (chartPoint B S hS X.1 V)) = pt := by
    have hsymm : (pointsEquivScheme B S hS ((SmallEtale.toOver B S hS X.1).obj V.chart)).symm
        (chartPoint B S hS X.1 V) = (neighborhoodPoint B S hS X.1 V).image :=
      (Equiv.symm_apply_eq _).2
        (chartPoint_ofChartGeometricPoint B S hS X V.chart
          (neighborhoodPoint B S hS X.1 V))
    rw [hsymm, neighborhoodPoint_image B S hS X.1 V]
    exact hx
  rw [nontrivial_geometricModuleStalk_iff_mem_supp_restrictToChart B S hS X V F,
    supp_restrictToChart_eq_preimage_supportOfSheaf_of_isQuasicoherent B S hS X V.chart F]
  exact Iff.of_eq (congrArg _ hpt.symm)

end AlgebraicGeometry.Space

end
