/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MeromorphicAffineOpenSeparated.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartPushBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleHomDescentSingleChart

/-!
# Sections of a sheaf of rings over a chart and its affine opens

## Main results

* `AlgebraicGeometry.Space.eq_of_openChart_restriction_eq_commRingCat`: two sections over an étale
  chart of a sheaf of commutative rings on the small étale site are equal if they agree on every
  affine open of the chart.

## References

* [Stacks Project, Tag 0EN6](https://stacks.math.columbia.edu/tag/0EN6)
* [Stacks Project, Tag 03ED](https://stacks.math.columbia.edu/tag/03ED)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe v u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- Two sections over an étale chart of a sheaf of commutative rings on the small étale site are
equal if they agree on every affine open of the chart. -/
theorem eq_of_openChart_restriction_eq_commRingCat
    (G : (SmallEtale B S hS F)ᵒᵖ ⥤ CommRingCat.{v})
    (hG : Presheaf.IsSheaf (SmallEtale.topology B S hS F) G) (U : SmallEtale B S hS F)
    {a b : G.obj (op U)}
    (h : ∀ O : (chartScheme U).Opens, IsAffineOpen O →
      (G.map (openChartInclusion B S hS F U O).op).hom a =
        (G.map (openChartInclusion B S hS F U O).op).hom b) :
    a = b := by
  refine hG.isSeparated U _ (ofArrows_openChartInclusion_mem_topology B S hS F U
    (fun O : (chartScheme U).affineOpens ↦ (O : (chartScheme U).Opens))
    (iSup_affineOpens_eq_top _)) a b ?_
  intro V f hf
  obtain ⟨O, g, rfl⟩ := Sieve.ofArrows.exists hf
  simp only [op_comp, G.map_comp, CommRingCat.comp_apply, h O.1 O.2]

end AlgebraicGeometry.Space

end
