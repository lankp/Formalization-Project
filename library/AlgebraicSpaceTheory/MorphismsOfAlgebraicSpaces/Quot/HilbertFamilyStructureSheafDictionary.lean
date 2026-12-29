/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/HilbertFamilyStructureSheafDictionary.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ProperBaseChange
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SubspacePreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Descent.EtaleLocal.FlatLocalAtSource
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.ClosedSubspaceQuotientFinitePresentation
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.ChartIdealSheafDataComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionCoherent
public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.ChartRestrictionFromSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionReadingsFunctor
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.CoherentChartSchemeRestriction
public import SchemeTheory.Divisors.Meromorphic.FittingIdeals
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartIdealSheafPreimage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedFiniteTypeOnCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleFinitenessEtaleChart
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.ClosedImmersionFinitePresentation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafDirectImage
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartComposition
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentationCancellation
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FiniteTypeProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.SeparationAxioms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SeparationMorphismProperties
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceFromQuasicoherentIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceQuotientQuasicoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ComplexesWithSupport
public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.Spaces.DefiningIdealFiniteTypeOfQuotient
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleIso
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardChartComparison
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperClosedSubset
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Properness.ProperSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk

/-!
# The dictionary of Stacks 0D00 between a closed subspace and its structure-sheaf quotient

Let `X` be an algebraic space over a scheme `S` of a big fppf site, let `g : X ⟶ T` be a
morphism to another algebraic space, and let `Z ⊆ X` be a closed subspace with inclusion
`i : Z ⟶ X`. Stacks 0D00 identifies the Hilbert functor of a morphism with the Quot functor of
its structure sheaf, by translating the conditions the Hilbert functor imposes on `Z ⟶ T` into
the conditions the Quot functor imposes on the quotient `𝒪_X ⟶ i_*𝒪_Z`. This file proves the
proper-support and flatness entries of that dictionary, in both directions, the computation
`Supp(i_*𝒪_Z) = |i|(|Z|)`, and the converse construction of a Hilbert family from a quotient.

## Main definitions

* `AlgebraicGeometry.Space.pushforwardStructureSheafIsoChartDirectImage`: the direct image
  `i_*𝒪_Z` of Stacks 03LU is isomorphic to the direct image along base change of étale charts.

## References

* [Stacks Project, Tag 0D00](https://stacks.math.columbia.edu/tag/0D00)
* [Stacks Project, Tag 0CZY](https://stacks.math.columbia.edu/tag/0CZY)
* [Stacks Project, Tag 0CZB](https://stacks.math.columbia.edu/tag/0CZB)
* [Stacks Project, Tag 0CZC](https://stacks.math.columbia.edu/tag/0CZC)
* [Stacks Project, Tag 0CZD](https://stacks.math.columbia.edu/tag/0CZD)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
* [Stacks Project, Tag 03XQ](https://stacks.math.columbia.edu/tag/03XQ)
* [Stacks Project, Tag 04FX](https://stacks.math.columbia.edu/tag/04FX)
* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05WT](https://stacks.math.columbia.edu/tag/05WT)
* [Stacks Project, Tag 082T](https://stacks.math.columbia.edu/tag/082T)
* [Stacks Project, Tag 084Q](https://stacks.math.columbia.edu/tag/084Q)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open DCAG.RingedSpace

attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian

namespace AlgebraicGeometry.Space

universe u

attribute [local instance] pointTopology

/- Instance search for pullbacks of presheaves on `BigFppfOver B S hS` times out under Lean
v4.35.0; supply the functor-category instance. (Not `private`: the exposed definitions below
cannot use private instances.) -/
local instance (priority := high) hasPullbacks_presheaf_hilbertFamilyStructureSheafDictionary
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} :
    HasPullbacks ((BigFppfOver B S hS)ᵒᵖ ⥤ Type u) :=
  functorCategoryHasLimitsOfShape

local instance (priority := high) hasPullback_presheaf_hilbertFamilyStructureSheafDictionary
    {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {Y Z W : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (f : Y ⟶ W) (g : Z ⟶ W) : HasLimit (cospan f g) :=
  HasLimitsOfShape.has_limit (cospan f g)

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The two spellings of the direct image of the structure sheaf -/

section Comparison

variable (X : AlgebraicSpaces B S hS) (Z : ClosedSubspaces B S hS X.1)

/-- The direct image `i_*𝒪_Z` of Stacks 03LU along the inclusion of a closed subspace is the
direct image along base change of étale scheme charts. -/
def pushforwardStructureSheafIsoChartDirectImage :
    pushforwardStructureSheaf B S hS X Z ≅
      chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
        (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩) :=
  modulePushforwardIsoChartDirectImage B S hS (subspaceInclusion B S hS X Z) Z.2.2 _

/-- The direct image of the structure sheaf of a closed subspace, in its chart spelling, is
quasi-coherent. -/
instance isQuasicoherentOnSite_chartDirectImage_structureSheafModule :
    (chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
      (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩)).IsQuasicoherentOnSite :=
  SheafOfModules.IsQuasicoherentOnSite.of_iso
    (pushforwardStructureSheafIsoChartDirectImage B S hS X Z)
    (isQuasicoherentOnSite_pushforwardStructureSheaf B S hS X Z)

/-! ### The support of the direct image of the structure sheaf -/

/-- **The support of `i_*𝒪_Z` is the point set of `Z`**, in the chart spelling of the direct
image.  For a closed subspace `Z` of an algebraic space `X` with inclusion `i`,

`Supp(i_*𝒪_Z) = |i|(|Z|)`. -/
theorem supportOfSheaf_chartDirectImage_structureSheafModule :
    supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        (chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
          (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩))) =
      Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
  refine Set.Subset.antisymm ?_ ?_
  · exact supportOfSheaf_smallEtaleAbelianPushforward_subset B S hS
      (subspaceInclusion B S hS X Z) Z.2.2
      ((SheafOfModules.toSheaf _).obj (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩))
  · exact range_subset_supportOfSheaf_chartDirectImage_structureSheafModule B S hS
      (subspaceInclusion B S hS X Z) Z.2.2

end Comparison

/-! ### The flatness entry of the dictionary -/

section Flatness

variable {X T : AlgebraicSpaces B S hS} (Z : ClosedSubspaces B S hS X.1)

/-- **Flatness of `Z ⟶ T` gives flatness of `i_*𝒪_Z` over `T`**, in the chart spelling of the
direct image: if the composite `Z ⟶ T` is flat, then the direct image along base change of
étale charts of the structure sheaf of `Z` is flat over `T`. This is the forward direction of
the flatness entry of the dictionary of Stacks 0D00. -/
theorem isFlatOver_chartDirectImage_structureSheafModule_of_isFlat (g : X ⟶ T)
    (hZ : IsFlat B S hS (Z.1.ι ≫ g.hom)) :
    IsFlatOver B S hS X.property g.hom
      (chartDirectImage.{u, u} B S hS (subspaceInclusion B S hS X Z) Z.2.2
        (structureSheafModule B S hS ⟨Z.1.toFunctor, Z.2.1⟩)) := by
  intro d u
  obtain ⟨p, hp⟩ := exists_fieldValuedPoint_schemePoint_eq B S hS d.U.obj.left u
  obtain ⟨xbar, hxbar⟩ := exists_geometricRepresentative B S hS X.1
    (pointsMap B S hS (yoneda.obj d.U.obj.left) d.U.obj.hom
      (p.class B S hS (yoneda.obj d.U.obj.left)))
  obtain ⟨q, hq, hu⟩ := exists_chartLift_of_chartPoint B S hS X.2 xbar d.U u ⟨p, hp, hxbar.symm⟩
  subst hu
  refine (isFlatOverAtOnChartDiagram_iff_isFlatOverAtGeometricPoint B S hS g _
    ⟨d.U, q, hq⟩ d.V d.g d.comm).2 ?_
  by_cases hmem : xbar.image ∈ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι)
  · obtain ⟨zbar, hz⟩ := exists_geometricPoint_map_eq_of_mem_range B S hS
      (subspaceInclusion B S hS X Z) Z.2.2 xbar hmem
    rw [← hz]
    exact (isFlat_comp_iff_isFlatOverAtGeometricPoint_chartDirectImage B S hS
      (subspaceInclusion B S hS X Z) Z.2.2 g).1 hZ zbar
  · refine isFlatOverAtGeometricPoint_of_subsingleton_geometricModuleStalk B S hS g _ xbar ?_
    rw [← not_nontrivial_iff_subsingleton]
    intro hnt
    refine hmem ?_
    rw [← supportOfSheaf_chartDirectImage_structureSheafModule B S hS X Z]
    exact (mem_supportOfSheaf_iff_nontrivial_geometricModuleStalk B S hS X _ xbar.image).2
      ⟨xbar, rfl, hnt⟩

/-- **Flatness of `Z ⟶ T` gives flatness of `i_*𝒪_Z` over `T`**, for the direct image of
Stacks 03LU. -/
theorem isFlatOver_pushforwardStructureSheaf_of_isFlat (g : X ⟶ T)
    (hZ : IsFlat B S hS (Z.1.ι ≫ g.hom)) :
    IsFlatOver B S hS X.property g.hom (pushforwardStructureSheaf B S hS X Z) :=
  IsFlatOver.of_iso B S hS X.property
    (pushforwardStructureSheafIsoChartDirectImage B S hS X Z).symm
    (isFlatOver_chartDirectImage_structureSheafModule_of_isFlat B S hS Z g hZ)

end Flatness

end AlgebraicGeometry.Space

end
