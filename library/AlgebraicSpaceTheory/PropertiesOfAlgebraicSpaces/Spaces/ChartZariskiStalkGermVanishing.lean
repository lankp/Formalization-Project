/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartZariskiStalkGermVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartOpenNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartZariskiStalkGerm
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The vanishing criterion for a germ in the Zariski stalk of a chart restriction

## Main results

* `AlgebraicGeometry.Space.exists_restrict_eq_zero_of_chartZariskiSectionGerm_eq_zero`: a section of
  an `𝒪_X`-module over a Zariski open of an étale chart, whose germ at a point vanishes, restricts
  to zero on a smaller open containing the point.
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- If the germ of a section of `F` over a Zariski open `W` of the chart vanishes in the Zariski
stalk, then the section restricts to zero on some smaller open containing the point. -/
theorem exists_restrict_eq_zero_of_chartZariskiSectionGerm_eq_zero
    {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x)
    (F : Modules.{u, m} B S hS X hX) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W)
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W)))
    (hs : chartZariskiSectionGerm B S hS hX V F W hw s = 0) :
    ∃ (W' : (etaleChartScheme B S hS V.chart).Opens) (i : W' ⟶ W),
      chartPoint B S hS X V ∈ W' ∧
        F.val.map ((chartOpens B S hS V.chart).map i).op s = 0 := by
  let Y := etaleChartScheme B S hS V.chart
  let J := Opens.grothendieckTopology Y
  let M₀ := chartRestrictionPresheaf B S hS hX F V.chart
  let MU := restrictToChart B S hS hX F V.chart
  have : HasSheafify J AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  have : J.WEqualsLocallyBijective AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m} _
  let unit : M₀.presheaf ⟶ MU.val.presheaf := CategoryTheory.toSheafify J M₀.presheaf
  have : Presheaf.IsLocallyInjective J unit :=
    (inferInstance : Presheaf.IsLocallyInjective J (CategoryTheory.toSheafify J M₀.presheaf))
  obtain ⟨W₁, i₁, y₁, -, hres⟩ :=
    (DCAG.moduleStalkLargeGerm_eq_iff (chartZariskiPoint B S hS X V) Y.sheaf MU W ⟨⟨hw⟩⟩
      (unit.app (op W) (ULift.up s)) 0).mp (Eq.trans hs (map_zero _).symm)
  have hnat : unit.app (op W₁) (M₀.map i₁.op (ULift.up s)) = 0 :=
    (ConcreteCategory.congr_hom (unit.naturality i₁.op) (ULift.up s)).trans
      (hres.trans (map_zero _))
  obtain ⟨W₂, i₂, hi₂, y₂, -⟩ := (chartZariskiPoint B S hS X V).jointly_surjective _
    (Presheaf.equalizerSieve_mem J unit (M₀.map i₁.op (ULift.up s))
      (0 : M₀.obj (op W₁)) (hnat.trans (map_zero _).symm)) y₁
  exact ⟨W₂, i₂ ≫ i₁, y₂.down.down, congrArg ULift.down
    ((M₀.map_comp_apply i₁.op i₂.op (ULift.up s)).trans (hi₂.trans (map_zero _)))⟩

end AlgebraicGeometry.Space
