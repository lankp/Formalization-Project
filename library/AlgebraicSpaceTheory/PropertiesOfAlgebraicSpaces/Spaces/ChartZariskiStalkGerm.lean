/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartZariskiStalkGerm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricStalkBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleStalkPointDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleRestrictionInverseImage

/-!
# Germs in the Zariski stalk of the restriction of a module to a chart

Let $F$ be an $𝒪_X$-module and let $V$ be a small étale neighbourhood of a geometric point of $X$,
with chart $U$ and point $u ∈ U$. This file defines the germ at $u$ of a section of $F$ over an open
$W ∋ u$ of $U$, in the stalk of the restriction of $F$ to $U$.

## Main definitions

* `AlgebraicGeometry.Space.toRestrictToChart`: the sheafification map from the sections of $F$ over
  the opens of an étale chart to the restriction of $F$ to the chart.
* `AlgebraicGeometry.Space.chartZariskiSectionGerm`: the germ map.

## Main results

* `AlgebraicGeometry.Space.chartZariskiSectionGerm_jointly_surjective`: each element of the stalk is
  a germ.
* `AlgebraicGeometry.Space.chartZariskiSectionGerm_map`: the germ of a section equals that of its
  restriction to a smaller open.
* `AlgebraicGeometry.Space.chartZariskiSectionGerm_smul`: the germ map is semilinear.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u m

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The sheafification map from the presheaf of sections of $F$ over the opens of an étale chart
to the restriction of $F$ to the chart. -/
noncomputable def toRestrictToChart (F : Modules.{u, m} B S hS X hX) (U : SmallEtale B S hS X) :
    PresheafOfModules.presheaf (R := (DCAG.commRingSheafToRingSheaf
        (J := Opens.grothendieckTopology (chartScheme U))
          (chartScheme U).sheaf).obj)
        (chartRestrictionPresheaf B S hS hX F U) ⟶
      PresheafOfModules.presheaf (SheafOfModules.val (R := DCAG.commRingSheafToRingSheaf
        (J := Opens.grothendieckTopology (chartScheme U))
          (chartScheme U).sheaf) (restrictToChart B S hS hX F U)) :=
  letI : HasSheafify (Opens.grothendieckTopology (chartScheme U))
      AddCommGrpCat.{max u m} := hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  CategoryTheory.toSheafify (Opens.grothendieckTopology (chartScheme U))
    (chartRestrictionPresheaf B S hS hX F U).presheaf

instance isLocallyInjective_toRestrictToChart (F : Modules.{u, m} B S hS X hX)
    (U : SmallEtale B S hS X) :
    Presheaf.IsLocallyInjective (Opens.grothendieckTopology (chartScheme U))
      (toRestrictToChart B S hS hX F U) :=
  letI : HasSheafify (Opens.grothendieckTopology (chartScheme U))
      AddCommGrpCat.{max u m} := hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  letI := GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m}
    (Opens.grothendieckTopology (chartScheme U)) (A := AddCommGrpCat.{max u m})
  inferInstanceAs (Presheaf.IsLocallyInjective _ (CategoryTheory.toSheafify _ _))

instance isLocallySurjective_toRestrictToChart (F : Modules.{u, m} B S hS X hX)
    (U : SmallEtale B S hS X) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology (chartScheme U))
      (toRestrictToChart B S hS hX F U) :=
  letI : HasSheafify (Opens.grothendieckTopology (chartScheme U))
      AddCommGrpCat.{max u m} := hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  letI := GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m}
    (Opens.grothendieckTopology (chartScheme U)) (A := AddCommGrpCat.{max u m})
  inferInstanceAs (Presheaf.IsLocallySurjective _ (CategoryTheory.toSheafify _ _))

/-- The sheafification map is linear over the functions on each open. -/
theorem toRestrictToChart_app_smul (F : Modules.{u, m} B S hS X hX) (U : SmallEtale B S hS X)
    (W : (Opens (etaleChartScheme B S hS U))ᵒᵖ)
    (a : (etaleChartScheme B S hS U).ringCatSheaf.obj.obj W)
    (t : (chartRestrictionPresheaf B S hS hX F U).obj W) :
    (toRestrictToChart B S hS hX F U).app W (a • t) =
      a • (toRestrictToChart B S hS hX F U).app W t := by
  let J := Opens.grothendieckTopology (etaleChartScheme B S hS U)
  let : HasSheafify J AddCommGrpCat.{max u m} :=
    hasSheafifyEssentiallySmallSite.{_, _, _, _, max u m} _ _
  have : J.WEqualsLocallyBijective AddCommGrpCat.{max u m} :=
    GrothendieckTopology.WEqualsLocallyBijective.ofEssentiallySmall.{_, _, _, _, max u m} _
  exact ((PresheafOfModules.toSheafify (𝟙 (etaleChartScheme B S hS U).ringCatSheaf.obj)
    (CategoryTheory.toSheafify J (chartRestrictionPresheaf B S hS hX F U).presheaf)).app
      W).hom.map_smul a t

/-- The germ at $u$ of a section of $F$ over an open $W ∋ u$ of the chart, in the stalk of the
restriction of $F$ to the chart. -/
noncomputable def chartZariskiSectionGerm {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    F.val.obj (op ((chartOpens B S hS V.chart).obj W)) →+
      chartZariskiModuleStalk B S hS X hX V F :=
  ((DCAG.moduleStalkLargeGerm (chartZariskiPoint B S hS X V)
      (etaleChartScheme B S hS V.chart).sheaf (restrictToChart B S hS hX F V.chart) W
      ⟨⟨hw⟩⟩).comp ((toRestrictToChart B S hS hX F V.chart).app (op W)).hom).comp
    (AddMonoidHom.mk' ULift.up fun _ _ ↦ rfl)

/-- Each element of the stalk at $u$ of the restriction of $F$ to the chart is the germ of a section
of $F$ over an open of the chart that contains $u$. -/
theorem chartZariskiSectionGerm_jointly_surjective {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (z : chartZariskiModuleStalk B S hS X hX V F) :
    ∃ (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
      (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))),
      chartZariskiSectionGerm B S hS hX V F W hw s = z := by
  obtain ⟨W, y, t, ht⟩ := DCAG.moduleStalkLargeGerm_exists_of_locallyBijective
    (chartZariskiPoint B S hS X V) (etaleChartScheme B S hS V.chart).sheaf
    (restrictToChart B S hS hX F V.chart) (toRestrictToChart B S hS hX F V.chart) z
  exact ⟨W, y.down.down, t.down, ht⟩

/-- The germ of the restriction of a section to a smaller open that contains $u$ is the germ of the
section. -/
theorem chartZariskiSectionGerm_map {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W W' : (etaleChartScheme B S hS V.chart).Opens) (i : W' ⟶ W)
    (hw' : chartPoint B S hS X V ∈ W') (hw : chartPoint B S hS X V ∈ W)
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartZariskiSectionGerm B S hS hX V F W' hw'
        (F.val.map ((chartOpens B S hS V.chart).map i).op s) =
      chartZariskiSectionGerm B S hS hX V F W hw s :=
  (congrArg (DCAG.moduleStalkLargeGerm (chartZariskiPoint B S hS X V)
      (etaleChartScheme B S hS V.chart).sheaf (restrictToChart B S hS hX F V.chart) W' ⟨⟨hw'⟩⟩)
    (ConcreteCategory.congr_hom ((toRestrictToChart B S hS hX F V.chart).naturality i.op)
      (ULift.up s))).trans
    (DCAG.moduleStalkLargeGerm_w (chartZariskiPoint B S hS X V)
      (etaleChartScheme B S hS V.chart).sheaf (restrictToChart B S hS hX F V.chart) i ⟨⟨hw'⟩⟩
      ((toRestrictToChart B S hS hX F V.chart).app (op W) (ULift.up s)))

/-- The germ of $as$ is the product of the germ of $a$ in the local ring of the chart and the germ
of $s$, for a regular function $a$ and a section $s$ of $F$ over an open of the chart. -/
theorem chartZariskiSectionGerm_smul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, m} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (a : (etaleChartScheme B S hS V.chart).ringCatSheaf.obj.obj (op W))
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartZariskiSectionGerm B S hS hX V F W hw
        ((show ((DCAG.SheafOfModules.Tensor.ringSheaf
                (smallEtaleRingedSite B S hS X hX).O)).obj.obj
            (op ((chartOpens B S hS V.chart).obj W)) from
          ((chartRestrictionRingHom B S hS hX V.chart).app (op W)).hom a) • s) =
      (etaleChartScheme B S hS V.chart).presheaf.germ W (chartPoint B S hS X V) hw a •
        chartZariskiSectionGerm B S hS hX V F W hw s := by
  let Y := etaleChartScheme B S hS V.chart
  let p := chartZariskiPoint B S hS X V
  let germ := DCAG.moduleStalkLargeGerm p Y.sheaf (restrictToChart B S hS hX F V.chart) W ⟨⟨hw⟩⟩
  let t := (toRestrictToChart B S hS hX F V.chart).app (op W) (ULift.up s)
  refine Eq.trans (congrArg germ
    (toRestrictToChart_app_smul B S hS hX F V.chart (op W) a (ULift.up s))) ?_
  refine Eq.trans (DCAG.moduleStalkLargeGerm_smul p Y.sheaf
    (restrictToChart B S hS hX F V.chart) W ⟨⟨hw⟩⟩ a t) ?_
  exact congrArg (fun c : (p.presheafFiber (A := CommRingCat.{u})).obj Y.sheaf.obj ↦ c • germ t)
    (ConcreteCategory.congr_hom
      (Opens.germ_pointFiberStalkInv (chartPoint B S hS X V) Y.presheaf W hw) a).symm

end AlgebraicGeometry.Space

end
