/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/EtalePointFibreGerms.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorComparison

/-!
# Germs in the fibre of the structure sheaf at a geometric point

## Main definitions

* `AlgebraicGeometry.Space.etalePointFiber`: the fibre of the structure sheaf of $X$ at the point of
  the small étale site given by a geometric point.
* `AlgebraicGeometry.Space.pointRingGerm`: the germ map from the regular functions on a small étale
  neighbourhood to this fibre.

## Main results

* `AlgebraicGeometry.Space.chartZariskiSectionGermLarge_smul`: the germ map of the sections of a
  module at the point of a chart is semilinear over the fibre of the structure sheaf there.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The fibre of the structure sheaf of $X$ at the point of the small étale site given by a
geometric point $x̄$. It is isomorphic to $𝒪_{X,x̄}$ by
`AlgebraicGeometry.Space.pointStalkRingEquiv` and lives in `Type u`. -/
noncomputable abbrev etalePointFiber (x : GeometricPoint B S hS X) : CommRingCat.{u} :=
  ((etaleSitePoint B S hS X x hX).presheafFiber (A := CommRingCat.{u})).obj
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj

/-- The germ map from the regular functions on a small étale neighbourhood of a geometric point to
the fibre of the structure sheaf. -/
noncomputable def pointRingGerm {x : GeometricPoint B S hS X}
    (N : SmallEtaleNeighborhood x) :
    chartRing B S hS X hX N.chart →+* ↥(etalePointFiber B S hS hX x) :=
  ((etaleSitePoint B S hS X x hX).toPresheafFiber N.chart ⟨N.point, N.point_comp⟩
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj).hom

/-- The germ of a regular function equals that of its restriction to a smaller small étale
neighbourhood. -/
theorem pointRingGerm_map {x : GeometricPoint B S hS X} {N M : SmallEtaleNeighborhood x}
    (φ : N ⟶ M) (a : chartRing B S hS X hX M.chart) :
    pointRingGerm B S hS hX N (chartRestrict (hF := hX) φ.hom a) =
      pointRingGerm B S hS hX M a :=
  ((etaleSitePoint B S hS X x hX).toPresheafFiber_w_apply φ.hom ⟨N.point, N.point_comp⟩
      (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj a).trans
    (congrArg (fun y ↦ (etaleSitePoint B S hS X x hX).toPresheafFiber M.chart y
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O.obj a)
      (show (etaleSitePoint B S hS X x hX).fiber.map φ.hom ⟨N.point, N.point_comp⟩ =
        ⟨M.point, M.point_comp⟩ from Subtype.ext φ.point_comp))

/-- The germ map `AlgebraicGeometry.Space.chartZariskiSectionGerm`, with values in the stalk as a
module over the fibre of the structure sheaf. -/
noncomputable abbrev chartZariskiSectionGermLarge {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    F.val.obj (op ((chartOpens B S hS V.chart).obj W)) →+
      ↥(chartZariskiModuleStalkLarge B S hS hX V F) :=
  chartZariskiSectionGerm B S hS hX V F W hw

/-- The germ map of the sections of a module over an open of the chart is semilinear along the germ
map of regular functions into the fibre of the structure sheaf of the chart. -/
theorem chartZariskiSectionGermLarge_smul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (r : (chartZariskiRingSheaf B S hS V).obj.obj (op W))
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartZariskiSectionGermLarge B S hS hX V F W hw
        ((show ((DCAG.SheafOfModules.Tensor.ringSheaf
                (smallEtaleRingedSite B S hS X hX).O)).obj.obj
            (op ((chartOpens B S hS V.chart).obj W)) from
          ((chartRestrictionRingHom B S hS hX V.chart).app (op W)).hom r) • s) =
      (chartZariskiPoint B S hS X V).toPresheafFiber W ⟨⟨hw⟩⟩
          (chartZariskiRingSheaf B S hS V).obj r •
        chartZariskiSectionGermLarge B S hS hX V F W hw s :=
  (chartZariskiSectionGerm_smul B S hS hX V F W hw r s).trans <|
    congrArg (fun c ↦ c • chartZariskiSectionGermLarge B S hS hX V F W hw s)
      (ConcreteCategory.congr_hom (Opens.germ_pointFiberStalkInv (chartPoint B S hS X V)
        (chartZariskiRingSheaf B S hS V).obj W hw) r)

end AlgebraicGeometry.Space

end
