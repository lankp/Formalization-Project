/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartAffineTensorGerm.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtalePointFibreGerms

/-!
# The germ of a section in the base change of the Zariski stalk

Let $X$ be an algebraic space over $S$, let $F$ be an $𝒪_X$-module and let $V$ be a small étale
neighbourhood of a geometric point $x̄$, with chart $U$ and point $u ∈ U$. This file defines the map
from the sections of $F$ over an open $W ∋ u$ of $U$ to $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$ that sends a
section to $1 ⊗ t_u$.

## Main definitions

* `AlgebraicGeometry.Space.chartZariskiFibreTensor`: the tensor product $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$.
* `AlgebraicGeometry.Space.chartAffineTensorGerm`: the map $t ↦ 1 ⊗ t_u$, semilinear along the germ
  map of regular functions.
* `AlgebraicGeometry.Space.affineRingGermHom`: the same map, semilinear along restriction to a
  refinement followed by the germ map there.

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

/-- The tensor product $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$ of the stalk of $F$ at a point $u$ of a chart $U$
with the étale local ring of $X$, a module over the fibre of the structure sheaf at the point of the
small étale site. It is the stalk $F_{x̄}$ if $F$ is quasi-coherent ([Stacks, Tag 05VP]). Its
elements live in `Type u`. -/
noncomputable abbrev chartZariskiFibreTensor {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX) :
    ModuleCat.{u} ↥(etalePointFiber B S hS hX x) :=
  (ModuleCat.extendScalars (chartZariskiFiberToEtaleFiber B S hS hX V)).obj
    (chartZariskiModuleStalkLarge B S hS hX V F)

/-- A regular function on the étale chart of an open $W$ of the chart is the image of its transport
to $Γ(U, W)$. -/
theorem chartRestrictionRingHom_app_topIso {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (a : chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W)) :
    ((chartRestrictionRingHom B S hS hX V.chart).app (op W)).hom (W.topIso.hom a) = a :=
  (chartRestrictionRingHom_app_apply B S hS hX V W (W.topIso.hom a)).trans
    (ConcreteCategory.congr_hom W.topIso.hom_inv_id a)

/-- The comparison of the two fibres sends the Zariski germ of a function on $W$ to its germ at the
geometric point. -/
theorem chartZariskiFiberToEtaleFiber_topIso {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W)
    (a : chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W)) :
    chartZariskiFiberToEtaleFiber B S hS hX V
        ((chartZariskiPoint B S hS X V).toPresheafFiber W ⟨⟨hw⟩⟩
          (chartZariskiRingSheaf B S hS V).obj (W.topIso.hom a)) =
      pointRingGerm B S hS hX (chartOpenNeighborhood B S hS V W hw) a :=
  (chartZariskiFiberToEtaleFiber_apply B S hS hX V W hw (W.topIso.hom a)).trans
    (congrArg (pointRingGerm B S hS hX (chartOpenNeighborhood B S hS V W hw))
      (chartRestrictionRingHom_app_topIso B S hS hX V W a))

/-- The Zariski germ map of sections over $W$ is semilinear along the Zariski germ map of functions.
-/
theorem chartZariskiSectionGermLarge_smul' {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (a : chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
    (t : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    chartZariskiSectionGermLarge B S hS hX V F W hw (a • t) =
      (chartZariskiPoint B S hS X V).toPresheafFiber W ⟨⟨hw⟩⟩
          (chartZariskiRingSheaf B S hS V).obj (W.topIso.hom a) •
        chartZariskiSectionGermLarge B S hS hX V F W hw t := by
  refine Eq.trans (congrArg (chartZariskiSectionGermLarge B S hS hX V F W hw)
    (congrArg (fun y ↦ y • t) (chartRestrictionRingHom_app_topIso B S hS hX V W a).symm)) ?_
  exact chartZariskiSectionGermLarge_smul B S hS hX V F W hw (W.topIso.hom a) t

/-- The germ map at $x̄$ of the regular functions on the étale chart of an open $W$ of the chart. -/
noncomputable abbrev chartOpenRingGerm {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) :
    chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W) →+*
      ↥(etalePointFiber B S hS hX x) :=
  pointRingGerm B S hS hX (chartOpenNeighborhood B S hS V W hw)

/-- The map $t ↦ 1 ⊗ t_u$ is semilinear along the germ map of regular functions. -/
private theorem one_tmul_chartZariskiSectionGermLarge_smul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (a : chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
    (t : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    ((1 : ↥(etalePointFiber B S hS hX x)) ⊗ₜ[↥(chartZariskiFiber B S hS V),
        chartZariskiFiberToEtaleFiber B S hS hX V]
      chartZariskiSectionGermLarge B S hS hX V F W hw (a • t) :
        ↥(chartZariskiFibreTensor B S hS hX V F)) =
      chartOpenRingGerm B S hS hX V W hw a •
        show ↥(chartZariskiFibreTensor B S hS hX V F) from
          (1 : ↥(etalePointFiber B S hS hX x)) ⊗ₜ[↥(chartZariskiFiber B S hS V),
            chartZariskiFiberToEtaleFiber B S hS hX V]
          chartZariskiSectionGermLarge B S hS hX V F W hw t := by
  let : Module ↥(chartZariskiFiber B S hS V) ↥(etalePointFiber B S hS hX x) :=
    Module.compHom _ (chartZariskiFiberToEtaleFiber B S hS hX V)
  refine Eq.trans (congrArg (fun z ↦ (1 : ↥(etalePointFiber B S hS hX x)) ⊗ₜ[
    ↥(chartZariskiFiber B S hS V), chartZariskiFiberToEtaleFiber B S hS hX V] z)
    (chartZariskiSectionGermLarge_smul' B S hS hX V F W hw a t)) ?_
  refine Eq.trans (TensorProduct.smul_tmul
    ((chartZariskiPoint B S hS X V).toPresheafFiber W ⟨⟨hw⟩⟩
      (chartZariskiRingSheaf B S hS V).obj (W.topIso.hom a))
    (1 : ↥(etalePointFiber B S hS hX x))
    (chartZariskiSectionGermLarge B S hS hX V F W hw t)).symm ?_
  refine Eq.trans ?_ (ModuleCat.ExtendScalars.smul_tmul
    (chartZariskiFiberToEtaleFiber B S hS hX V)
    (pointRingGerm B S hS hX (chartOpenNeighborhood B S hS V W hw) a)
    (1 : ↥(etalePointFiber B S hS hX x))
    (chartZariskiSectionGermLarge B S hS hX V F W hw t)).symm
  exact congrArg (fun y ↦ (y * 1) ⊗ₜ[↥(chartZariskiFiber B S hS V),
      chartZariskiFiberToEtaleFiber B S hS hX V]
      chartZariskiSectionGermLarge B S hS hX V F W hw t)
    (chartZariskiFiberToEtaleFiber_topIso B S hS hX V W hw a)

/-- The map from the sections of $F$ over an open $W ∋ u$ of the chart to $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$
that sends $t$ to $1 ⊗ t_u$. It is semilinear along the germ map of regular functions. -/
noncomputable def chartAffineTensorGerm {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W) :
    F.val.obj (op ((chartOpens B S hS V.chart).obj W)) →ₛₗ[
        chartOpenRingGerm B S hS hX V W hw]
      ↥(chartZariskiFibreTensor B S hS hX V F) where
  toFun t := (1 : ↥(etalePointFiber B S hS hX x)) ⊗ₜ[↥(chartZariskiFiber B S hS V),
      chartZariskiFiberToEtaleFiber B S hS hX V]
    chartZariskiSectionGermLarge B S hS hX V F W hw t
  map_add' t t' := by
    let : Module ↥(chartZariskiFiber B S hS V) ↥(etalePointFiber B S hS hX x) :=
      Module.compHom _ (chartZariskiFiberToEtaleFiber B S hS hX V)
    refine Eq.trans (congrArg (fun z ↦ (1 : ↥(etalePointFiber B S hS hX x)) ⊗ₜ[
      ↥(chartZariskiFiber B S hS V), chartZariskiFiberToEtaleFiber B S hS hX V] z)
      (map_add (chartZariskiSectionGermLarge B S hS hX V F W hw) t t')) ?_
    exact TensorProduct.tmul_add _ _ _
  map_smul' a t := by exact one_tmul_chartZariskiSectionGermLarge_smul B S hS hX V F W hw a t

/-- The restriction of regular functions from an open $W$ of the chart to a small étale
neighbourhood that refines it. -/
noncomputable abbrev chartOpenRestrict {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) {N : SmallEtaleNeighborhood x}
    (φ : N ⟶ chartOpenNeighborhood B S hS V W hw) :
    chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W) →+*
      chartRing B S hS X hX N.chart :=
  chartRestrict (hF := hX) φ.hom

/-- The map `AlgebraicGeometry.Space.chartAffineTensorGerm`, semilinear along restriction to a
refinement followed by the germ map there. -/
noncomputable def affineRingGermHom {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    {N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw) :
    F.val.obj (op ((chartOpens B S hS V.chart).obj W)) →ₛₗ[
        (pointRingGerm B S hS hX N).comp (chartOpenRestrict B S hS hX V W hw φ)]
      ↥(chartZariskiFibreTensor B S hS hX V F) :=
  { chartAffineTensorGerm B S hS hX V F W hw with
    map_smul' := fun c t ↦ Eq.trans
      ((chartAffineTensorGerm B S hS hX V F W hw).map_smul' c t)
      (congrArg (fun y ↦ y • chartAffineTensorGerm B S hS hX V F W hw t)
        (pointRingGerm_map B S hS hX φ c).symm) }

end AlgebraicGeometry.Space

end
