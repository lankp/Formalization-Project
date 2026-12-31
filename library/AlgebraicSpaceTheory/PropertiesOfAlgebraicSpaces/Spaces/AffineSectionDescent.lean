/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineSectionDescent.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.DescentAndAlgebraicSpaces.Spaces.QuasicoherentCartesianOnAffineCharts
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.BaseChangeDescent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartAffineTensorGerm
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction

/-!
# Germs of sections over an affine étale neighbourhood

Let $F$ be a quasi-coherent module on an algebraic space $X$, let $x̄$ be a geometric point, let $V$
be an étale neighbourhood, and let $W$ be an open of $V$ around the point whose chart is affine. If
$N$ is an étale neighbourhood over $W$ with affine chart, then $F(N)$ is the base change of $F(W)$,
and the germ map on $F(W)$ extends uniquely to $F(N)$.

## Main definitions

* `AlgebraicGeometry.Space.affineSectionDesc`: the extended germ map.
* `AlgebraicGeometry.Space.affineSectionDescComp`: its composite with the restriction along a
  refinement.

## Main results

* `AlgebraicGeometry.Space.affineSectionDesc_restrict`: its values on restricted sections.
* `AlgebraicGeometry.Space.affineSectionDesc_map`: it is compatible with refinements.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The regular functions on a refinement of the open $W$ of a chart, as an algebra over those on
$W$. -/
noncomputable abbrev chartOpenAlgebra {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) {N : SmallEtaleNeighborhood x}
    (φ : N ⟶ chartOpenNeighborhood B S hS V W hw) :
    Algebra (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (chartRing B S hS X hX N.chart) :=
  chartAlgebra (hF := hX) φ.hom

/-- The sections of $F$ over a refinement of $W$, as a module over the regular functions on $W$. -/
noncomputable abbrev chartOpenSectionsModule {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    {N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw) :
    Module (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (F.val.obj (op N.chart)) :=
  chartSectionsModule F φ.hom

/-- The restriction of sections from $W$ to a refinement, as a linear map over the regular functions
on $W$. -/
noncomputable abbrev chartOpenRestrictLinear {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    {N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw) :
    letI := chartOpenAlgebra B S hS hX V W hw φ
    letI := chartOpenSectionsModule B S hS hX V F W hw φ
    (F.val.obj (op ((chartOpens B S hS V.chart).obj W)) : Type u) →ₗ[
        chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W)]
      (F.val.obj (op N.chart) : Type u) :=
  chartRestrictLinear F φ.hom

/-- The germ map on the sections of a quasi-coherent module $F$ over an étale neighbourhood $N$ with
affine chart that lies over the affine open $W$. It is the unique semilinear extension of the germ
map on $F(W)$, since $F(N)$ is the base change of $F(W)$. -/
noncomputable def affineSectionDesc {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw)
    (hN : IsAffine (chartScheme N.chart)) :
    F.val.obj (op N.chart) →ₛₗ[pointRingGerm B S hS hX N]
      ↥(chartZariskiFibreTensor B S hS hX V F) := by
  letI := chartOpenAlgebra B S hS hX V W hw φ
  letI := chartOpenSectionsModule B S hS hX V F W hw φ
  letI : IsScalarTower (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (chartRing B S hS X hX N.chart) (F.val.obj (op N.chart)) :=
    chartSections_isScalarTower F φ.hom
  have hbij : Function.Bijective ((chartOpenRestrictLinear B S hS hX V F W hw φ).liftBaseChange
      (chartRing B S hS X hX N.chart)) :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX F inferInstance
      ((chartOpens B S hS V.chart).obj W) N.chart hW hN φ.hom
  exact baseChangeDesc (chartOpenRestrictLinear B S hS hX V F W hw φ) hbij
    (pointRingGerm B S hS hX N) (affineRingGermHom B S hS hX V F W hw φ)

/-- The germ map on $N$ agrees with `AlgebraicGeometry.Space.chartAffineTensorGerm` on the sections
restricted from $W$. -/
theorem affineSectionDesc_restrict {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw)
    (hN : IsAffine (chartScheme N.chart))
    (t : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    affineSectionDesc B S hS hX V F W hw hW φ hN (F.val.map φ.hom.op t) =
      chartAffineTensorGerm B S hS hX V F W hw t := by
  let := chartOpenAlgebra B S hS hX V W hw φ
  let := chartOpenSectionsModule B S hS hX V F W hw φ
  let : IsScalarTower (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (chartRing B S hS X hX N.chart) (F.val.obj (op N.chart)) :=
    chartSections_isScalarTower F φ.hom
  exact baseChangeDesc_apply _ _ _ _ t

/-- The germ map on $N$ after the restriction of sections along a refinement $N → M$, as a
semilinear map. -/
noncomputable def affineSectionDescComp {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {M N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw)
    (hN : IsAffine (chartScheme N.chart)) (k : N ⟶ M) :
    F.val.obj (op M.chart) →ₛₗ[pointRingGerm B S hS hX M]
      ↥(chartZariskiFibreTensor B S hS hX V F) where
  toFun s := affineSectionDesc B S hS hX V F W hw hW φ hN (F.val.map k.hom.op s)
  map_add' s s' := by
    refine Eq.trans (congrArg (affineSectionDesc B S hS hX V F W hw hW φ hN)
      (map_add (ConcreteCategory.hom (F.val.map k.hom.op)) s s')) ?_
    exact map_add (affineSectionDesc B S hS hX V F W hw hW φ hN) _ _
  map_smul' a s := by
    refine Eq.trans (congrArg (affineSectionDesc B S hS hX V F W hw hW φ hN)
      (F.val.map_smul k.hom.op a s)) ?_
    refine Eq.trans ((affineSectionDesc B S hS hX V F W hw hW φ hN).map_smulₛₗ
      (chartRestrict (hF := hX) k.hom a) (F.val.map k.hom.op s)) ?_
    exact congrArg (fun y ↦ y •
        affineSectionDesc B S hS hX V F W hw hW φ hN (F.val.map k.hom.op s))
      (pointRingGerm_map B S hS hX k a)

/-- The germ maps on $N$ and $M$ agree along each refinement $N → M$ over $W$. -/
theorem affineSectionDesc_map {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {M N : SmallEtaleNeighborhood x} (φ : N ⟶ chartOpenNeighborhood B S hS V W hw)
    (hN : IsAffine (chartScheme N.chart))
    (ψ : M ⟶ chartOpenNeighborhood B S hS V W hw) (hM : IsAffine (chartScheme M.chart))
    (k : N ⟶ M) (hk : k ≫ ψ = φ) (s : F.val.obj (op M.chart)) :
    affineSectionDesc B S hS hX V F W hw hW φ hN (F.val.map k.hom.op s) =
      affineSectionDesc B S hS hX V F W hw hW ψ hM s := by
  let := chartOpenAlgebra B S hS hX V W hw ψ
  let := chartOpenSectionsModule B S hS hX V F W hw ψ
  let : IsScalarTower (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (chartRing B S hS X hX M.chart) (F.val.obj (op M.chart)) :=
    chartSections_isScalarTower F ψ.hom
  have hbij : Function.Bijective ((chartOpenRestrictLinear B S hS hX V F W hw ψ).liftBaseChange
      (chartRing B S hS X hX M.chart)) :=
    isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX F inferInstance
      ((chartOpens B S hS V.chart).obj W) M.chart hW hM ψ.hom
  have hhom : ψ.hom.op ≫ k.hom.op = φ.hom.op :=
    congrArg (fun l ↦ (SmallEtaleNeighborhood.Hom.hom l).op) hk
  have he : ∀ t : F.val.obj (op ((chartOpens B S hS V.chart).obj W)),
      affineSectionDescComp B S hS hX V F W hw hW φ hN k
          (chartOpenRestrictLinear B S hS hX V F W hw ψ t) =
        affineSectionDesc B S hS hX V F W hw hW ψ hM
          (chartOpenRestrictLinear B S hS hX V F W hw ψ t) := by
    intro t
    have hcomp : F.val.map k.hom.op (F.val.map ψ.hom.op t) = F.val.map φ.hom.op t := by
      refine Eq.trans (ConcreteCategory.comp_apply (F.val.presheaf.map ψ.hom.op)
        (F.val.presheaf.map k.hom.op) t).symm ?_
      exact ConcreteCategory.congr_hom
        ((F.val.presheaf.map_comp ψ.hom.op k.hom.op).symm.trans
          (congrArg F.val.presheaf.map hhom)) t
    exact (congrArg (affineSectionDesc B S hS hX V F W hw hW φ hN) hcomp).trans
      ((affineSectionDesc_restrict B S hS hX V F W hw hW φ hN t).trans
        (affineSectionDesc_restrict B S hS hX V F W hw hW ψ hM t).symm)
  exact DFunLike.congr_fun (baseChangeDesc_unique
    (chartOpenRestrictLinear B S hS hX V F W hw ψ) hbij (pointRingGerm B S hS hX M)
    (affineSectionDescComp B S hS hX V F W hw hW φ hN k)
    (affineSectionDesc B S hS hX V F W hw hW ψ hM) he) s

end AlgebraicGeometry.Space

end
