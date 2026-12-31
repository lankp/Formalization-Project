/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartStalkTensorFibreBijective.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorFibreInverse

/-!
# The comparison of stalks at a geometric point and on a chart is bijective

Let $F$ be a quasi-coherent $𝒪_X$-module, let $V$ be a small étale neighbourhood of a geometric
point $x̄$ with chart $U$ and point $u$, and let $W ∋ u$ be an affine open of $U$. The maps
`AlgebraicGeometry.Space.chartStalkTensorFibreComparison` and
`AlgebraicGeometry.Space.chartStalkTensorFibreInverse` between $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄}$ and
$F_{x̄}$ are inverse to each other.

## Main results

* `AlgebraicGeometry.Space.chartStalkTensorFibre_leftInverse`,
  `AlgebraicGeometry.Space.chartStalkTensorFibre_rightInverse`: the two composites are the identity.
* `AlgebraicGeometry.Space.bijective_chartStalkTensorFibreComparison`: the canonical map over the
  fibre of the structure sheaf is bijective.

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

/-- The maps `AlgebraicGeometry.Space.inverseFamily` are semilinear along the germ maps of regular
functions. -/
theorem inverseFamily_smul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (U : SmallEtale B S hS X) (y : (etaleSitePoint B S hS X x hX).fiber.obj U)
    (a : chartRing B S hS X hX U) (s : F.val.obj (op U)) :
    inverseFamily B S hS hX V F W hw hW U y (a • s) =
      pointRingGerm B S hS hX ⟨U, y.1, y.2⟩ a •
        inverseFamily B S hS hX V F W hw hW U y s := by
  refine Eq.trans (congrArg (affineSectionDesc B S hS hX V F W hw hW
      (affineOverChart B S hS hX V W hw ⟨U, y.1, y.2⟩)
      (affineOverNbhd_isAffine B S hS hX V W hw ⟨U, y.1, y.2⟩))
    (F.val.map_smul (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).hom.op a s)) ?_
  refine Eq.trans ((affineSectionDesc B S hS hX V F W hw hW
      (affineOverChart B S hS hX V W hw ⟨U, y.1, y.2⟩)
      (affineOverNbhd_isAffine B S hS hX V W hw ⟨U, y.1, y.2⟩)).map_smulₛₗ
    (chartRestrict (hF := hX) (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).hom a)
    (F.val.map (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).hom.op s)) ?_
  exact congrArg (fun c ↦ c • inverseFamily B S hS hX V F W hw hW U y s)
    (pointRingGerm_map B S hS hX (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩) a)

/-- The map `AlgebraicGeometry.Space.chartStalkTensorFibreInverse` is linear over the fibre of the
structure sheaf. -/
theorem chartStalkTensorFibreInverse_smul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (r : ↥(etalePointFiber B S hS hX x))
    (z : ↥(geometricModuleStalkLarge B S hS hX x F)) :
    chartStalkTensorFibreInverse B S hS hX V F W hw hW (r • z) =
      r • chartStalkTensorFibreInverse B S hS hX V F W hw hW z :=
  DCAG.moduleStalkLargeDescOfCompatibleFamily_smul (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F
    (inverseFamily B S hS hX V F W hw hW) (inverseFamily_w B S hS hX V F W hw hW)
    (RingHom.id ↥(etalePointFiber B S hS hX x))
    (fun U y a s ↦ inverseFamily_smul B S hS hX V F W hw hW U y a s) r z

/-- Each element of $F_u$ is the germ of a section over an affine open that contains $u$ and is
contained in a given open. -/
theorem chartZariskiSectionGerm_jointly_surjective_affine {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (z : ↥(chartZariskiModuleStalkLarge B S hS hX V F)) :
    ∃ (W' : (etaleChartScheme B S hS V.chart).Opens) (_hle : W' ≤ W)
      (hw' : chartPoint B S hS X V ∈ W')
      (_ : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W')))
      (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W'))),
      chartZariskiSectionGermLarge B S hS hX V F W' hw' s = z := by
  obtain ⟨W₁, hw₁, s₁, rfl⟩ := chartZariskiSectionGerm_jointly_surjective B S hS hX V F z
  obtain ⟨W', hW'aff, hw', hsub⟩ := exists_isAffineOpen_mem_and_subset
    (show chartPoint B S hS X V ∈ W ⊓ W₁ from ⟨hw, hw₁⟩)
  refine ⟨W', le_trans hsub inf_le_left, hw', hW'aff,
    F.val.map ((chartOpens B S hS V.chart).map
      (homOfLE (le_trans hsub inf_le_right))).op s₁, ?_⟩
  exact chartZariskiSectionGerm_map B S hS hX V F W₁ W'
    (homOfLE (le_trans hsub inf_le_right)) hw' hw₁ s₁

/-- The morphism of small étale neighbourhoods given by an inclusion $W' ⊆ W$ of opens of the chart
that contain $u$. -/
noncomputable abbrev chartOpenInclusion {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (W : (etaleChartScheme B S hS V.chart).Opens)
    (hw : chartPoint B S hS X V ∈ W) (W' : (etaleChartScheme B S hS V.chart).Opens)
    (hle : W' ≤ W) (hw' : chartPoint B S hS X V ∈ W') :
    chartOpenNeighborhood B S hS V W' hw' ⟶ chartOpenNeighborhood B S hS V W hw :=
  chartOpenNeighborhoodMap B S hS V (homOfLE hle) hw' hw

/-- For an affine open $W' ⊆ W$ that contains $u$, the maps
`AlgebraicGeometry.Space.affineSectionDesc` and `AlgebraicGeometry.Space.chartAffineTensorGerm` of
$W'$ agree on the restrictions of sections over $W$. -/
theorem affineSectionDesc_chartOpen_aux {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (W' : (etaleChartScheme B S hS V.chart).Opens) (hle : W' ≤ W)
    (hw' : chartPoint B S hS X V ∈ W')
    (hW' : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W')))
    (t : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    affineSectionDesc B S hS hX V F W hw hW
          (chartOpenInclusion B S hS V W hw W' hle hw') hW'
        (F.val.map (chartOpenInclusion B S hS V W hw W' hle hw').hom.op t) =
      chartAffineTensorGerm B S hS hX V F W' hw'
        (F.val.map (chartOpenInclusion B S hS V W hw W' hle hw').hom.op t) := by
  refine Eq.trans (affineSectionDesc_restrict B S hS hX V F W hw hW
    (chartOpenInclusion B S hS V W hw W' hle hw') hW' t) ?_
  exact (congrArg (fun w : ↥(chartZariskiModuleStalkLarge B S hS hX V F) ↦
      (1 : ↥(etalePointFiber B S hS hX x)) ⊗ₜ[↥(chartZariskiFiber B S hS V),
        chartZariskiFiberToEtaleFiber B S hS hX V] w)
    (chartZariskiSectionGerm_map B S hS hX V F W W' (homOfLE hle) hw' hw t)).symm

/-- Two semilinear maps on the sections over an affine small étale neighbourhood of an affine open
$W$ agree if they agree on the restrictions of sections over $W$. -/
private theorem semilinear_ext_of_chartOpenRestrict {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {M : SmallEtaleNeighborhood x} (φ : M ⟶ chartOpenNeighborhood B S hS V W hw)
    (hM : IsAffine (chartScheme M.chart)) {E P : Type u} [CommRing E] [AddCommGroup P]
    [Module E P] (l : chartRing B S hS X hX M.chart →+* E)
    (h₁ h₂ : F.val.obj (op M.chart) →ₛₗ[l] P)
    (he : ∀ t : F.val.obj (op ((chartOpens B S hS V.chart).obj W)),
      h₁ (chartOpenRestrictLinear B S hS hX V F W hw φ t) =
        h₂ (chartOpenRestrictLinear B S hS hX V F W hw φ t)) :
    h₁ = h₂ := by
  let : Algebra (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (chartRing B S hS X hX M.chart) := chartOpenAlgebra B S hS hX V W hw φ
  let : Module (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (F.val.obj (op M.chart)) := chartOpenSectionsModule B S hS hX V F W hw φ
  let : IsScalarTower (chartRing B S hS X hX ((chartOpens B S hS V.chart).obj W))
      (chartRing B S hS X hX M.chart) (F.val.obj (op M.chart)) :=
    chartSections_isScalarTower F φ.hom
  exact baseChangeDesc_unique (chartOpenRestrictLinear B S hS hX V F W hw φ)
    (isCartesianOnAffineCharts_of_isQuasicoherentOnSite B S hS X hX F inferInstance
      ((chartOpens B S hS V.chart).obj W) M.chart hW hM φ.hom) l h₁ h₂ he

/-- For an affine open $W' ⊆ W$ that contains $u$, the map
`AlgebraicGeometry.Space.affineSectionDesc` of $W'$ is $s ↦ 1 ⊗ s_u$. -/
theorem affineSectionDesc_chartOpen {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (W' : (etaleChartScheme B S hS V.chart).Opens) (hle : W' ≤ W)
    (hw' : chartPoint B S hS X V ∈ W')
    (hW' : IsAffine (chartScheme (chartOpenNeighborhood B S hS V W' hw').chart))
    (s : F.val.obj (op (chartOpenNeighborhood B S hS V W' hw').chart)) :
    affineSectionDesc B S hS hX V F W hw hW
        (chartOpenInclusion B S hS V W hw W' hle hw') hW' s =
      chartAffineTensorGerm B S hS hX V F W' hw' s := by
  exact DFunLike.congr_fun (semilinear_ext_of_chartOpenRestrict B S hS hX V F W hw hW
    (chartOpenInclusion B S hS V W hw W' hle hw') hW'
    (pointRingGerm B S hS hX (chartOpenNeighborhood B S hS V W' hw'))
    (affineSectionDesc B S hS hX V F W hw hW
      (chartOpenInclusion B S hS V W hw W' hle hw') hW')
    (chartAffineTensorGerm B S hS hX V F W' hw')
    (affineSectionDesc_chartOpen_aux B S hS hX V F W hw hW W' hle hw' hW')) s

/-- The map `AlgebraicGeometry.Space.chartStalkTensorFibreInverse` sends the germ $s_{x̄}$ of a
section over an affine open $W' ⊆ W$ to $1 ⊗ s_u$. -/
theorem chartStalkTensorFibreInverse_chartAffineGerm {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (W' : (etaleChartScheme B S hS V.chart).Opens) (hle : W' ≤ W)
    (hw' : chartPoint B S hS X V ∈ W')
    (hW' : IsAffine (chartScheme (chartOpenNeighborhood B S hS V W' hw').chart))
    (s : F.val.obj (op (chartOpenNeighborhood B S hS V W' hw').chart)) :
    chartStalkTensorFibreInverse B S hS hX V F W hw hW
        (DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
          (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F
          ((chartOpens B S hS V.chart).obj W')
          ⟨(chartOpenNeighborhood B S hS V W' hw').point,
            (chartOpenNeighborhood B S hS V W' hw').point_comp⟩ s) =
      chartAffineTensorGerm B S hS hX V F W' hw' s := by
  refine Eq.trans (chartStalkTensorFibreInverse_germ B S hS hX V F W hw hW
    ((chartOpens B S hS V.chart).obj W')
    ⟨(chartOpenNeighborhood B S hS V W' hw').point,
      (chartOpenNeighborhood B S hS V W' hw').point_comp⟩ s) ?_
  refine Eq.trans (affineSectionDesc_eq_of_over B S hS hX V F W hw hW
    (affineOverChart B S hS hX V W hw (chartOpenNeighborhood B S hS V W' hw'))
    (affineOverNbhd_isAffine B S hS hX V W hw (chartOpenNeighborhood B S hS V W' hw'))
    (affineOverHom B S hS hX V W hw (chartOpenNeighborhood B S hS V W' hw'))
    (chartOpenInclusion B S hS V W hw W' hle hw') hW' (𝟙 _) s) ?_
  refine Eq.trans (congrArg (affineSectionDesc B S hS hX V F W hw hW
      (chartOpenInclusion B S hS V W hw W' hle hw') hW')
    (ConcreteCategory.congr_hom (F.val.presheaf.map_id
      (op (chartOpenNeighborhood B S hS V W' hw').chart)) s)) ?_
  exact affineSectionDesc_chartOpen B S hS hX V F W hw hW W' hle hw' hW' s

/-- $a ⊗ s_u = a (1 ⊗ s_u)$. -/
private theorem tmul_chartZariskiSectionGermLarge {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (a : ↥(etalePointFiber B S hS hX x))
    (s : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    (a ⊗ₜ[↥(chartZariskiFiber B S hS V), chartZariskiFiberToEtaleFiber B S hS hX V]
        chartZariskiSectionGermLarge B S hS hX V F W hw s :
          ↥(chartZariskiFibreTensor B S hS hX V F)) =
      a • chartAffineTensorGerm B S hS hX V F W hw s :=
  ((ModuleCat.ExtendScalars.smul_tmul (chartZariskiFiberToEtaleFiber B S hS hX V) a 1
      (chartZariskiSectionGermLarge B S hS hX V F W hw s)).trans
    (congrArg (fun c : ↥(etalePointFiber B S hS hX x) ↦
        (c ⊗ₜ[↥(chartZariskiFiber B S hS V), chartZariskiFiberToEtaleFiber B S hS hX V]
          chartZariskiSectionGermLarge B S hS hX V F W hw s :
            ↥(chartZariskiFibreTensor B S hS hX V F))) (mul_one a))).symm

/-- The composite of the canonical map and `AlgebraicGeometry.Space.chartStalkTensorFibreInverse`
fixes the elements $a ⊗ s_u$. -/
private theorem chartStalkTensorFibreInverse_comparison_tmul {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (W' : (etaleChartScheme B S hS V.chart).Opens) (hle : W' ≤ W)
    (hw' : chartPoint B S hS X V ∈ W')
    (hW' : IsAffine (chartScheme (chartOpenNeighborhood B S hS V W' hw').chart))
    (a : ↥(etalePointFiber B S hS hX x))
    (s : F.val.obj (op (chartOpenNeighborhood B S hS V W' hw').chart)) :
    chartStalkTensorFibreInverse B S hS hX V F W hw hW
        (chartStalkTensorFibreComparison B S hS hX V F
          (a • chartAffineTensorGerm B S hS hX V F W' hw' s)) =
      a • chartAffineTensorGerm B S hS hX V F W' hw' s := by
  refine Eq.trans (congrArg (chartStalkTensorFibreInverse B S hS hX V F W hw hW)
    ((chartStalkTensorFibreComparison B S hS hX V F).hom.map_smul a
      (chartAffineTensorGerm B S hS hX V F W' hw' s))) ?_
  refine Eq.trans (chartStalkTensorFibreInverse_smul B S hS hX V F W hw hW a
    (chartStalkTensorFibreComparison B S hS hX V F
      (chartAffineTensorGerm B S hS hX V F W' hw' s))) ?_
  exact congrArg (a • ·)
    (Eq.trans (congrArg (chartStalkTensorFibreInverse B S hS hX V F W hw hW)
      (chartStalkTensorFibreComparison_germ B S hS hX V F W' hw' s))
      (chartStalkTensorFibreInverse_chartAffineGerm B S hS hX V F W hw hW W' hle hw' hW' s))

/-- The map `AlgebraicGeometry.Space.chartStalkTensorFibreInverse` is a left inverse of the
canonical map. -/
theorem chartStalkTensorFibre_leftInverse {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (z : ↥(chartZariskiFibreTensor B S hS hX V F)) :
    chartStalkTensorFibreInverse B S hS hX V F W hw hW
        (chartStalkTensorFibreComparison B S hS hX V F z) = z := by
  induction z using TensorProduct.inductionOn with
  | add y y' hy hy' =>
    refine Eq.trans (congrArg (chartStalkTensorFibreInverse B S hS hX V F W hw hW)
      (map_add (chartStalkTensorFibreComparison B S hS hX V F).hom y y')) ?_
    exact (map_add (chartStalkTensorFibreInverse B S hS hX V F W hw hW)
      (chartStalkTensorFibreComparison B S hS hX V F y)
      (chartStalkTensorFibreComparison B S hS hX V F y')).trans (congrArg₂ (· + ·) hy hy')
  | tmul a y =>
    obtain ⟨W', hle, hw', hW'aff, s, rfl⟩ :=
      chartZariskiSectionGerm_jointly_surjective_affine B S hS hX V F W hw y
    have ha := tmul_chartZariskiSectionGermLarge B S hS hX V F W' hw' a s
    refine Eq.trans (congrArg (fun w ↦ chartStalkTensorFibreInverse B S hS hX V F W hw hW
      (chartStalkTensorFibreComparison B S hS hX V F w)) ha) (Eq.trans ?_ ha.symm)
    exact chartStalkTensorFibreInverse_comparison_tmul B S hS hX V F W hw hW W' hle hw' hW'aff a s

/-- The germ map of the sections of $F$ over a small étale neighbourhood, semilinear along the germ
map of regular functions. -/
noncomputable def pointModuleGermSemilinear {x : GeometricPoint B S hS X}
    (F : Modules.{u, u} B S hS X hX) (M : SmallEtaleNeighborhood x) :
    F.val.obj (op M.chart) →ₛₗ[pointRingGerm B S hS hX M]
      ↥(geometricModuleStalkLarge B S hS hX x F) where
  toFun := DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F M.chart ⟨M.point, M.point_comp⟩
  map_add' := map_add _
  map_smul' := DCAG.moduleStalkLargeGerm_smul (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F M.chart ⟨M.point, M.point_comp⟩

/-- The composite of `AlgebraicGeometry.Space.affineSectionDesc` and the canonical map, as a
semilinear map. -/
noncomputable def comparisonAffineSectionDesc {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {M : SmallEtaleNeighborhood x} (φ : M ⟶ chartOpenNeighborhood B S hS V W hw)
    (hM : IsAffine (chartScheme M.chart)) :
    F.val.obj (op M.chart) →ₛₗ[pointRingGerm B S hS hX M]
      ↥(geometricModuleStalkLarge B S hS hX x F) where
  toFun z := chartStalkTensorFibreComparison B S hS hX V F
    (affineSectionDesc B S hS hX V F W hw hW φ hM z)
  map_add' z z' := by
    refine Eq.trans (congrArg (chartStalkTensorFibreComparison B S hS hX V F)
      (map_add (affineSectionDesc B S hS hX V F W hw hW φ hM) z z')) ?_
    exact map_add (chartStalkTensorFibreComparison B S hS hX V F).hom _ _
  map_smul' a z := by
    refine Eq.trans (congrArg (chartStalkTensorFibreComparison B S hS hX V F)
      ((affineSectionDesc B S hS hX V F W hw hW φ hM).map_smulₛₗ a z)) ?_
    exact (chartStalkTensorFibreComparison B S hS hX V F).hom.map_smul _ _

/-- The composite of `AlgebraicGeometry.Space.affineSectionDesc` and the canonical map agrees with
the germ map at $x̄$ on the restrictions of sections over $W$. -/
private theorem comparisonAffineSectionDesc_restrict {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {M : SmallEtaleNeighborhood x} (φ : M ⟶ chartOpenNeighborhood B S hS V W hw)
    (hM : IsAffine (chartScheme M.chart))
    (t : F.val.obj (op ((chartOpens B S hS V.chart).obj W))) :
    comparisonAffineSectionDesc B S hS hX V F W hw hW φ hM
        (chartOpenRestrictLinear B S hS hX V F W hw φ t) =
      pointModuleGermSemilinear B S hS hX F M
        (chartOpenRestrictLinear B S hS hX V F W hw φ t) := by
  refine Eq.trans (congrArg (chartStalkTensorFibreComparison B S hS hX V F)
    (affineSectionDesc_restrict B S hS hX V F W hw hW φ hM t)) ?_
  refine Eq.trans (chartStalkTensorFibreComparison_germ B S hS hX V F W hw t) ?_
  refine Eq.trans ?_ (DCAG.moduleStalkLargeGerm_w (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F φ.hom ⟨M.point, M.point_comp⟩ t).symm
  exact congrArg (fun c ↦ DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
      (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F
      ((chartOpens B S hS V.chart).obj W) c t)
    (show (⟨(chartOpenNeighborhood B S hS V W hw).point,
        (chartOpenNeighborhood B S hS V W hw).point_comp⟩ :
          (etaleSitePoint B S hS X x hX).fiber.obj ((chartOpens B S hS V.chart).obj W)) =
      (etaleSitePoint B S hS X x hX).fiber.map φ.hom ⟨M.point, M.point_comp⟩ from
      (Subtype.ext φ.point_comp).symm)

/-- The composite of `AlgebraicGeometry.Space.affineSectionDesc` and the canonical map is the germ
map at $x̄$. -/
theorem chartStalkTensorFibreComparison_affineSectionDesc {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    {M : SmallEtaleNeighborhood x} (φ : M ⟶ chartOpenNeighborhood B S hS V W hw)
    (hM : IsAffine (chartScheme M.chart)) (z : F.val.obj (op M.chart)) :
    chartStalkTensorFibreComparison B S hS hX V F
        (affineSectionDesc B S hS hX V F W hw hW φ hM z) =
      DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
        (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F M.chart ⟨M.point, M.point_comp⟩ z :=
  DFunLike.congr_fun (semilinear_ext_of_chartOpenRestrict B S hS hX V F W hw hW φ hM
    (pointRingGerm B S hS hX M) (comparisonAffineSectionDesc B S hS hX V F W hw hW φ hM)
    (pointModuleGermSemilinear B S hS hX F M)
    (comparisonAffineSectionDesc_restrict B S hS hX V F W hw hW φ hM)) z

/-- The map `AlgebraicGeometry.Space.chartStalkTensorFibreInverse` is a right inverse of the
canonical map. -/
theorem chartStalkTensorFibre_rightInverse {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W)))
    (z : ↥(geometricModuleStalkLarge B S hS hX x F)) :
    chartStalkTensorFibreComparison B S hS hX V F
        (chartStalkTensorFibreInverse B S hS hX V F W hw hW z) = z := by
  obtain ⟨U, y, t, rfl⟩ := DCAG.moduleStalkLargeGerm_jointly_surjective
    (etaleSitePoint B S hS X x hX) (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F z
  refine Eq.trans (congrArg (chartStalkTensorFibreComparison B S hS hX V F)
    (chartStalkTensorFibreInverse_germ B S hS hX V F W hw hW U y t)) ?_
  refine Eq.trans (chartStalkTensorFibreComparison_affineSectionDesc B S hS hX V F W hw hW
    (affineOverChart B S hS hX V W hw ⟨U, y.1, y.2⟩)
    (affineOverNbhd_isAffine B S hS hX V W hw ⟨U, y.1, y.2⟩)
    (F.val.map (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).hom.op t)) ?_
  refine Eq.trans (DCAG.moduleStalkLargeGerm_w (etaleSitePoint B S hS X x hX)
    (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F
    (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).hom
    ⟨(affineOverNbhd B S hS hX V W hw ⟨U, y.1, y.2⟩).point,
      (affineOverNbhd B S hS hX V W hw ⟨U, y.1, y.2⟩).point_comp⟩ t) ?_
  exact congrArg (fun c ↦ DCAG.moduleStalkLargeGerm (etaleSitePoint B S hS X x hX)
      (smallEtaleRingedTopos B S hS ⟨X, hX⟩).O F U c t)
    (Subtype.ext (affineOverHom B S hS hX V W hw ⟨U, y.1, y.2⟩).point_comp)

/-- Over the fibre of the structure sheaf, the canonical map $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$ is
bijective for quasi-coherent $F$. -/
theorem bijective_chartStalkTensorFibreComparison {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W))) :
    Function.Bijective (chartStalkTensorFibreComparison B S hS hX V F) :=
  ⟨Function.LeftInverse.injective (chartStalkTensorFibre_leftInverse B S hS hX V F W hw hW),
    Function.RightInverse.surjective (chartStalkTensorFibre_rightInverse B S hS hX V F W hw hW)⟩

end AlgebraicGeometry.Space

end
