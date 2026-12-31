/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeChartSectionsConverse.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentModules
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.CoherentStalkLocalProperties
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.WeaklyAssociatedVanishingConverse
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.SupportClosedFiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingNoetherian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleSupportInvariance
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricModuleStalk
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleAffineRefinement
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StalkIndependenceOfGeometricPoint
public import Mathlib.Algebra.Category.ModuleCat.AB
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.Defs
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceCokernels
public import Preliminaries.ModulesOnSites.Sheaf.SiteCoherenceKernels
public import Preliminaries.ModulesOnSites.Sheaf.ToposPushforwardModules.CommRingModuleData
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# Modules of finite type and their sections over affine étale charts

## Main results

* `AlgebraicGeometry.Space.generates_of_span_eq_top`: finitely many sections that span the sections
  over an affine étale chart generate the module locally on it.
* `AlgebraicGeometry.Space.isFiniteTypeOnSite_of_module_finite_sections`: a module cartesian on
  affine charts whose sections over every affine étale chart form a finite module is of finite type
  on the small étale site.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

variable {B S hS F hF}

/-- If `s` spans the sections over `U` as an `𝒪_F(U)`-module and `f : V ⟶ U` is a morphism of
charts, then the restriction to `V` of every section over `U` lies in the `𝒪_F(V)`-span of the
restrictions of `s`. -/
theorem chartRestrictLinear_mem_span_of_span_eq_top (G : Modules.{u, u} B S hS F hF)
    {U V : SmallEtale B S hS F} (f : V ⟶ U) {k : ℕ} (s : Fin k → G.val.obj (op U))
    (hspan : Submodule.span (chartRing B S hS F hF U) (Set.range s) = ⊤)
    (x : G.val.obj (op U)) :
    chartRestrictLinear G f x ∈
      Submodule.span (chartRing B S hS F hF V)
        (Set.range fun i ↦ chartRestrictLinear G f (s i)) := by
  classical
  have hx : x ∈ Submodule.span (chartRing B S hS F hF U) (Set.range s) := by
    rw [hspan]; exact Submodule.mem_top
  obtain ⟨b, hb⟩ := (Submodule.mem_span_range_iff_exists_fun
    (chartRing B S hS F hF U)).1 hx
  rw [← hb, map_sum]
  refine Submodule.sum_mem _ fun i _ ↦ ?_
  rw [chartRestrictLinear_smul G f (b i) (s i)]
  exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨i, rfl⟩)

/-- Let `G` be cartesian on affine charts and `f : V ⟶ U` a morphism of affine étale charts. If `s`
spans the sections of `G` over `U`, then the restrictions of `s` span the sections over `V`. -/
theorem span_chartRestrictLinear_eq_top (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U V : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V))
    (f : V ⟶ U) {k : ℕ} (s : Fin k → G.val.obj (op U))
    (hspan : Submodule.span (chartRing B S hS F hF U) (Set.range s) = ⊤) :
    Submodule.span (chartRing B S hS F hF V)
      (Set.range fun i ↦ chartRestrictLinear G f (s i)) = ⊤ := by
  refine eq_top_iff.2 (((surjective_sectionsBaseChange_iff G f).1
    (hG U V hU hV f).surjective).ge.trans (Submodule.span_le.2 ?_))
  rintro y ⟨x, rfl⟩
  exact chartRestrictLinear_mem_span_of_span_eq_top G f s hspan x

/-- Finitely many sections that span the sections over an affine étale chart generate the module
locally on this chart. -/
theorem generates_of_span_eq_top (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    {k : ℕ} (s : Fin k → G.val.obj (op U))
    (hspan : Submodule.span (chartRing B S hS F hF U) (Set.range s) = ⊤) :
    PresheafOfModules.Generates (SmallEtale.topology B S hS F) G.val s := by
  classical
  intro V f t
  obtain ⟨I, Y, a, hYaff, hcov, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS F V
  refine ⟨Sieve.ofArrows Y a, hcov, ?_⟩
  intro W g hg
  rw [Sieve.mem_ofArrows_iff] at hg
  obtain ⟨j, h, rfl⟩ := hg
  have hmemY : chartRestrictLinear G (a j) t ∈
      Submodule.span (chartRing B S hS F hF (Y j))
        (Set.range fun i ↦ chartRestrictLinear G (a j ≫ f) (s i)) :=
    span_chartRestrictLinear_eq_top G hG hU (hYaff j) (a j ≫ f) s hspan ▸ Submodule.mem_top
  obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun
    (chartRing B S hS F hF (Y j))).1 hmemY
  -- Restrict the combination along the factoring arrow `h : W ⟶ Y j`.
  refine ⟨fun i ↦ chartRestrict (hF := hF) h (c i), ?_⟩
  have hres := congrArg (chartRestrictLinear G h) hc
  rw [map_sum] at hres
  have hsmul : ∀ i, chartRestrictLinear G h
      (c i • chartRestrictLinear G (a j ≫ f) (s i))
      = chartRestrict (hF := hF) h (c i) •
          chartRestrictLinear G (h ≫ a j ≫ f) (s i) := by
    intro i
    rw [chartRestrictLinear_smul G h (c i) (chartRestrictLinear G (a j ≫ f) (s i)),
      ← chartRestrictLinear_comp G (a j ≫ f) h (s i)]
  simp only [hsmul] at hres
  rw [← chartRestrictLinear_comp G (a j) h t] at hres
  exact hres

/-- A module cartesian on affine charts whose sections over an affine étale chart form a finite
module is generated on this chart, locally, by finitely many sections. -/
theorem generates_of_module_finite_sections (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {U : SmallEtale B S hS F}
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hfin : Module.Finite (chartRing B S hS F hF U) (G.val.obj (op U))) :
    ∃ (k : ℕ) (s : Fin k → G.val.obj (op U)),
      PresheafOfModules.Generates (SmallEtale.topology B S hS F) G.val s := by
  classical
  obtain ⟨k, s, hs⟩ := @Module.Finite.exists_fin (chartRing B S hS F hF U)
    (G.val.obj (op U)) _ _ _ hfin
  exact ⟨k, s, generates_of_span_eq_top G hG hU s hs⟩

/-- A module cartesian on affine charts is of finite type on the small étale site if its sections
over the members of a family of affine étale charts that covers the final object form finite
modules. -/
theorem isFiniteTypeOnSite_of_coversTop_module_finite_sections (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G) {I : Type (u + 1)} {Y : I → SmallEtale B S hS F}
    (hcov : (SmallEtale.topology B S hS F).CoversTop Y)
    (hYaff : ∀ j, IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj (Y j)))
    (hfin : ∀ j, Module.Finite (chartRing B S hS F hF (Y j)) (G.val.obj (op (Y j)))) :
    SheafOfModules.IsFiniteTypeOnSite G :=
  DCAG.SheafOfModules.isFiniteTypeOnSite_of_presheaf_isFiniteType G
    ⟨I, Y, hcov, fun j ↦ generates_of_module_finite_sections G hG (hYaff j) (hfin j)⟩

/-- A module that is cartesian on affine charts and whose sections over every affine étale chart
form a finite module is of finite type on the small étale site. -/
theorem isFiniteTypeOnSite_of_module_finite_sections (G : Modules.{u, u} B S hS F hF)
    (hG : IsCartesianOnAffineCharts G)
    (hfin : ∀ W : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj W) →
        Module.Finite (chartRing B S hS F hF W) (G.val.obj (op W))) :
    SheafOfModules.IsFiniteTypeOnSite G := by
  refine ⟨fun Z ↦ ?_⟩
  obtain ⟨I, Y, a, hYaff, hcov, -⟩ := SmallEtale.exists_affine_etale_ofArrows B S hS F Z
  refine ⟨I, Y, a, hcov, fun j ↦ ?_⟩
  obtain ⟨k, s, hs⟩ := generates_of_module_finite_sections G hG (hYaff j) (hfin (Y j) (hYaff j))
  exact DCAG.SheafOfModules.hasFiniteGlobalGenerators_of_generates G s hs

end AlgebraicGeometry.Space
