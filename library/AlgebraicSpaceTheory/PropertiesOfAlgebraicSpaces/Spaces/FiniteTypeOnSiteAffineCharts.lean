/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FiniteTypeOnSiteAffineCharts.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.ToposPullbackProperties
public import Preliminaries.ModulesOnSites.Sheaf.LocalOnCover.FiniteType
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.FiniteTypeChartSections
public import Preliminaries.ModulesOnSites.Topologies.FiniteTypeOnSiteFromGeneratingSections

/-!
# Modules of finite type and sections over affine étale charts

Let $F$ be an algebraic space and let $G$ be an $𝒪_F$-module that is cartesian on affine charts.
Then $G$ is of finite type if and only if its sections over each affine étale chart form a finite
module.

## Main results

* `AlgebraicGeometry.Space.SmallEtale.ofArrows_openChart_affineOpens_mem`: the affine opens of the
  scheme of an étale chart cover the chart.
* `AlgebraicGeometry.Space.span_chartRestrictLinear_eq_top_of_surjective_sectionsBaseChange`:
  restrictions of generators are generators if the base change map is surjective.
* `AlgebraicGeometry.Space.isFiniteTypeOnSite_iff_forall_affine_moduleFinite`: the equivalence
  above.

## References

* [Stacks Project, Tag 03DL](https://stacks.math.columbia.edu/tag/03DL)
* [Stacks Project, Tag 03DE](https://stacks.math.columbia.edu/tag/03DE)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-! ### The covering by affine opens -/

/-- Each point of the scheme of an étale chart `W` lies in the image of the chart of an affine
open. -/
private theorem exists_openChartInclusion_apply_eq (W : SmallEtale B S hS F)
    (x : (BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj W)) :
    ∃ (O : (chartScheme W).affineOpens)
      (y : (BigFppfOver.toScheme B S hS).obj
        ((SmallEtale.toOver B S hS F).obj (openChart B S hS F W O.1))),
      (BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map
        (openChartInclusion B S hS F W O.1)) y = x := by
  have hx : x ∈ (⊤ : ((BigFppfOver.toScheme B S hS).obj
      ((SmallEtale.toOver B S hS F).obj W)).Opens) := trivial
  rw [← iSup_affineOpens_eq_top] at hx
  obtain ⟨O, hO⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  obtain ⟨y, hy⟩ := (Scheme.Opens.range_ι (X := (BigFppfOver.toScheme B S hS).obj
    ((SmallEtale.toOver B S hS F).obj W)) (O : _)).ge hO
  refine ⟨O, y, ?_⟩
  rw [toScheme_map_toOver_map_openChartInclusion B S hS F W (O : _)]
  exact hy

/-- The étale charts given by the affine opens of the scheme of an étale chart `W` cover `W`. -/
theorem SmallEtale.ofArrows_openChart_affineOpens_mem (W : SmallEtale B S hS F) :
    Sieve.ofArrows
        (fun O : ULift.{u + 1} ((chartScheme W).affineOpens) ↦
          openChart B S hS F W O.down.1)
        (fun O ↦ openChartInclusion B S hS F W O.down.1) ∈
      SmallEtale.topology B S hS F W := by
  let E : PreZeroHypercover.{u + 1} W :=
    { I₀ := ULift.{u + 1} ((chartScheme W).affineOpens)
      X := fun O ↦ openChart B S hS F W O.down.1
      f := fun O ↦ openChartInclusion B S hS F W O.down.1 }
  have hcov : IsEtaleCovering
      (⟨(SmallEtale.toSchemes B S hS F).obj W, E.map (SmallEtale.toSchemes B S hS F)⟩ :
        Covering B.Schemes) := by
    refine (Scheme.presieve₀_mem_precoverage_iff (P := @Etale)
      ((E.map (SmallEtale.toSchemes B S hS F)).map B.inclusion)).2 ⟨fun x ↦ ?_, fun O ↦
        etale_toScheme_toOver_map B S hS F (openChartInclusion B S hS F W O.down.1)⟩
    obtain ⟨O, y, hy⟩ := exists_openChartInclusion_apply_eq B S hS F W x
    exact ⟨ULift.up O, y, hy⟩
  have hpre : E.presieve₀ ∈ SmallEtale.precoverage B S hS F W := by
    rw [SmallEtale.precoverage_eq_comap, Precoverage.mem_comap_iff,
      ← PreZeroHypercover.presieve₀_map]
    exact B.presieve₀_mem_etalePrecoverage _ hcov
  exact Precoverage.generate_mem_toGrothendieck hpre

/-- The étale chart given by an affine open of the scheme of an étale chart is affine. -/
theorem isAffine_chartScheme_openChart (W : SmallEtale B S hS F)
    (O : (chartScheme W).affineOpens) :
    IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj
      (openChart B S hS F W O.1)) :=
  O.2

variable (hF : IsAlgebraicSpace B S hS F)

/-! ### Restriction of generators -/

/-- The restriction of $a • x|_V$ along `k : W ⟶ V` is $a|_W • x|_W$. -/
theorem chartRestrictLinear_smul_chartRestrictLinear (G : Modules.{u, u} B S hS F hF)
    {U V W : SmallEtale B S hS F} (f : V ⟶ U) (k : W ⟶ V)
    (a : chartRing B S hS F hF V) (x : G.val.obj (op U)) :
    chartRestrictLinear G k (a • chartRestrictLinear G f x)
      = chartRestrict (hF := hF) k a • chartRestrictLinear G (k ≫ f) x := by
  rw [chartRestrictLinear_smul, chartRestrictLinear_comp]

/-- If the base change map of the sections of `G` along `m : V ⟶ U` is surjective, the restrictions
to `V` of generators of the sections over `U` generate the sections over `V`. -/
theorem span_chartRestrictLinear_eq_top_of_surjective_sectionsBaseChange
    (G : Modules.{u, u} B S hS F hF) {U V : SmallEtale B S hS F} (m : V ⟶ U)
    (hm : Function.Surjective (sectionsBaseChange G m))
    {ι : Type*} (g : ι → G.val.obj (op U))
    (hg : Submodule.span (chartRing B S hS F hF U) (Set.range g) = ⊤) :
    Submodule.span (chartRing B S hS F hF V)
        (Set.range fun i ↦ chartRestrictLinear G m (g i)) = ⊤ := by
  let := chartAlgebra (hF := hF) m
  let := chartSectionsModule G m
  have := chartSections_isScalarTower G m
  have hle : Submodule.span (chartRing B S hS F hF U) (Set.range g) ≤
      ((Submodule.span (chartRing B S hS F hF V)
        (Set.range fun i ↦ chartRestrictLinear G m (g i))).restrictScalars
          (chartRing B S hS F hF U)).comap (chartRestrictLinear G m) :=
    Submodule.span_le.2 (by rintro _ ⟨i, rfl⟩; exact Submodule.subset_span ⟨i, rfl⟩)
  refine Submodule.eq_top_iff'.2 fun y ↦ ?_
  obtain ⟨z, rfl⟩ := hm y
  induction z using TensorProduct.inductionOn with
  | tmul b x =>
    rw [sectionsBaseChange_tmul]
    exact Submodule.smul_mem _ _ (hle (hg.symm ▸ Submodule.mem_top))
  | add a b ha hb =>
    rw [map_add]
    exact Submodule.add_mem _ ha hb

/-! ### Generators over an affine étale chart -/

end AlgebraicGeometry.Space

namespace DCAG.SheafOfModules

universe v w

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{w}}

/-- Let `g` be a finite family of sections of a sheaf of modules `M` over `U`. If each section over
each `V ⟶ U` is locally a linear combination of the restrictions of `g`, then the restriction of `M`
to the site over `U` is generated by finitely many global sections. -/
theorem hasFiniteGlobalGenerators_over_of_locally_span (M : SheafOfModules.{w} R) (U : C)
    {n : ℕ} (g : Fin n → M.val.obj (op U))
    (hgen : ∀ (V : C) (p : V ⟶ U) (y : M.val.obj (op V)), ∃ T : Sieve V, T ∈ J V ∧
      ∀ ⦃D : C⦄ (k : D ⟶ V), T.arrows k → ∃ c : Fin n → R.obj.obj (op D),
        ∑ i, c i • (M.val.map (k ≫ p).op).hom (g i) = (M.val.map k.op).hom y) :
    (M.over U).HasFiniteGlobalGenerators := by
  refine hasFiniteGlobalGenerators_of_sections (M.over U)
    (fun i ↦ mkOver (M := M) (V := U) (g i)) ?_
  intro W x
  obtain ⟨T, hT, hc⟩ := hgen W.left W.hom x
  refine ⟨(Sieve.overEquiv W).symm T,
    CategoryTheory.GrothendieckTopology.overEquiv_symm_mem_over _ _ _ hT, ?_⟩
  intro D q hq
  obtain ⟨c, hc'⟩ := hc q.left hq
  refine ⟨c, ?_⟩
  change ∑ i, c i • (M.val.map D.hom.op).hom (g i) = (M.val.map q.left.op).hom x
  refine Eq.trans (Finset.sum_congr rfl fun i _ ↦ ?_) hc'
  refine congrArg (fun z ↦ c i • z) ?_
  exact M.val.congr_map_apply (congrArg Quiver.Hom.op (Over.w q).symm) (g i)

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)

/-- Let `g` be generators of the sections of `G` over `U` and let the base change map along
`m : V ⟶ U` be surjective. For `k : W ⟶ V`, the restriction to `W` of a section over `V` is a
linear combination of the restrictions of `g`. -/
private theorem exists_sum_smul_chartRestrictLinear_comp_eq (G : Modules.{u, u} B S hS F hF)
    {U V W : SmallEtale B S hS F} (m : V ⟶ U)
    (hm : Function.Surjective (sectionsBaseChange G m)) {n : ℕ} (g : Fin n → G.val.obj (op U))
    (hg : Submodule.span (chartRing B S hS F hF U) (Set.range g) = ⊤) (y : G.val.obj (op V))
    (k : W ⟶ V) :
    ∃ c : Fin n → chartRing B S hS F hF W,
      ∑ i, c i • chartRestrictLinear G (k ≫ m) (g i) = chartRestrictLinear G k y := by
  have hy : y ∈ Submodule.span (chartRing B S hS F hF V)
      (Set.range fun i ↦ chartRestrictLinear G m (g i)) := by
    rw [span_chartRestrictLinear_eq_top_of_surjective_sectionsBaseChange B S hS F hF G m hm g hg]
    exact Submodule.mem_top
  obtain ⟨c, rfl⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hy
  refine ⟨fun i ↦ chartRestrict (hF := hF) k (c i), ?_⟩
  rw [map_sum]
  exact Finset.sum_congr rfl fun i _ ↦
    (chartRestrictLinear_smul_chartRestrictLinear B S hS F hF G m k (c i) (g i)).symm

/-- Let `G` be cartesian on affine charts and let `C` be an affine étale chart. If the sections of
`G` over `C` form a finite module, the restriction of `G` to the site over `C` is generated by
finitely many global sections. -/
theorem hasFiniteGlobalGenerators_over_of_moduleFinite
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (C : (smallEtaleRingedSite B S hS F hF).C)
    (hC : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj C))
    (hfin : Module.Finite (chartRing B S hS F hF C) (G.val.obj (op C))) :
    SheafOfModules.HasFiniteGlobalGenerators (G.over C) := by
  obtain ⟨n, g, hg⟩ := @Module.Finite.exists_fin _ _ _ _ _ hfin
  refine DCAG.SheafOfModules.hasFiniteGlobalGenerators_over_of_locally_span G C g fun V p y ↦
    ⟨Sieve.ofArrows
      (fun O : ULift.{u + 1} ((chartScheme V).affineOpens) ↦ openChart B S hS F V O.down.1)
      (fun O ↦ openChartInclusion B S hS F V O.down.1),
    SmallEtale.ofArrows_openChart_affineOpens_mem B S hS F V, fun D k hk ↦ ?_⟩
  obtain ⟨O, h, hkh⟩ := (Sieve.mem_ofArrows_iff _ _ _).1 hk
  obtain ⟨c, hc⟩ := exists_sum_smul_chartRestrictLinear_comp_eq B S hS F hF G
    (openChartInclusion B S hS F V O.down.1 ≫ p)
    (hG C (openChart B S hS F V O.down.1) hC
      (isAffine_chartScheme_openChart B S hS F V O.down) _).surjective g hg
    (chartRestrictLinear G (openChartInclusion B S hS F V O.down.1) y) h
  have hcomp : k ≫ p = h ≫ openChartInclusion B S hS F V O.down.1 ≫ p := by
    rw [hkh]
    exact Category.assoc _ _ _
  refine ⟨c, Eq.trans (Finset.sum_congr rfl fun i _ ↦ congrArg (fun z ↦ c i • z)
    (G.val.congr_map_apply (congrArg Quiver.Hom.op hcomp) (g i))) (hc.trans ?_)⟩
  exact (chartRestrictLinear_comp G _ h y).symm.trans
    (G.val.congr_map_apply (congrArg Quiver.Hom.op hkh.symm) y)

/-! ### Finite type -/

/-- If `G` is cartesian on affine charts and its sections over each affine étale chart form a finite
module, then `G` is of finite type. -/
theorem isFiniteTypeOnSite_of_forall_affine_moduleFinite
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G)
    (hfin : ∀ C : (smallEtaleRingedSite B S hS F hF).C,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj C) →
        Module.Finite (chartRing B S hS F hF C) (G.val.obj (op C))) :
    SheafOfModules.IsFiniteTypeOnSite G := by
  refine ⟨fun U ↦ ⟨ULift.{u + 1} ((chartScheme U).affineOpens),
    fun O ↦ openChart B S hS F U O.down.1,
    fun O ↦ openChartInclusion B S hS F U O.down.1,
    SmallEtale.ofArrows_openChart_affineOpens_mem B S hS F U, fun O ↦ ?_⟩⟩
  exact hasFiniteGlobalGenerators_over_of_moduleFinite B S hS F hF G hG _
    (isAffine_chartScheme_openChart B S hS F U O.down)
    (hfin _ (isAffine_chartScheme_openChart B S hS F U O.down))

/-- A module that is cartesian on affine charts is of finite type if and only if its sections over
each affine étale chart form a finite module. -/
theorem isFiniteTypeOnSite_iff_forall_affine_moduleFinite
    (G : Modules.{u, u} B S hS F hF) (hG : IsCartesianOnAffineCharts G) :
    SheafOfModules.IsFiniteTypeOnSite G ↔
      ∀ C : (smallEtaleRingedSite B S hS F hF).C,
        IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj C) →
          Module.Finite (chartRing B S hS F hF C) (G.val.obj (op C)) :=
  ⟨fun hft C hC ↦
      module_finite_sections_of_isCartesianOnAffineCharts_of_isFiniteTypeOnSite G hG hft C hC,
    isFiniteTypeOnSite_of_forall_affine_moduleFinite B S hS F hF G hG⟩

end AlgebraicGeometry.Space

end
