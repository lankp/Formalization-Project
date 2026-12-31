/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSectionsKernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.RelationsKernel
public import Mathlib.CategoryTheory.Limits.Shapes.CombinedProducts
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import Preliminaries.ModulesOnSites.Topologies.QuasicoherentFromCoherence

/-!
# Kernels of morphisms of cartesian modules

Let `F` be an algebraic space.  An `𝒪_F`-module is cartesian on affine charts if its sections
commute with base change along morphisms of affine étale charts.  This property is stable under
kernels, since the restriction maps of functions between affine étale charts are flat.

## Main results

* `SheafOfModules.exact_kernel_ι_val_app`: the sections of a kernel are the kernel on sections.
* `AlgebraicGeometry.Space.bijective_baseChange_of_exact`: base change of an exact sequence along a
  flat algebra.
* `AlgebraicGeometry.Space.flat_chartRestrict_of_isAffine`: restriction of functions between affine
  étale charts is flat.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_kernel`: a kernel of cartesian modules is
  cartesian.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_of_isLimit`: the same for the left term of an
  exact sequence.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v r m

namespace SheafOfModules

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{r}}

/-- The sections of the kernel of a morphism `b` of sheaves of modules are the kernel of `b` on
sections. -/
theorem exact_kernel_ι_val_app {M N : SheafOfModules.{m} R} (b : M ⟶ N) (X : Cᵒᵖ) :
    Function.Exact ((kernel.ι b).val.app X) (b.val.app X) := by
  set E := SheafOfModules.evaluation.{m} R X
  set e : E.obj (kernel b) ≅ ModuleCat.of (R.obj.obj X) (E.map b).hom.ker :=
    PreservesKernel.iso E b ≪≫ ModuleCat.kernelIsoKer (E.map b) with he
  have hcomp : e.hom ≫ ModuleCat.ofHom (E.map b).hom.ker.subtype = E.map (kernel.ι b) := by
    rw [he, Iso.trans_hom, Category.assoc, ModuleCat.kernelIsoKer_hom_ker_subtype,
      PreservesKernel.iso_hom, kernelComparison_comp_ι]
  have hval : ∀ y : (kernel b).val.obj X, ((e.hom y).1 : M.val.obj X) =
      (kernel.ι b).val.app X y :=
    fun y ↦ congrFun (congrArg (fun g ↦ (ConcreteCategory.hom g : _ → _)) hcomp) y
  have hbij : Function.Bijective (ConcreteCategory.hom e.hom) :=
    ConcreteCategory.bijective_of_isIso _
  intro x
  refine ⟨fun hx ↦ ?_, ?_⟩
  · obtain ⟨y, hy⟩ := hbij.2 ⟨x, hx⟩
    exact ⟨y, (hval y).symm.trans (congrArg Subtype.val hy)⟩
  · rintro ⟨y, rfl⟩
    rw [← hval y]
    exact (e.hom y).2

end SheafOfModules

namespace AlgebraicGeometry.Space

/-! ### Flat base change of an exact sequence -/

/-- Let `A` be a flat `R`-algebra, let `0 → K → G → G'` be an exact sequence of `R`-modules and let
`0 → K' → G₁ → G₁'` be an exact sequence of `A`-modules. Let `cK`, `cG` and `cG'` be compatible
linear maps from the base changes of the first sequence to the second. If `cG` and `cG'` are
bijective, then so is `cK`. -/
theorem bijective_baseChange_of_exact
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A] [Module.Flat R A]
    {K G G' : Type*} [AddCommGroup K] [Module R K] [AddCommGroup G] [Module R G]
    [AddCommGroup G'] [Module R G']
    {K' G₁ G₁' : Type*} [AddCommGroup K'] [Module A K'] [AddCommGroup G₁] [Module A G₁]
    [AddCommGroup G₁'] [Module A G₁']
    {ιU : K →ₗ[R] G} {φU : G →ₗ[R] G'} {ιV : K' →ₗ[A] G₁} {φV : G₁ →ₗ[A] G₁'}
    {cK : TensorProduct R A K →ₗ[A] K'} {cG : TensorProduct R A G →ₗ[A] G₁}
    {cG' : TensorProduct R A G' →ₗ[A] G₁'}
    (hιU : Function.Injective ιU) (hexU : Function.Exact ιU φU)
    (hιV : Function.Injective ιV) (hexV : Function.Exact ιV φV)
    (hsqK : ∀ z, ιV (cK z) = cG (LinearMap.lTensor A ιU z))
    (hsqG : ∀ z, φV (cG z) = cG' (LinearMap.lTensor A φU z))
    (hcG : Function.Bijective cG) (hcG' : Function.Bijective cG') :
    Function.Bijective cK := by
  refine ⟨fun z w h ↦ ?_, fun y ↦ ?_⟩
  · refine Module.Flat.lTensor_preserves_injective_linearMap ιU hιU (hcG.1 ?_)
    rw [← hsqK, ← hsqK, h]
  · obtain ⟨w, hw⟩ := hcG.2 (ιV y)
    have hw' : LinearMap.lTensor A φU w = 0 := by
      refine hcG'.1 ?_
      rw [← hsqG, hw, hexV.apply_apply_eq_zero y, map_zero]
    obtain ⟨z, hz⟩ := (Module.Flat.lTensor_exact A hexU w).mp hw'
    exact ⟨z, hιV (by rw [hsqK, hz, hw])⟩

/-! ### Flatness of restriction -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- Restriction of functions along a morphism of étale charts is the map on global sections of the
morphism of schemes. -/
theorem chartRestrict_eq_appTop {U V : SmallEtale B S hS F} (f : V ⟶ U) :
    chartRestrict (hF := hF) f =
      ((BigFppfOver.toScheme B S hS).map
        ((SmallEtale.toOver B S hS F).map f)).appTop.hom := rfl

/-- Restriction of functions between affine étale charts is flat. -/
theorem flat_chartRestrict_of_isAffine {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    RingHom.Flat (chartRestrict (hF := hF) f) := by
  have hfl : Flat ((BigFppfOver.toScheme B S hS).map ((SmallEtale.toOver B S hS F).map f)) :=
    (Etale.iff_flat_and_formallyUnramified.1 (etale_toScheme_toOver_map B S hS F f)).1
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj U)) := hU
  have _ : IsAffine ((BigFppfOver.toScheme B S hS).obj ((SmallEtale.toOver B S hS F).obj V)) := hV
  rw [chartRestrict_eq_appTop]
  exact HasRingHomProperty.appTop (P := @Flat) _ hfl

/-- The functions on an affine étale chart form a flat algebra over the functions on a larger affine
étale chart. -/
theorem moduleFlat_chartRing_of_isAffine {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hU : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U))
    (hV : IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj V)) :
    letI := chartAlgebra (hF := hF) f
    Module.Flat (chartRing B S hS F hF U) (chartRing B S hS F hF V) :=
  flat_chartRestrict_of_isAffine f hU hV

/-! ### The kernel -/

/-- Let `f : V ⟶ U` be a morphism of étale charts with flat restriction of functions. If the
sections of `G` and `G'` commute with base change along `f`, then so do those of the kernel of `φ :
G ⟶ G'`. -/
theorem bijective_sectionsBaseChange_kernel {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G')
    {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hflat : RingHom.Flat (chartRestrict (hF := hF) f))
    (hG : Function.Bijective (sectionsBaseChange G f))
    (hG' : Function.Bijective (sectionsBaseChange G' f)) :
    Function.Bijective (sectionsBaseChange (kernel φ) f) := by
  let _ := chartAlgebra (hF := hF) f
  have _ : Module.Flat (chartRing B S hS F hF U) (chartRing B S hS F hF V) := hflat
  exact bijective_baseChange_of_exact
    (ιU := ((kernel.ι φ).val.app (op U)).hom) (φU := (φ.val.app (op U)).hom)
    (ιV := ((kernel.ι φ).val.app (op V)).hom) (φV := (φ.val.app (op V)).hom)
    (DCAG.SheafOfModules.injective_app_kernel_ι φ (op U))
    (SheafOfModules.exact_kernel_ι_val_app φ (op U))
    (DCAG.SheafOfModules.injective_app_kernel_ι φ (op V))
    (SheafOfModules.exact_kernel_ι_val_app φ (op V))
    (app_sectionsBaseChange (kernel.ι φ) f) (app_sectionsBaseChange φ f) hG hG'

/-- The kernel of a morphism of modules which are cartesian on affine charts is cartesian on affine
charts. -/
theorem isCartesianOnAffineCharts_kernel {G G' : Modules.{u, m} B S hS F hF} (φ : G ⟶ G')
    (hG : IsCartesianOnAffineCharts G) (hG' : IsCartesianOnAffineCharts G') :
    IsCartesianOnAffineCharts (kernel φ) :=
  fun U V hU hV f ↦ bijective_sectionsBaseChange_kernel φ f
    (flat_chartRestrict_of_isAffine f hU hV) (hG U V hU hV f) (hG' U V hU hV f)

/-- Let `K` be a kernel of a morphism of modules which are cartesian on affine charts. Then `K` is
cartesian on affine charts. -/
theorem isCartesianOnAffineCharts_of_isLimit {K G G' : Modules.{u, m} B S hS F hF} {ι : K ⟶ G}
    {φ : G ⟶ G'} (h : ι ≫ φ = 0) (hl : IsLimit (KernelFork.ofι ι h))
    (hG : IsCartesianOnAffineCharts G) (hG' : IsCartesianOnAffineCharts G') :
    IsCartesianOnAffineCharts K :=
  IsCartesianOnAffineCharts.of_iso
    (IsLimit.conePointUniqueUpToIso hl (kernelIsKernel φ)).symm
    (isCartesianOnAffineCharts_kernel φ hG hG')

end AlgebraicGeometry.Space

end
