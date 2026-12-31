/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartSectionsCokernel.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.ChartSectionsComparison

/-!
# Cokernels of cartesian modules on affine charts

## Main results

* `AlgebraicGeometry.Space.bijective_baseChange_of_rightExact`: the base change map of the cokernel
  of a right exact sequence is bijective if those of the two other modules are.
* `AlgebraicGeometry.Space.bijective_sectionsBaseChange_cokernel`: the base change map of the
  sections of a cokernel is bijective if those of the two modules are.
* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_cokernel`: a cokernel of cartesian modules on
  affine charts is cartesian if its sections over affine charts are the cokernels.

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory Opposite

universe u m

namespace AlgebraicGeometry.Space

/-! ### The commutative-algebra step -/

/-- The base change map of the cokernel of a right exact sequence is bijective if those of the two
other modules are. -/
theorem bijective_baseChange_of_rightExact
    {R A : Type*} [CommRing R] [CommRing A] [Algebra R A]
    {G G' T : Type*} [AddCommGroup G] [Module R G] [AddCommGroup G'] [Module R G']
    [AddCommGroup T] [Module R T]
    {G₁ G₁' T₁ : Type*} [AddCommGroup G₁] [Module A G₁] [AddCommGroup G₁'] [Module A G₁']
    [AddCommGroup T₁] [Module A T₁]
    {φU : G →ₗ[R] G'} {πU : G' →ₗ[R] T} {φV : G₁ →ₗ[A] G₁'} {πV : G₁' →ₗ[A] T₁}
    {cG : TensorProduct R A G →ₗ[A] G₁} {cG' : TensorProduct R A G' →ₗ[A] G₁'}
    {cT : TensorProduct R A T →ₗ[A] T₁}
    (hπU : Function.Surjective πU) (hexU : Function.Exact φU πU)
    (hπV : Function.Surjective πV) (hexV : Function.Exact φV πV)
    (hsqG : ∀ z, φV (cG z) = cG' (LinearMap.lTensor A φU z))
    (hsqG' : ∀ z, πV (cG' z) = cT (LinearMap.lTensor A πU z))
    (hcG : Function.Surjective cG) (hcG' : Function.Bijective cG') :
    Function.Bijective cT := by
  have hexA : Function.Exact (LinearMap.lTensor A φU) (LinearMap.lTensor A πU) :=
    _root_.lTensor_exact A hexU hπU
  refine ⟨(injective_iff_map_eq_zero cT).2 fun w hw ↦ ?_, fun t ↦ ?_⟩
  · obtain ⟨z, rfl⟩ := LinearMap.lTensor_surjective A hπU w
    obtain ⟨x, hx⟩ := (hexV (cG' z)).mp ((hsqG' z).trans hw)
    obtain ⟨s, hs⟩ := hcG x
    have hz : z = LinearMap.lTensor A φU s := hcG'.1 (by rw [← hsqG, hs, hx])
    rw [hz]
    exact hexA.apply_apply_eq_zero s
  · obtain ⟨y, hy⟩ := hπV t
    obtain ⟨z, hz⟩ := hcG'.2 y
    exact ⟨LinearMap.lTensor A πU z, by rw [← hsqG' z, hz, hy]⟩

/-! ### The base change comparison of a cokernel -/

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The base change map of the sections of a cokernel is bijective if those of the two modules are.
-/
theorem bijective_sectionsBaseChange_cokernel {G G' T : Modules.{u, m} B S hS F hF}
    (φ : G ⟶ G') (π : G' ⟶ T) {U V : SmallEtale B S hS F} (f : V ⟶ U)
    (hπU : Function.Surjective (π.val.app (op U)))
    (hexU : Function.Exact (φ.val.app (op U)) (π.val.app (op U)))
    (hπV : Function.Surjective (π.val.app (op V)))
    (hexV : Function.Exact (φ.val.app (op V)) (π.val.app (op V)))
    (hG : Function.Surjective (sectionsBaseChange G f))
    (hG' : Function.Bijective (sectionsBaseChange G' f)) :
    Function.Bijective (sectionsBaseChange T f) := by
  let _ := chartAlgebra (hF := hF) f
  exact bijective_baseChange_of_rightExact
    (φU := (φ.val.app (op U)).hom) (πU := (π.val.app (op U)).hom)
    (φV := (φ.val.app (op V)).hom) (πV := (π.val.app (op V)).hom)
    hπU hexU hπV hexV
    (app_sectionsBaseChange φ f) (app_sectionsBaseChange π f) hG hG'

/-- A cokernel of cartesian modules on affine charts is cartesian if its sections over affine charts
are the cokernels. -/
theorem isCartesianOnAffineCharts_cokernel {G G' T : Modules.{u, m} B S hS F hF}
    (φ : G ⟶ G') (π : G' ⟶ T)
    (hπ : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Surjective (π.val.app (op U)))
    (hex : ∀ U : SmallEtale B S hS F,
      IsAffine ((SmallEtale.toOver B S hS F ⋙ BigFppfOver.toScheme B S hS).obj U) →
        Function.Exact (φ.val.app (op U)) (π.val.app (op U)))
    (hG : IsCartesianOnAffineCharts G) (hG' : IsCartesianOnAffineCharts G') :
    IsCartesianOnAffineCharts T :=
  fun U V hU hV f ↦ bijective_sectionsBaseChange_cokernel φ π f
    (hπ U hU) (hex U hU) (hπ V hV) (hex V hV) (hG U V hU hV f).2 (hG' U V hU hV f)

end AlgebraicGeometry.Space

end
