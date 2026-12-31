/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ChartStalkTensorIsomorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorFibreBijective

/-!
# The stalk at a geometric point is a base change of the stalk on a chart

Let $x̄$ be a geometric point of an algebraic space $X$ over a point $u$ of an étale chart $U$, and
let $F_u$ be the stalk at $u$ of the restriction of $F$ to $U$.

## Main results

* `AlgebraicGeometry.Space.isIso_chartStalkTensorComparison`: for a quasi-coherent $𝒪_X$-module $F$,
  the canonical map $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$ is an isomorphism.

## References

* [Stacks Project, Tag 05VP](https://stacks.math.columbia.edu/tag/05VP)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open scoped ChangeOfRings

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] ringEquivInvPair ringEquivInvPairSymm

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} (hX : IsAlgebraicSpace B S hS X)

/-- The isomorphism between the local ring of the chart and the fibre of its structure sheaf. -/
noncomputable abbrev chartZariskiFibreRingEquiv {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) :
    ↥(chartLocalRing B S hS X V) ≃+* ↥(chartZariskiFiber B S hS V) :=
  (chartZariskiFiberIso B S hS X V).symm.commRingCatIsoToRingEquiv

/-- The stalk of $F$ on the chart as a module over the local ring and as a module over the fibre of
the structure sheaf: the identity map, semilinear along the isomorphism of the two rings. -/
noncomputable def chartZariskiModuleStalkFibreEquiv {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX) :
    ↥(chartZariskiModuleStalk B S hS X hX V F) ≃ₛₗ[
        (chartZariskiFibreRingEquiv B S hS V).toRingHom]
      ↥(chartZariskiModuleStalkLarge B S hS hX V F) where
  toFun z := z
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun z := z
  left_inv _ := rfl
  right_inv _ := rfl

/-- The inverse of `AlgebraicGeometry.Space.geometricModuleStalkAddEquiv` is semilinear. -/
theorem geometricModuleStalkAddEquiv_symm_smul {x : GeometricPoint B S hS X}
    (F : Modules.{u, u} B S hS X hX) (a : ↥(etaleLocalRing B S hS X x))
    (z : ↥(geometricModuleStalk B S hS ⟨X, hX⟩ x F)) :
    (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm (a • z) =
      (pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm a •
        (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm z := by
  apply (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).injective
  refine Eq.trans ((geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).apply_symm_apply (a • z)) ?_
  refine Eq.trans ?_ (geometricModuleStalkAddEquiv_smul B S hS ⟨X, hX⟩ x F
    ((pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm a)
    ((geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm z)).symm
  refine Eq.trans (congrArg (fun c ↦ c • z)
    ((pointStalkRingEquiv B S hS ⟨X, hX⟩ x).apply_symm_apply a).symm) ?_
  exact congrArg (fun w ↦ (pointStalkRingEquiv B S hS ⟨X, hX⟩ x)
      ((pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm a) • w)
    ((geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).apply_symm_apply z).symm

/-- The isomorphism between the stalk $F_{x̄}$ as a module over $𝒪_{X,x̄}$ and as a module over the
fibre of the structure sheaf, semilinear along the isomorphism of the two rings. -/
noncomputable def geometricModuleStalkFibreEquiv {x : GeometricPoint B S hS X}
    (F : Modules.{u, u} B S hS X hX) :
    ↥(geometricModuleStalk B S hS ⟨X, hX⟩ x F) ≃ₛₗ[
        (pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm.toRingHom]
      ↥(geometricModuleStalkLarge B S hS hX x F) where
  toFun := (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm
  map_add' := map_add (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm
  map_smul' := geometricModuleStalkAddEquiv_symm_smul B S hS hX F
  invFun := geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F
  left_inv := (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).apply_symm_apply
  right_inv := (geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm_apply_apply

/-- Let $F$ be quasi-coherent and let $W$ be an affine open of the chart that contains the point.
Then the canonical map $F_u ⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$ is bijective. -/
theorem bijective_chartStalkTensorComparison {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite]
    (W : (etaleChartScheme B S hS V.chart).Opens) (hw : chartPoint B S hS X V ∈ W)
    (hW : IsAffine (chartScheme ((chartOpens B S hS V.chart).obj W))) :
    Function.Bijective (chartStalkTensorComparison B S hS hX V F) :=
  baseChangeLift_bijective_of_equiv
    (chartLocalRingToEtaleLocalRing B S hS X hX V)
    (chartZariskiFiberToEtaleFiber B S hS hX V)
    (chartZariskiFibreRingEquiv B S hS V)
    (pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm
    (fun a ↦ congrArg (fun c ↦ (pointStalkRingEquiv B S hS ⟨X, hX⟩ x).symm
        (chartLocalRingToEtaleLocalRing B S hS X hX V c))
      (ConcreteCategory.congr_hom (chartZariskiFiberIso B S hS X V).inv_hom_id a))
    (chartZariskiModuleStalk B S hS X hX V F)
    (chartZariskiModuleStalkLarge B S hS hX V F)
    (chartZariskiModuleStalkFibreEquiv B S hS hX V F)
    (geometricModuleStalkFibreEquiv B S hS hX F)
    (geometricStalkSemilinear B S hS hX V F)
    (chartZariskiToGeometricStalk B S hS hX V F)
    (fun _ ↦ ((geometricModuleStalkAddEquiv B S hS ⟨X, hX⟩ x F).symm_apply_apply _).symm)
    (bijective_chartStalkTensorFibreComparison B S hS hX V F W hw hW)

/-- Let $F$ be a quasi-coherent $𝒪_X$-module on an algebraic space $X$ and let $(U, ū)$ be an étale
neighbourhood of a geometric point $x̄$ whose chart $U$ is a scheme. Then the canonical map $F_u
⊗_{𝒪_{U,u}} 𝒪_{X,x̄} → F_{x̄}$ is an isomorphism (Tag 05VP). -/
@[stacks 05VP "the comparison map is an isomorphism"]
theorem isIso_chartStalkTensorComparison {x : GeometricPoint B S hS X}
    (V : SmallEtaleNeighborhood x) (F : Modules.{u, u} B S hS X hX)
    [F.IsQuasicoherentOnSite] :
    IsIso (chartStalkTensorComparison B S hS hX V F) := by
  obtain ⟨W, hWaff, hw, -⟩ := exists_isAffineOpen_mem_and_subset
    (show chartPoint B S hS X V ∈ (⊤ : (chartScheme V.chart).Opens) from trivial)
  exact (ConcreteCategory.isIso_iff_bijective _).2
    (bijective_chartStalkTensorComparison B S hS hX V F W hw hWaff)

end AlgebraicGeometry.Space

end
