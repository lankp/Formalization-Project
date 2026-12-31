/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FittingClosedSubspaces.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealBijection

/-!
# Charts that a closed subspace does not meet

Let `Z` be a closed subspace of an algebraic space `X`. If the defining ideal of `Z` on an affine
étale chart is the unit ideal, no point of `Z` lies in the image of the chart.

## Main results

* `AlgebraicGeometry.Scheme.isEmpty_of_one_eq_zero`: a scheme with `1 = 0` in its global functions
  is empty.
* `AlgebraicGeometry.Space.notMem_range_pointsMap_ι_of_definingIdealAt_eq_top`: the statement above.

## References

* [Stacks Project, Tag 0CZ9](https://stacks.math.columbia.edu/tag/0CZ9)
* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- A scheme with `1 = 0` in its global functions is empty. -/
theorem Scheme.isEmpty_of_one_eq_zero {V : Scheme.{u}} (h : (1 : Γ(V, ⊤)) = 0) : IsEmpty V := by
  refine ⟨fun v ↦ ?_⟩
  have hg := congrArg (V.presheaf.germ ⊤ v (by trivial)) h
  rw [map_one, map_zero] at hg
  exact one_ne_zero hg

namespace Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
    (X : AlgebraicSpaces B S hS)

/-- Let the defining ideal of `Z` at an affine étale chart `U` be the unit ideal. If a morphism from
a scheme `a` to `X` factors through both `U` and `Z`, then `a` is empty. -/
theorem isEmpty_of_mem_obj_of_definingIdealAt_eq_top
    (Z : ClosedSubspaces B S hS X.1) (U : SmallEtale B S hS X.1)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left))
    (hU : definingIdealAt B S hS X Z (op U) = ⊤)
    {a : BigFppfOver B S hS} (k : a ⟶ U.1.left)
    (hk : U.1.hom.app (op a) k ∈ Z.1.obj (op a)) :
    IsEmpty ((BigFppfOver.toScheme B S hS).obj a) := by
  have := hUaff
  rw [mem_obj_iff_definingIdealAt_le, hU] at hk
  have h1 : (Scheme.Γ.map ((BigFppfOver.toScheme B S hS).map k).op).hom 1 = 0 :=
    RingHom.mem_ker.1 (hk Submodule.mem_top)
  rw [map_one] at h1
  exact Scheme.isEmpty_of_one_eq_zero h1

/-- A closed subspace has no point in the image of an affine étale chart on which its defining ideal
is the unit ideal. -/
theorem notMem_range_pointsMap_ι_of_definingIdealAt_eq_top
    (Z : ClosedSubspaces B S hS X.1) (U : SmallEtale B S hS X.1)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left))
    (hU : definingIdealAt B S hS X Z (op U) = ⊤)
    {x : points B S hS X.1}
    (hx : x ∈ Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom)) :
    x ∉ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) := by
  rintro ⟨pz, hpz⟩
  obtain ⟨q, hq⟩ := hx
  obtain ⟨Q, rfl⟩ := Quot.exists_rep q
  obtain ⟨P, rfl⟩ := Quot.exists_rep pz
  rw [pointsMap_class] at hq hpz
  obtain ⟨R, ⟨α, hα⟩, ⟨β, hβ⟩⟩ :=
    (FieldValuedPoint.class_eq_class_iff B S hS X.1 _ _).1 (hq.trans hpz.symm)
  have hmemZ : R.value ∈ Z.1.obj (op R.siteObject) := hβ ▸ Z.1.map β.op P.value.2
  have hfac : R.value = U.1.hom.app (op R.siteObject) (α ≫ Q.value) := by
    rw [← hα]
    exact (congrArg (fun k ↦ k Q.value) (U.1.hom.naturality α.op)).symm
  rw [hfac] at hmemZ
  exact (isEmpty_of_mem_obj_of_definingIdealAt_eq_top B S hS X Z U hUaff hU _ hmemZ).elim
    (IsLocalRing.closedPoint R.carrier)

/-- A closed subspace with defining ideal sheaf `I` has no point in the image of an affine étale
chart over which `I` is the unit ideal. -/
theorem notMem_range_pointsMap_ι_of_definingIdealSheaf_obj_eq_top
    (Z : ClosedSubspaces B S hS X.1)
    (I : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hZI : definingIdealSheaf B S hS X Z = I) (U : SmallEtale B S hS X.1)
    (hUaff : IsAffine ((BigFppfOver.toScheme B S hS).obj U.1.left))
    (hU : I.obj (op U) = ⊤)
    {x : points B S hS X.1}
    (hx : x ∈ Set.range (pointsMap B S hS
      (yoneda.obj ((SmallEtale.toOver B S hS X.1).obj U)) U.1.hom)) :
    x ∉ Set.range (pointsMap B S hS Z.1.toFunctor Z.1.ι) :=
  notMem_range_pointsMap_ι_of_definingIdealAt_eq_top B S hS X Z U hUaff
    (by rw [← definingIdealSheaf_obj B S hS X Z (op U), hZI]; exact hU) hx

end Space

end AlgebraicGeometry

end
