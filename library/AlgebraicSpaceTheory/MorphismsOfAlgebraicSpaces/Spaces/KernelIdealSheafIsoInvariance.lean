/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/KernelIdealSheafIsoInvariance.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.RepresentedClosedSubspaceIdeal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.DirectImageChartProjection
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStructureMapComp
public import Preliminaries.DifferentialGradedSheaves.Category.ModuleCat.Sheaf.IdealSheafPowers

/-!
# The kernel ideal sheaf of a composite

## Main results

* `AlgebraicGeometry.Space.kernelIdealSheaf_comp_of_isIso`: the kernel ideal sheaf of a morphism
  does not change under composition with an isomorphism to its source.
* `AlgebraicGeometry.Space.kernelIdealSheaf_representedSpaceMap`: the kernel ideal sheaf of a closed
  immersion of schemes is the ideal sheaf of its range.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A section that a morphism of sheaves of rings kills is killed by every composite that begins
with the morphism. -/
private theorem apply_comp_app_eq_zero {C : Type*} [Category C] {J : GrothendieckTopology C}
    {A A' A'' : Sheaf J CommRingCat.{u}} (α : A ⟶ A') (β : A' ⟶ A'')
    (U : Cᵒᵖ) (a : ToType (A.obj.obj U)) (ha : (α.hom.app U).hom a = 0) :
    ((α ≫ β).hom.app U).hom a = 0 :=
  (congrArg ((β.hom.app U).hom) ha).trans (map_zero _)

/-- A regular function that the structure map of `g` kills is killed by the structure map of `f ≫
g`. -/
private theorem ker_structureSharp_le_comp {X Y Z : AlgebraicSpaces B S hS} (f : X ⟶ Y) (g : Y ⟶ Z)
    (U : (SmallEtale B S hS Z.1)ᵒᵖ) :
    RingHom.ker ((structureSharp B S hS g).hom.app U).hom ≤
      RingHom.ker ((structureSharp B S hS (f ≫ g)).hom.app U).hom := by
  intro a ha
  have hg : ((smallEtaleRingedToposHom B S hS g).fSharp.hom.app U).hom a = 0 :=
    (fSharp_app_apply B S hS g U a).trans (RingHom.mem_ker.1 ha)
  obtain ⟨r, hr⟩ : ∃ r, ((smallEtaleRingedToposHom B S hS g).comp
      (smallEtaleRingedToposHom B S hS f)).fSharp =
      (smallEtaleRingedToposHom B S hS g).fSharp ≫ r := ⟨_, rfl⟩
  refine RingHom.mem_ker.2 ((fSharp_app_apply B S hS (f ≫ g) U a).symm.trans ?_)
  rw [← smallEtaleRingedToposHom_comp_fSharp B S hS f g, hr, Category.assoc]
  exact apply_comp_app_eq_zero _ _ U a hg

/-- The kernel ideal sheaf of a morphism does not change under composition with an isomorphism to
its source. -/
theorem kernelIdealSheaf_comp_of_isIso {Z R X : AlgebraicSpaces B S hS} (e : Z ⟶ R) [IsIso e]
    (p : R ⟶ X) : kernelIdealSheaf B S hS (e ≫ p) = kernelIdealSheaf B S hS p := by
  refine SheafOfModules.idealSheaf_ext fun U ↦
    le_antisymm ?_ (ker_structureSharp_le_comp B S hS e p U)
  have h := ker_structureSharp_le_comp B S hS (inv e) (e ≫ p) U
  rwa [IsIso.inv_hom_id_assoc] at h

/-- The kernel ideal sheaf of a closed immersion of schemes is the ideal sheaf of its range. -/
theorem kernelIdealSheaf_representedSpaceMap {R V : BigFppfOver B S hS} (j : R ⟶ V)
    (hj : AlgebraicGeometry.IsClosedImmersion ((BigFppfOver.toScheme B S hS).map j)) :
    kernelIdealSheaf B S hS (representedSpaceMap B S hS j) =
      definingIdealSheaf B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
        (closedSubspaceRange B S hS j hj) :=
  (congrArg (fun m : (⟨yoneda.obj R, isAlgebraicSpace_yoneda B S hS R⟩ :
        AlgebraicSpaces B S hS) ⟶ ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ ↦
      kernelIdealSheaf B S hS m)
    (rangeSpaceIso_hom_comp_subspaceInclusion B S hS j hj).symm).trans
    ((kernelIdealSheaf_comp_of_isIso B S hS (rangeSpaceIso B S hS j hj).hom
        (subspaceInclusion B S hS ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩
          (closedSubspaceRange B S hS j hj))).trans
      (kernelIdealSheaf_eq_definingIdealSheaf B S hS
        ⟨yoneda.obj V, isAlgebraicSpace_yoneda B S hS V⟩ (closedSubspaceRange B S hS j hj)))

end AlgebraicGeometry.Space

end
