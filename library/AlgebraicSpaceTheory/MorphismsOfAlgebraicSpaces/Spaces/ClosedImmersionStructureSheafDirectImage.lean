/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ClosedImmersionStructureSheafDirectImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Flat
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.FlatEtaleLocalRing
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionFlatDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ClosedImmersionSupportDirectImage
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.StructureSheafGeometricStalk

/-!
# The direct image of the structure sheaf along a closed immersion

## Main results

* `AlgebraicGeometry.Space.isFlat_iff_forall_isFlatOverAtGeometricPoint_structureSheafModule`: a
  morphism is flat if and only if the structure sheaf of its source is flat over the target at every
  geometric point.
* `AlgebraicGeometry.Space.isFlat_comp_iff_isFlatOverAtGeometricPoint_chartDirectImage`,
  `AlgebraicGeometry.Space.isFlat_comp_of_isFlatOver_chartDirectImage`: for a closed subspace `Z` of
  a space `X` over `T`, flatness of `Z` over `T` in terms of the direct image of $\mathcal{O}_Z$.
* `AlgebraicGeometry.Space.range_subset_supportOfSheaf_chartDirectImage_structureSheafModule`: the
  points of `Z` lie in the support of the direct image of $\mathcal{O}_Z$.

## References

* [Stacks Project, Tag 05VU](https://stacks.math.columbia.edu/tag/05VU)
* [Stacks Project, Tag 05VV](https://stacks.math.columbia.edu/tag/05VV)
* [Stacks Project, Tag 07TZ](https://stacks.math.columbia.edu/tag/07TZ)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### Flatness of the structure sheaf -/

section StructureSheafFlat

variable {X Y : AlgebraicSpaces B S hS}

/-- The structure sheaf of `X` is flat over `Y` at a geometric point if and only if the morphism
from `X` to `Y` is flat at the image of the point. -/
theorem isFlatOverAtGeometricPoint_structureSheafModule_iff (f : X ⟶ Y)
    (x : GeometricPoint B S hS X.1) :
    IsFlatOverAtGeometricPoint B S hS f (structureSheafModule B S hS X) x ↔
      IsFlatAt B S hS f.hom x.image := by
  refine Iff.trans ?_ (isFlatAt_iff_etaleLocalRingMap_flat X.2 Y.2 f.hom x).symm
  set Rt := etaleLocalRing B S hS Y.1 (geometricPointMap f.hom x) with hRt
  set R := etaleLocalRing B S hS X.1 x with hR
  set M := geometricModuleStalk B S hS X x (structureSheafModule B S hS X) with hM
  set γ := etaleLocalRingMap X.2 f.hom x with hγ
  let e : M ≃ₗ[R] R := structureSheafGeometricStalkEquiv B S hS X x
  let _ : Module Rt M := Module.compHom M γ
  let _ : Module Rt R := Module.compHom R γ
  let Ψ : M ≃ₗ[Rt] R :=
    AddEquiv.toLinearEquiv e.toAddEquiv fun c z ↦ map_smul e (γ c) z
  exact Module.Flat.equiv_iff Ψ

/-- A morphism of algebraic spaces is flat if and only if the structure sheaf of the source is flat
over the target at every geometric point. -/
theorem isFlat_iff_forall_isFlatOverAtGeometricPoint_structureSheafModule (f : X ⟶ Y) :
    IsFlat B S hS f.hom ↔ ∀ x : GeometricPoint B S hS X.1,
      IsFlatOverAtGeometricPoint B S hS f (structureSheafModule B S hS X) x := by
  refine Iff.trans (isFlat_iff_forall_isFlatAt B S hS f.hom) ⟨fun h x ↦ ?_, fun h pt ↦ ?_⟩
  · exact (isFlatOverAtGeometricPoint_structureSheafModule_iff B S hS f x).2 (h x.image)
  · obtain ⟨xbar, hxbar⟩ := exists_geometricRepresentative B S hS X.1 pt
    subst hxbar
    exact (isFlatOverAtGeometricPoint_structureSheafModule_iff B S hS f xbar).1 (h xbar)

end StructureSheafFlat

/-! ### Flatness of the direct image of the structure sheaf -/

section DirectImage

variable {Z X T : AlgebraicSpaces B S hS}

/-- For a closed immersion `i : Z ⟶ X` and a morphism `X ⟶ T`, `Z` is flat over `T` if and only if
$i_*\mathcal{O}_Z$ is flat over `T` at the images of the geometric points of `Z`. -/
theorem isFlat_comp_iff_isFlatOverAtGeometricPoint_chartDirectImage (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (g : X ⟶ T) :
    IsFlat B S hS (i ≫ g).hom ↔ ∀ zbar : GeometricPoint B S hS Z.1,
      IsFlatOverAtGeometricPoint B S hS g
        (chartDirectImage B S hS i hi (structureSheafModule B S hS Z))
        (geometricPointMap i.hom zbar) := by
  refine Iff.trans
    (isFlat_iff_forall_isFlatOverAtGeometricPoint_structureSheafModule B S hS (i ≫ g))
    (forall_congr' fun zbar ↦ ?_)
  exact ((isFlatOverAtGeometricPoint_chartDirectImage_iff B S hS i hi g
    (structureSheafModule B S hS Z) zbar)).symm

/-- For a closed immersion `i : Z ⟶ X` and a morphism `X ⟶ T`, `Z` is flat over `T` if
$i_*\mathcal{O}_Z$ is quasi-coherent and flat over `T`. -/
theorem isFlat_comp_of_isFlatOver_chartDirectImage (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom) (g : X ⟶ T)
    [(chartDirectImage B S hS i hi (structureSheafModule B S hS Z)).IsQuasicoherentOnSite]
    (h : IsFlatOver B S hS X.2 g.hom
      (chartDirectImage B S hS i hi (structureSheafModule B S hS Z))) :
    IsFlat B S hS (i ≫ g).hom := by
  have h2 : IsFlatOver B S hS Z.2 (i ≫ g).hom (structureSheafModule B S hS Z) :=
    isFlatOver_of_isFlatOver_chartDirectImage B S hS i hi g
      (structureSheafModule B S hS Z) h
  refine (isFlat_comp_iff_isFlatOverAtGeometricPoint_chartDirectImage B S hS i hi g).2
    fun zbar ↦ ?_
  exact isFlatOverAtGeometricPoint_chartDirectImage_of_isFlatOver B S hS i hi g
    (structureSheafModule B S hS Z) h2 zbar

/-! ### The support of the direct image of the structure sheaf -/

/-- For a closed immersion `i : Z ⟶ X` with $i_*\mathcal{O}_Z$ quasi-coherent, the image of the
points of `Z` lies in the support of $i_*\mathcal{O}_Z$. -/
theorem range_subset_supportOfSheaf_chartDirectImage_structureSheafModule (i : Z ⟶ X)
    (hi : IsClosedImmersion B S hS i.hom)
    [(chartDirectImage B S hS i hi (structureSheafModule B S hS Z)).IsQuasicoherentOnSite] :
    Set.range (pointsMap B S hS Z.1 i.hom) ⊆
      supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf _).obj
        (chartDirectImage B S hS i hi (structureSheafModule B S hS Z))) := by
  refine Set.Subset.trans (le_of_eq ?_)
    (image_supportOfSheaf_subset_supportOfSheaf_chartDirectImage B S hS i hi
      (structureSheafModule B S hS Z))
  refine Eq.trans (Set.image_univ (f := pointsMap B S hS Z.1 i.hom)).symm ?_
  exact congrArg (fun A ↦ pointsMap B S hS Z.1 i.hom '' A)
    (supportOfSheaf_structureSheafModule B S hS Z).symm

end DirectImage

end AlgebraicGeometry.Space

end
