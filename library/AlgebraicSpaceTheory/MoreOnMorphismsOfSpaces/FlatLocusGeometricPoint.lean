/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/FlatModuleLocusOpen.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.FlatnessOnAlgebraicSpaces.Spaces.FlatLocus
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FlatModuleAtGeometricPointEquiv

/-!
# The flat locus of a module at geometric points

## Main results

* `chartPoint_iff_pointOfEtaleChart_eq`: a point of a chart lies over `x` if and only if its image
  is `x`.
* `mem_flatLocus_iff_isFlatOverAtGeometricPoint`: the flat locus of a quasi-coherent module consists
  of the images of the geometric points at which its stalk is flat.
-/

public section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A point `u` of an étale chart of `X` lies over a point `x` of `X` if and only if `x` is the
image of `u`. -/
theorem chartPoint_iff_pointOfEtaleChart_eq {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
    (U : SmallEtale B S hS X) (u : etaleChartScheme B S hS U) (x : points B S hS X) :
    ChartPoint B S hS U.obj.left U.obj.hom u x ↔ pointOfEtaleChart B S hS U u = x := by
  constructor
  · rintro ⟨p, rfl, rfl⟩
    exact congrArg (pointsMap B S hS _ U.obj.hom)
      ((pointsEquivScheme B S hS U.obj.left).symm_apply_apply (p.class B S hS _))
  · rintro rfl
    have h := chartPoint_pointsToScheme B S hS U.obj.left U.obj.hom
      ((pointsEquivScheme B S hS U.obj.left).symm u)
    rwa [show pointsToScheme B S hS U.obj.left ((pointsEquivScheme B S hS U.obj.left).symm u) = u
      from (pointsEquivScheme B S hS U.obj.left).apply_symm_apply u] at h

/-- Let `F` be a quasi-coherent module on `X` and `x` a geometric point of `X`.  The image of `x` is
in the locus where `F` is flat over `Y` if and only if the stalk of `F` at `x` is flat over the
étale local ring of `Y`. -/
theorem mem_flatLocus_iff_isFlatOverAtGeometricPoint {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y)
    (F : Modules.{u, u} B S hS X.1 X.2) [F.IsQuasicoherentOnSite] (x : GeometricPoint B S hS X.1) :
    x.image ∈ flatLocus B S hS X.2 f.hom F ↔ IsFlatOverAtGeometricPoint B S hS f F x := by
  rw [← isFlatOverAt_exists_chartDiagram_iff_isFlatOverAtGeometricPoint B S hS f F x]
  exact exists₂_congr fun d u ↦
    and_congr_left' (chartPoint_iff_pointOfEtaleChart_eq B S hS d.U u x.image).symm

end AlgebraicGeometry.Space
