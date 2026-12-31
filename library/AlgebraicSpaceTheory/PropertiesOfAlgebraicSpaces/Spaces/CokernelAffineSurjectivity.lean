/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/CokernelAffineSurjectivity.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Abelian.ShortExact
public import Mathlib.Topology.Sheaves.Abelian
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeExtension
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentCokernelsOnSite

/-!
# The kernel of the map onto the image

Let $f$ be a morphism of $𝒪_F$-modules on an algebraic space $F$, with source and target cartesian
on affine charts. The kernel of the map from the source to the image of $f$ is cartesian on affine
charts. This is a step for the quasi-coherence of cokernels (Tag 03M1).

## Main results

* `AlgebraicGeometry.Space.isCartesianOnAffineCharts_kernel_factorThruImage`

## References

* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- If the source and the target of a morphism `f` of $𝒪_F$-modules are cartesian on affine charts,
so is the kernel of the map from the source of `f` to its image. -/
theorem isCartesianOnAffineCharts_kernel_factorThruImage
    {M N : Modules.{u, u} B S hS F hF} (f : M ⟶ N)
    (hM : IsCartesianOnAffineCharts M) (hN : IsCartesianOnAffineCharts N) :
    IsCartesianOnAffineCharts (kernel (Abelian.factorThruImage f)) :=
  IsCartesianOnAffineCharts.of_iso
    (kernelIsoOfEq (Abelian.image.fac f).symm ≪≫
      kernelCompMono (Abelian.factorThruImage f) (Abelian.image.ι f))
    (isCartesianOnAffineCharts_kernel f hM hN)

end AlgebraicGeometry.Space

end
