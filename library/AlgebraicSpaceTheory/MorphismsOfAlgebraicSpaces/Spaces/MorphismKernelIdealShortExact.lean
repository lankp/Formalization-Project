/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/MorphismKernelIdealShortExact.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, statements and docstrings revised.
-/
module

public import AlgebraicSpaceTheory.MoreOnMorphismsOfSpaces.ClosedSubspaceStructureSheaf
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionStructureSheafCoherent
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealOrderIso
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedSubspaceIdealQuasicoherent
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.MorphismKernelIdeal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PushforwardPresentationExact
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend

/-!
# The exact sequence of the kernel ideal sheaf

## Main definitions

* `AlgebraicGeometry.Space.kernelIdealShortComplex`: the sequence
  $\mathcal{I} \to \mathcal{O}_Y \to f_*\mathcal{O}_X$ of a morphism $f \colon X \to Y$, with
  $\mathcal{I}$ the kernel ideal sheaf of `f`.

## Main results

* `AlgebraicGeometry.Space.kernelIdealShortComplex_shortExact`: the sequence is short exact if `f`
  is a closed immersion.

## References

* [Stacks Project, Tag 03MB](https://stacks.math.columbia.edu/tag/03MB)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  {X Y : AlgebraicSpaces B S hS}

/-- The sequence $\mathcal{I} \to \mathcal{O}_Y \to f_*\mathcal{O}_X$ of a morphism `f : X ⟶ Y` of
algebraic spaces, with $\mathcal{I}$ the kernel ideal sheaf of `f`. -/
noncomputable def kernelIdealShortComplex (f : X ⟶ Y) :
    ShortComplex (Modules.{u, u} B S hS Y.1 Y.2) :=
  ShortComplex.mk (kernelIdealSheaf B S hS f).ι (pushforwardStructureProjection B S hS f)
    (SheafOfModules.Submodule.ker_ι_comp (pushforwardStructureProjection B S hS f))

/-- The inclusion of the kernel ideal sheaf is a kernel of the map to the direct image of the
structure sheaf. -/
noncomputable def isLimitKernelForkKernelIdealShortComplex (f : X ⟶ Y) :
    IsLimit (KernelFork.ofι (kernelIdealShortComplex B S hS f).f
      (kernelIdealShortComplex B S hS f).zero) :=
  SheafOfModules.Submodule.isLimitKernelFork (pushforwardStructureProjection B S hS f)

/-- The sequence of the kernel ideal sheaf is exact in the middle. -/
theorem kernelIdealShortComplex_exact (f : X ⟶ Y) :
    (kernelIdealShortComplex B S hS f).Exact :=
  ShortComplex.exact_of_f_is_kernel _ (isLimitKernelForkKernelIdealShortComplex B S hS f)

/-- The first map of the sequence of the kernel ideal sheaf is a monomorphism. -/
theorem mono_kernelIdealShortComplex_f (f : X ⟶ Y) :
    Mono (kernelIdealShortComplex B S hS f).f :=
  mono_of_isLimit_fork (isLimitKernelForkKernelIdealShortComplex B S hS f)

/-- The sequence of the kernel ideal sheaf of a closed immersion is short exact. -/
theorem kernelIdealShortComplex_shortExact (f : X ⟶ Y)
    (hf : IsClosedImmersion B S hS f.hom) :
    (kernelIdealShortComplex B S hS f).ShortExact where
  exact := kernelIdealShortComplex_exact B S hS f
  mono_f := mono_kernelIdealShortComplex_f B S hS f
  epi_g := epi_pushforwardStructureProjection B S hS f hf

end AlgebraicGeometry.Space

end
