/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/QuasicoherentPushforwardExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, proofs, docstrings.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteTypeQuasicoherentSubobjects
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.HigherPushforwardQuasicoherentReduction
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentKernelsUnconditional
public import Preliminaries.ModulesOnSites.Sites.Topos.AbelianPushforwardExact
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic

/-!
# Kernels of quasi-coherent modules in the universe of the schemes

The kernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent. The
modules are in the universe of the schemes.

## References

* [Stacks Project, Tag 03M9](https://stacks.math.columbia.edu/tag/03M9)
* [Stacks Project, Tag 03M8](https://stacks.math.columbia.edu/tag/03M8)
* [Stacks Project, Tag 03M1](https://stacks.math.columbia.edu/tag/03M1)
* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03M0](https://stacks.math.columbia.edu/tag/03M0)
* [Stacks Project, Tag 03LC](https://stacks.math.columbia.edu/tag/03LC)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The kernel of a morphism of quasi-coherent modules on an algebraic space is quasi-coherent. -/
theorem isQuasicoherentOnSite_kernel_of_quasicoherent
    (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hF : IsAlgebraicSpace B S hS F)
    {M N : Modules.{u, u} B S hS F hF} (φ : M ⟶ N)
    [M.IsQuasicoherentOnSite] [N.IsQuasicoherentOnSite] :
    (kernel φ).IsQuasicoherentOnSite :=
  isQuasicoherentOnSite_kernel B S hS F hF φ

/-- The quasi-coherent modules on an algebraic space are closed under kernels. -/
alias isClosedUnderKernels_quasicoherentSheaves_smallEtale :=
  isClosedUnderKernels_quasicoherentSheaves_schemeUniverse

end AlgebraicGeometry.Space

end
