/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/DiagonalKernelIdentity.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ClosedImmersionKernel
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernel

/-!
# The kernel of the diagonal defines the identity

## Main definitions

* `AlgebraicGeometry.fourierMukaiDiagonalKernelIso`: `Φ_{𝒪_Δ}` is isomorphic to the identity of
  `D(𝒪_X)`, for `X` separated over `S` [Stacks, Tag 0FYV].

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback)
open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

-- The priority selects the standard derived categories over the locally small ones.
attribute [local instance 100000] HasDerivedCategory.standard

variable {S X : Scheme.{u}} (f : X ⟶ S) [IsSeparated f]

/-- For a separated morphism `f : X ⟶ S` the Fourier-Mukai functor of the kernel `𝒪_Δ = RΔ_*𝒪_X` is
isomorphic to the identity functor of `D(𝒪_X)` [Stacks, Tag 0FYV]. -/
@[stacks 0FYV "for `f` separated"]
def fourierMukaiDiagonalKernelIso :
    fourierMukai f f (diagonalKernel f) ≅ 𝟭 (DerivedCategory X.Modules) :=
  fourierMukaiIsoDerivedPullbackOfCompSndEqId f f (Limits.pullback.diagonal f)
      (Limits.pullback.diagonal_snd f) ≪≫
    eqToIso (congrArg derivedPullback (Limits.pullback.diagonal_fst f)) ≪≫ derivedPullbackIdIso X

end AlgebraicGeometry
