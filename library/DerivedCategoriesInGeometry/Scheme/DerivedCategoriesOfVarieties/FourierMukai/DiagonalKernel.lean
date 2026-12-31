/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/DiagonalKernel.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.UnboundedDerivedDirectImage.QuasiCoherence
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.QuasiCoherent
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import SchemeTheory.Descent.FlatBaseChange

/-!
# The kernel of the diagonal

## Main definitions

* `AlgebraicGeometry.diagonalKernel`: the object `𝒪_Δ = RΔ_*𝒪_X` of `D(𝒪_{X ×_S X})`, where `Δ` is
  the diagonal of `X` over `S` [Stacks, Tag 0FYV].

## References

* [Stacks Project, Tag 0FYV](https://stacks.math.columbia.edu/tag/0FYV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

-- The priority selects the standard derived categories over the locally small ones.
attribute [local instance 100000] HasDerivedCategory.standard

variable {S X : Scheme.{u}} (f : X ⟶ S)

/-- The object `𝒪_Δ = RΔ_*𝒪_X` of `D(𝒪_{X ×_S X})`: the derived direct image, along the diagonal of
`X` over `S`, of the structure sheaf in degree zero [Stacks, Tag 0FYV]. For separated `f` it is
`Δ_*𝒪_X` in degree zero, by `AlgebraicGeometry.diagonalKernelIsoDiagonalModule`. -/
@[stacks 0FYV "the kernel `𝒪_Δ = RΔ_*𝒪_X`"]
def diagonalKernel : DerivedCategory (Limits.pullback f f).Modules :=
  (derivedPushforwardModules (Limits.pullback.diagonal f)).obj
    ((DerivedCategory.singleFunctor X.Modules 0).obj (SheafOfModules.unit X.ringCatSheaf))

/-- **The diagonal kernel of a separated morphism has quasi-coherent cohomology**, which is the
assertion of [Stacks, Tag 0FYV] that `𝒪_Δ` is a quasi-coherent `𝒪_{X ×_S X}`-module.

The structure sheaf of `X` is quasi-coherent, and the derived direct image along a quasi-compact
quasi-separated morphism preserves quasi-coherence of cohomology ([Stacks, Tag 08D5] part (1),
here in the single-degree case). The diagonal of a separated morphism is a closed immersion,
hence affine, hence quasi-compact; and it is a split mono, hence separated, hence
quasi-separated. -/
@[stacks 0FYV "quasi-coherence of the diagonal kernel `𝒪_Δ`, for `f` separated"]
theorem isQuasicoherent_homology_diagonalKernel [IsSeparated f] (i : ℤ) :
    ((DerivedCategory.homologyFunctor (Limits.pullback f f).Modules i).obj
      (diagonalKernel f)).IsQuasicoherent :=
  isQuasicoherent_homology_derivedPushforward_singleFunctor (Limits.pullback.diagonal f)
    (SheafOfModules.unit X.ringCatSheaf) inferInstance 0 i

end AlgebraicGeometry
