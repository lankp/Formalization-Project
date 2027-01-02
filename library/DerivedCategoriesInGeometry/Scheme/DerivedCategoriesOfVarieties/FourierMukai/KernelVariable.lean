/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/KernelVariable.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalKernelIdentity
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.DiagonalModule

/-!
# Fourier-Mukai functors as functors of the kernel

For `M ∈ D(𝒪_X)` the functor `Ψ_M : D(𝒪_{X ×_S Y}) ⟶ D(𝒪_Y)`, `K ⟼ Φ_K(M)`, is exact, and
`Ψ_M(𝒪_Δ) ≅ M` for the structure sheaf of the diagonal of a separated `X ⟶ S` ([Stacks, Tag 0FZ6],
in the proof).

## Main definitions

* `AlgebraicGeometry.kernelIntegralTransform`: the functor `Ψ_M`.
* `AlgebraicGeometry.kernelIntegralTransformDiagonalIso`: `Ψ_M(𝒪_Δ) ≅ M`.

## Main results

* `AlgebraicGeometry.isTriangulated_kernelIntegralTransform`: `Ψ_M` is exact.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FZ6](https://stacks.math.columbia.edu/tag/0FZ6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward)
open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The functor `Ψ_M : D(𝒪_{X ×_S Y}) ⟶ D(𝒪_Y)`, `K ⟼ R pr_{2,*}(L pr_1^* M ⊗^𝐋 K)`, for
`M ∈ D(𝒪_X)`: the integral transform with a fixed argument, as a functor of the kernel. An
abbreviation, so that the lemmas on its two factors apply. -/
abbrev kernelIntegralTransform (M : DerivedCategory X.Modules) :
    DerivedCategory (pullback f g).Modules ⥤ DerivedCategory Y.Modules :=
  (derivedTensorProductFunctor (pullback f g).toRingedSpace.sheaf).obj
    ((fourierMukaiPullback f g).obj M) ⋙ fourierMukaiPushforward f g

/-- `A ⊗^𝐋 -` commutes with the shift ([Stacks, Tag 06YU]). -/
local instance instCommShiftKernelFunctorTensor (W : Scheme.{u}) (A : DerivedCategory W.Modules) :
    (dtenLeft W A).CommShift ℤ :=
  (canonicalDerivedTensorProduct W.toRingedSpace.sheaf).commShiftRight A

/-- `A ⊗^𝐋 -` is exact ([Stacks, Tag 06YU]). -/
local instance isTriangulated_kernelFunctorTensor (W : Scheme.{u})
    (A : DerivedCategory W.Modules) : (dtenLeft W A).IsTriangulated :=
  (canonicalDerivedTensorProduct W.toRingedSpace.sheaf).exact_right A

/-- `R p_*` commutes with the shift. -/
local instance instCommShiftKernelFunctorDerivedPushforward {V W : Scheme.{u}} (p : V ⟶ W) :
    (derivedPushforward p).CommShift ℤ :=
  instCommShiftDerivedPushforward p.toLRSHom.toShHom

/-- `R p_*` is exact. -/
local instance isTriangulated_kernelFunctorDerivedPushforward {V W : Scheme.{u}} (p : V ⟶ W) :
    (derivedPushforward p).IsTriangulated :=
  isTriangulated_derivedPushforward p.toLRSHom.toShHom

/-- `Ψ_M` commutes with the shift. -/
instance instCommShiftKernelIntegralTransform (M : DerivedCategory X.Modules) :
    (kernelIntegralTransform f g M).CommShift ℤ :=
  Functor.CommShift.comp (F := dtenLeft (pullback f g) ((derivedPullback (pullback.fst f g)).obj M))
    (G := derivedPushforward (pullback.snd f g))

/-- `Ψ_M` is an exact functor of triangulated categories. -/
instance isTriangulated_kernelIntegralTransform (M : DerivedCategory X.Modules) :
    (kernelIntegralTransform f g M).IsTriangulated :=
  Functor.IsTriangulated.instComp (F :=
    dtenLeft (pullback f g) ((derivedPullback (pullback.fst f g)).obj M))
    (G := derivedPushforward (pullback.snd f g))

/-- `Ψ_M(𝒪_Δ) ≅ M` for a separated `f : X ⟶ S` and `M ∈ D(𝒪_X)`, where `𝒪_Δ = Δ_*𝒪_X` is the direct
image of the structure sheaf along the diagonal, in degree zero. -/
def kernelIntegralTransformDiagonalIso [IsSeparated f] (M : DerivedCategory X.Modules) :
    (kernelIntegralTransform f f M).obj
        ((DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
          ((Scheme.Modules.pushforward (pullback.diagonal f)).obj
            (SheafOfModules.unit X.ringCatSheaf))) ≅ M :=
  (kernelIntegralTransform f f M).mapIso (diagonalKernelIsoDiagonalModule f).symm ≪≫
    (fourierMukaiDiagonalKernelIso f).app M

end AlgebraicGeometry
