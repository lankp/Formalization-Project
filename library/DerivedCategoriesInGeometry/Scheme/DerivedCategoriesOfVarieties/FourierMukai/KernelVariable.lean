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
`Ψ_M(𝒪_Δ) ≅ M` for the structure sheaf of the diagonal of a separated `X ⟶ S`. The proof of
[Stacks, Tag 0FZ6] uses this.

## Main definitions

* `AlgebraicGeometry.fourierMukaiKernelFunctor`: the functor `Ψ_M`.
* `AlgebraicGeometry.fourierMukaiKernelFunctorDiagonalIso`: `Ψ_M(𝒪_Δ) ≅ M`.

## Main results

* `AlgebraicGeometry.isTriangulated_fourierMukaiKernelFunctor`: `Ψ_M` is exact.

## References

* [Stacks Project, Tag 06YU](https://stacks.math.columbia.edu/tag/06YU)
* [Stacks Project, Tag 0FZ6](https://stacks.math.columbia.edu/tag/0FZ6)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

variable {S X Y : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- The functor `Ψ_M : D(𝒪_{X ×_S Y}) ⟶ D(𝒪_Y)`, `K ⟼ R pr_{2,*}(L pr_1^* M ⊗^𝐋 K)`, for
`M ∈ D(𝒪_X)`. -/
def fourierMukaiKernelFunctor (M : DerivedCategory X.Modules) :
    DerivedCategory (pullback f g).Modules ⥤ DerivedCategory Y.Modules :=
  dtenLeft (pullback f g) ((dpull (pullback.fst f g)).obj M) ⋙ dpush (pullback.snd f g)

/-- `A ⊗^𝐋 -` commutes with the shift, by [Stacks, Tag 06YU]. -/
local instance commShift_kernelFunctorTensor (W : Scheme.{u}) (A : DerivedCategory W.Modules) :
    (dtenLeft W A).CommShift ℤ :=
  (canonicalDerivedTensorProduct W.toRingedSpace.sheaf).commShift_right A

/-- `A ⊗^𝐋 -` is exact, by [Stacks, Tag 06YU]. -/
local instance isTriangulated_kernelFunctorTensor (W : Scheme.{u})
    (A : DerivedCategory W.Modules) : (dtenLeft W A).IsTriangulated :=
  (canonicalDerivedTensorProduct W.toRingedSpace.sheaf).exact_right A

attribute [local instance] commShift_derivedPushforward isTriangulated_derivedPushforward

/-- `R p_*` commutes with the shift. -/
local instance commShift_kernelFunctorDpush {V W : Scheme.{u}} (p : V ⟶ W) :
    (dpush p).CommShift ℤ :=
  commShift_derivedPushforward p.toLRSHom.toShHom

/-- `R p_*` is exact. -/
local instance isTriangulated_kernelFunctorDpush {V W : Scheme.{u}} (p : V ⟶ W) :
    (dpush p).IsTriangulated :=
  isTriangulated_derivedPushforward p.toLRSHom.toShHom

/-- `Ψ_M` commutes with the shift. -/
instance commShift_fourierMukaiKernelFunctor (M : DerivedCategory X.Modules) :
    (fourierMukaiKernelFunctor f g M).CommShift ℤ :=
  Functor.CommShift.comp (F := dtenLeft (pullback f g) ((dpull (pullback.fst f g)).obj M))
    (G := dpush (pullback.snd f g))

/-- `Ψ_M` is an exact functor of triangulated categories. -/
instance isTriangulated_fourierMukaiKernelFunctor (M : DerivedCategory X.Modules) :
    (fourierMukaiKernelFunctor f g M).IsTriangulated :=
  Functor.IsTriangulated.instComp (F := dtenLeft (pullback f g) ((dpull (pullback.fst f g)).obj M))
    (G := dpush (pullback.snd f g))

/-- `Ψ_M(𝒪_Δ) ≅ M` for a separated `f : X ⟶ S` and `M ∈ D(𝒪_X)`, where `𝒪_Δ = Δ_*𝒪_X` is the direct
image of the structure sheaf along the diagonal, in degree zero. -/
def fourierMukaiKernelFunctorDiagonalIso [IsSeparated f] (M : DerivedCategory X.Modules) :
    (fourierMukaiKernelFunctor f f M).obj
        ((DerivedCategory.singleFunctor (pullback f f).Modules 0).obj
          ((Scheme.Modules.pushforward (pullback.diagonal f)).obj
            (SheafOfModules.unit X.ringCatSheaf))) ≅ M :=
  (fourierMukaiKernelFunctor f f M).mapIso (diagonalKernelIsoDiagonalModule f).symm ≪≫
    (fourierMukaiDiagonalKernelIso f).app M

end AlgebraicGeometry
