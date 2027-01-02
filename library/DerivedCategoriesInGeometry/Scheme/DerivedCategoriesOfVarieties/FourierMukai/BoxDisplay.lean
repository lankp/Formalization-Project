/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/FourierMukai/BoxDisplay.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.ExternalTensor.SingleComparison
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfVarieties.FourierMukai.ProjectionDisplay

/-!
# Fourier-Mukai functors and external tensor products

Let `X` and `Y` be schemes over a field `k`, `K` a kernel on `X ×_k Y`, `ℰ` a module on `X` and `𝒢`
a finite locally free module on `Y`. Then `R pr_{2,*}(K ⊗^𝐋 (ℰ ⊠ 𝒢)) ≅ Φ_K(ℰ) ⊗^𝐋 𝒢`
([Stacks, Tag 0G0E], in the proof).

## Main definitions

* `AlgebraicGeometry.dtenRearrangeIso`: `A ⊗^𝐋 (B ⊗^𝐋 C) ≅ (B ⊗^𝐋 A) ⊗^𝐋 C`.
* `AlgebraicGeometry.kernelTensorBoxSingleIso`: `K ⊗^𝐋 (ℰ ⊠ 𝒢) ≅ (L pr_1^*ℰ ⊗^𝐋 K) ⊗^𝐋 L pr_2^*𝒢`.
* `AlgebraicGeometry.fourierMukaiDisplayIsoOfIsPerfect`,
  `AlgebraicGeometry.fourierMukaiDisplayIso`: `R pr_{2,*}(K ⊗^𝐋 (ℰ ⊠ 𝒢)) ≅ Φ_K(ℰ) ⊗^𝐋 𝒢`, for `𝒢`
  perfect in degree zero and for `𝒢` finite locally free.

## References

* [Stacks Project, Tag 0FPB](https://stacks.math.columbia.edu/tag/0FPB)
* [Stacks Project, Tag 0G0E](https://stacks.math.columbia.edu/tag/0G0E)
-/

@[expose] public noncomputable section

open AlgebraicGeometry.Scheme.Modules (derivedPullback derivedPushforward derivedTensor)
open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces hiding derivedPullback derivedPushforward
open DCAG.DerivedTensor.RingedSite

universe u

namespace AlgebraicGeometry

attribute [local instance 100000] HasDerivedCategory.standard

/-! ### Rearranging a triple derived tensor product -/

/-- `A ⊗^𝐋 (B ⊗^𝐋 C) ≅ (B ⊗^𝐋 A) ⊗^𝐋 C` on `D(𝒪_W)`, by associativity and commutativity
[Stacks, Tag 0FPB]. -/
def dtenRearrangeIso (W : Scheme.{u}) (A B C : DerivedCategory W.Modules) :
    (dtenLeft W A).obj ((dtenLeft W B).obj C) ≅
      (dtenLeft W (((derivedTensor W).flip.obj A).obj B)).obj C :=
  letI : MonoidalCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedMonoidal W.toRingedSpace.sheaf
  letI : SymmetricCategory (DerivedCategory W.Modules) :=
    DCAG.SheafOfModules.DerivedMonoidal.canonicalDerivedSymmetric W.toRingedSpace.sheaf
  (α_ A B C).symm ≪≫ whiskerRightIso (β_ A B) C

/-! ### Tensoring a kernel with an external tensor product -/

variable (k : Type u) [Field k] {X Y : Scheme.{u}}
  (f : X ⟶ Spec (.of k)) (g : Y ⟶ Spec (.of k))

/-- `K ⊗^𝐋 (ℰ ⊠ 𝒢)[0] ≅ (L pr_1^*ℰ[0] ⊗^𝐋 K) ⊗^𝐋 L pr_2^*𝒢[0]` for a kernel `K` on `X ×_k Y`, a
module `ℰ` on `X` and a module `𝒢` on `Y`. -/
def kernelTensorBoxSingleIso (K : DerivedCategory (Limits.pullback f g).Modules)
    (E : X.Modules) (G : Y.Modules) :
    (dtenLeft (Limits.pullback f g) K).obj
        ((DerivedCategory.singleFunctor (Limits.pullback f g).Modules 0).obj
          (externalTensorProduct f g E G)) ≅
      (dtenLeft (Limits.pullback f g)
          (((derivedTensor (Limits.pullback f g)).flip.obj K).obj
            ((derivedPullback (Limits.pullback.fst f g)).obj
              ((DerivedCategory.singleFunctor X.Modules 0).obj E)))).obj
        ((derivedPullback (Limits.pullback.snd f g)).obj
          ((DerivedCategory.singleFunctor Y.Modules 0).obj G)) :=
  (dtenLeft (Limits.pullback f g) K).mapIso
      (derivedExternalTensorSingleIso k f g E G).symm ≪≫
    dtenRearrangeIso (Limits.pullback f g) K _ _

/-! ### The Fourier-Mukai functor of the kernel -/

/-- `R pr_{2,*}(K ⊗^𝐋 (ℰ ⊠ 𝒢)[0]) ≅ Φ_K(ℰ[0]) ⊗^𝐋 𝒢[0]` for a module `𝒢` that is perfect in degree
zero [Stacks, Tag 0G0E]. -/
def fourierMukaiDisplayIsoOfIsPerfect (K : DerivedCategory (Limits.pullback f g).Modules)
    (E : X.Modules) (G : Y.Modules)
    (hG : DCAG.Cohomology.PerfectComplexes.IsPerfect (X := Y.toRingedSpace)
      ((DerivedCategory.singleFunctor Y.Modules 0).obj G)) :
    (derivedPushforward (Limits.pullback.snd f g)).obj
        ((dtenLeft (Limits.pullback f g) K).obj
          ((DerivedCategory.singleFunctor (Limits.pullback f g).Modules 0).obj
            (externalTensorProduct f g E G))) ≅
      (dtenLeft Y ((fourierMukai f g K).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj E))).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj G) :=
  (derivedPushforward (Limits.pullback.snd f g)).mapIso (kernelTensorBoxSingleIso k f g K E G) ≪≫
    (fourierMukaiTensorSingleIsoOfIsPerfect f g K E G hG).symm

/-- `R pr_{2,*}(K ⊗^𝐋 (ℰ ⊠ 𝒢)[0]) ≅ Φ_K(ℰ[0]) ⊗^𝐋 𝒢[0]` for a finite locally free module `𝒢`
[Stacks, Tag 0G0E]. -/
def fourierMukaiDisplayIso (K : DerivedCategory (Limits.pullback f g).Modules)
    (E : X.Modules) (G : Y.Modules)
    (hG : SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    (derivedPushforward (Limits.pullback.snd f g)).obj
        ((dtenLeft (Limits.pullback f g) K).obj
          ((DerivedCategory.singleFunctor (Limits.pullback f g).Modules 0).obj
            (externalTensorProduct f g E G))) ≅
      (dtenLeft Y ((fourierMukai f g K).obj
            ((DerivedCategory.singleFunctor X.Modules 0).obj E))).obj
        ((DerivedCategory.singleFunctor Y.Modules 0).obj G) :=
  haveI := hG
  haveI : G.IsQuasicoherent :=
    DCAG.AlgebraicGeometry.CoherenceCriteria.isQuasicoherent_of_isFiniteLocallyFree G
  fourierMukaiDisplayIsoOfIsPerfect k f g K E G
    (isPerfect_single_of_isFiniteLocallyFree G hG)

end AlgebraicGeometry
