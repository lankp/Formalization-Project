/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/TensorEulerZeroDim/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Varieties.CurveTensorEulerUnit.Symmetry
public import SchemeTheory.Varieties.EulerCharDirectSum.Basic
public import SchemeTheory.Varieties.TwistedSheaf.ZeroDimensionalTensor

/-!
# The Euler characteristic of a twist in dimension zero, in rank one

Let `X` be proper over a field `k` and let `𝒢` be a coherent `𝒪_X`-module with `dim Supp 𝒢 ≤ 0`. For
a finite locally free module `ℰ` of rank `n`, [Stacks, Tag 0AYT] (5) says that
`χ(X, ℰ ⊗ 𝒢) = n · χ(X, 𝒢)`. This is proved here for `ℰ` invertible, for `ℰ` finite locally free of
rank one, and for every `ℰ` with an isomorphism `ℰ ⊗ 𝒢 ≅ 𝒢^{⊞ n}`.

## Main results

* `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isInvertible`:
  `χ(X, ℳ ⊗ 𝒢) = 1 · χ(X, 𝒢)` for `ℳ` invertible.
* `exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank_one`, in the namespace
  `AlgebraicGeometry`: `χ(X, ℰ ⊗ 𝒢) = 1 · χ(X, 𝒢)` for `ℰ` finite locally free of rank one.
* `AlgebraicGeometry.exists_eulerCharacteristic_tensorSheaf_eq_mul_of_iso_biprodPow`:
  `χ(X, ℰ ⊗ 𝒢) = n · χ(X, 𝒢)` given an isomorphism `ℰ ⊗ 𝒢 ≅ 𝒢^{⊞ n}`.

## References

* [Stacks Project, Tag 0AYT](https://stacks.math.columbia.edu/tag/0AYT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace

universe u

/-- The tensor product of two sheaves of modules on the scheme `X`. -/
local macro:70 E:term:70 " ⊗ₘ[" X:term "] " F:term:71 : term =>
  `(((DCAG.SheafOfModules.Tensor.sheafTensor
    ⟨(AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.presheaf,
      (AlgebraicGeometry.Scheme.toLocallyRingedSpace $X).toRingedSpace.IsSheaf⟩).obj $E).obj $F)

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- Let `X` be proper over a field, `𝒢` a coherent module with support of dimension at most zero and
`ℳ` an invertible module. Then `ℳ ⊗ 𝒢` is coherent and `χ(X, ℳ ⊗ 𝒢) = 1 · χ(X, 𝒢)`. This is [Stacks,
Tag 0AYT] (5) for an invertible module. -/
theorem exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isInvertible [IsProper f]
    (M G : X.Modules) [DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 M]
    [hG : SheafOfModules.IsCoherent G]
    (hdim : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0) :
    ∃ hT : (M ⊗ₘ[X] G).IsCoherent,
      @eulerCharacteristic k _ X f _ (M ⊗ₘ[X] G) hT =
        (1 : ℤ) * eulerCharacteristic k f G := by
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian f
  obtain ⟨e₀⟩ := nonempty_tensorModulesIso_of_topologicalKrullDim_supp_le_zero G hdim M
  have e : ((M ⊗ₘ[X] G) : X.Modules) ≅ G :=
    (DCAG.SheafOfModules.TensorPresentations.tensorSheafSwap X.toRingedSpace M G).trans e₀
  have hT : (M ⊗ₘ[X] G).IsCoherent := by
    let P : ObjectProperty X.Modules := fun N ↦ N.IsCoherent
    let : P.IsWeakSerreClass := _root_.DCAG.SheafOfModules.coherentModules_isWeakSerreClass
    exact P.prop_of_iso e.symm hG
  refine ⟨hT, ?_⟩
  rw [@eulerCharacteristic_eq_of_iso k _ X f _ _ _ hT hG e, one_mul]

/-- Let `X` be proper over a field, `𝒢` a coherent module with support of dimension at most zero and
`ℰ` a finite locally free module of rank one. Then `ℰ ⊗ 𝒢` is coherent and `χ(X, ℰ ⊗ 𝒢) = 1 · χ(X,
𝒢)`. This is [Stacks, Tag 0AYT] (5) in rank one. -/
theorem exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isFiniteLocallyFreeOfRank_one
    [IsProper f] (E G : X.Modules)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} E 1]
    [SheafOfModules.IsCoherent G]
    (hdim : topologicalKrullDim (_root_.SheafOfModules.supp G) ≤ 0) :
    ∃ hT : (E ⊗ₘ[X] G).IsCoherent,
      @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] G) hT =
        (1 : ℤ) * eulerCharacteristic k f G :=
  have : DCAG.SheafOfModules.IsInvertible X.presheaf X.ringCatSheaf.2 E :=
    (DCAG.SheafOfModules.Scheme.isInvertible_iff_isFiniteLocallyFreeOfRank_one X E).2 ‹_›
  exists_eulerCharacteristic_tensorSheaf_eq_mul_of_isInvertible k f E G hdim

/-- Let `X` be proper over a field, `𝒢` a coherent module and `ℰ` a module with an isomorphism `ℰ ⊗
𝒢 ≅ 𝒢^{⊞ n}`. Then `ℰ ⊗ 𝒢` is coherent and `χ(X, ℰ ⊗ 𝒢) = n · χ(X, 𝒢)`. -/
theorem exists_eulerCharacteristic_tensorSheaf_eq_mul_of_iso_biprodPow [IsProper f]
    (E G : X.Modules) [SheafOfModules.IsCoherent G] (n : ℕ)
    (e : ((E ⊗ₘ[X] G) : X.Modules)
      ≅
      Scheme.Modules.biprodPow G n) :
    ∃ hT : (E ⊗ₘ[X] G).IsCoherent,
      @eulerCharacteristic k _ X f _ (E ⊗ₘ[X] G) hT =
        (n : ℤ) * eulerCharacteristic k f G :=
  exists_eulerCharacteristic_eq_mul_of_iso_biprodPow k f G _ n e

end AlgebraicGeometry
