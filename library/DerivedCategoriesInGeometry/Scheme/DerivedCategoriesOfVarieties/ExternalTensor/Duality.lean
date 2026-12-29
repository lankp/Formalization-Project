/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/Duality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.TensorPowerCoherence
public import SchemeTheory.ChowHomologyAndChernClasses.MinusAdamsOperator
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.MorphismsOfSchemes.ResolutionsAndBounds.ExternalTensorFunctorial
public import SchemeTheory.PropertiesOfSchemes.OnSpaceMonoidalScheme

/-!
# The dual of an external tensor product

Let `f : X ⟶ S` and `g : Y ⟶ S` be morphisms of schemes, let `ℰ` be a finite locally free
`𝒪_X`-module and `𝒢` a finite locally free `𝒪_Y`-module, and let

`ℰ ⊠ 𝒢 = pr₁^*ℰ ⊗_{𝒪_{X ×_S Y}} pr₂^*𝒢`

be their external tensor product on `X ×_S Y` ([Stacks, Tag 0G46]). This file proves

`(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨`,

naturally in `ℰ` and `𝒢`: for a finite locally free module the dual sheaf is a *left dual* in the
monoidal category of modules, duals are unique up to a canonical isomorphism, and `ℰ^∨ ⊠ 𝒢^∨` is a
left dual of `ℰ ⊠ 𝒢`.

## Main definitions

* `AlgebraicGeometry.externalTensorProductFirstPairing` and
  `AlgebraicGeometry.externalTensorProductSecondPairing`: `pr₁^*(ℰ^∨)` is a left dual of `pr₁^*ℰ`
  and `pr₂^*(𝒢^∨)` is a left dual of `pr₂^*𝒢`.
* `AlgebraicGeometry.externalTensorProductExactPairing`: **`ℰ^∨ ⊠ 𝒢^∨` is a left dual of
  `ℰ ⊠ 𝒢`**, with its canonical coevaluation and evaluation.
* `AlgebraicGeometry.externalTensorProductDualIso`: **the isomorphism
  `(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨`.**

## Main results

* `AlgebraicGeometry.isFiniteLocallyFree_externalTensorProduct`: the external tensor product of
  two finite locally free modules is finite locally free.

## Implementation notes

`ℰ^∨ ⊠ 𝒢^∨` is a left dual of `ℰ ⊠ 𝒢` because `pr₁^*(ℰ^∨)` is a left dual of `pr₁^*ℰ` and
`pr₂^*(𝒢^∨)` is a left dual of `pr₂^*𝒢` — this is
`AlgebraicGeometry.VectorBundleKZero.pullbackDualSheafIso`, that duality commutes with pullback of
finite locally free modules, transported along `CategoryTheory.exactPairingCongrRight` — and
because a tensor product of left duals is a left dual of the tensor product, which is Mathlib's
`CategoryTheory.ExactPairing.tensor` ([Stacks, Tag 0FFS]). Mathlib states the latter with the two
factors of the dual in the opposite order, so the symmetry of the tensor product sheaf,
`DCAG.SheafOfModules.tensorSheafBraiding`, is applied once at the end to put them back; its two
tensor products are those of [Stacks, Tag 05NA] and agree with the ones here by `rfl`.

The dual sheaf of a finite locally free module is a left dual for the monoidal structure
`DCAG.SheafOfModules.OnSpace.monoidal` on modules over the underlying ringed space, whose tensor
product on objects *is* the tensor product sheaf `DCAG.SheafOfModules.Tensor.sheafTensor` out of
which the external tensor product is built — so `ℰ ⊠ 𝒢` is literally `pr₁^*ℰ ⊗ pr₂^*𝒢` for that
structure, by `rfl`. That structure can only be synthesised at the spelling
`CategoryTheory.SheafOfModules (structureSheafRing W.toRingedSpace)` of the category of
`𝒪_W`-modules and not at the spelling `AlgebraicGeometry.Scheme.Modules` used here, so
`onSpaceModulesMonoidal` renames it and the exact pairings below are passed to
`CategoryTheory.exactPairingCongrRight` and `CategoryTheory.ExactPairing.tensor` as explicit
arguments rather than found by instance search: the two spellings are definitionally equal, so
unification sees through them, but the discrimination tree that instance search is keyed into does
not.

The dual of a morphism in this monoidal language is its right adjoint mate,
`CategoryTheory.rightAdjointMate`. A mate is taken with respect to a chosen left dual, so the dual
of `φ ⊠ ψ` has two readings, `dualSheafMate` through the canonical dual `(ℰ ⊠ 𝒢)^∨` and
`externalTensorProductMate` through the pairing `externalTensorProductExactPairing`, and naturality
is the statement that `externalTensorProductDualIso` carries the first to the second.

The canonical pairing `AlgebraicGeometry.VectorBundleKZero.dualSheafExactPairing` spells the dual
`DCAG.SheafOfModules.OnSpace.dualSheaf`, while the statements here use
`DCAG.AlgebraicGeometry.ReflexiveModules.dualSheaf`. The two are definitionally equal, but
`dualSheafMate`, `externalTensorProductDualIso` and the proof of
`externalTensorProductDualIso_naturality` name the dual object explicitly in the second spelling:
otherwise unification identifies the two spellings inside the right adjoint mates by unfolding the
monoidal structure down to the sheafification of its tensor product, and times out.

## References

* [Stacks Project, Tag 0G46](https://stacks.math.columbia.edu/tag/0G46)
* [Stacks Project, Tag 0FFS](https://stacks.math.columbia.edu/tag/0FFS)
* [Stacks Project, Tag 0FNV](https://stacks.math.columbia.edu/tag/0FNV)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.FiniteLocallyFree DCAG.SheafOfModules.TensorStalkRingedSpace

universe u v

namespace AlgebraicGeometry

open DCAG.AlgebraicGeometry.ReflexiveModules AlgebraicGeometry.VectorBundleKZero

attribute [local instance] onSpaceModulesMonoidal

variable {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)

/-- **`pr₁^*(ℰ^∨)` is a left dual of `pr₁^*ℰ`**, for a finite locally free `𝒪_X`-module `ℰ`. -/
@[instance_reducible]
noncomputable def externalTensorProductFirstPairing (E : X.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E) :
    ExactPairing ((Scheme.Modules.pullback (pullback.fst f g)).obj E)
      ((Scheme.Modules.pullback (pullback.fst f g)).obj (dualSheaf E)) :=
  @exactPairingCongrRight _ _ _ _ _ _
    (dualSheafExactPairing (pullback f g)
      ((Scheme.Modules.pullback (pullback.fst f g)).obj E)
      (isFiniteLocallyFree_pullback (pullback.fst f g) E hE))
    (pullbackDualSheafIso (pullback.fst f g) E hE)

/-- **`pr₂^*(𝒢^∨)` is a left dual of `pr₂^*𝒢`**, for a finite locally free `𝒪_Y`-module `𝒢`. -/
@[instance_reducible]
noncomputable def externalTensorProductSecondPairing (G : Y.Modules)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    ExactPairing ((Scheme.Modules.pullback (pullback.snd f g)).obj G)
      ((Scheme.Modules.pullback (pullback.snd f g)).obj (dualSheaf G)) :=
  @exactPairingCongrRight _ _ _ _ _ _
    (dualSheafExactPairing (pullback f g)
      ((Scheme.Modules.pullback (pullback.snd f g)).obj G)
      (isFiniteLocallyFree_pullback (pullback.snd f g) G hG))
    (pullbackDualSheafIso (pullback.snd f g) G hG)

/-- **`ℰ^∨ ⊠ 𝒢^∨` is a left dual of `ℰ ⊠ 𝒢`.** For a finite locally free `𝒪_X`-module `ℰ` and
a finite locally free `𝒪_Y`-module `𝒢`, the external tensor product of the duals, with a
coevaluation `𝒪_{X ×_S Y} ⟶ (ℰ ⊠ 𝒢) ⊗ (ℰ^∨ ⊠ 𝒢^∨)` and an evaluation
`(ℰ^∨ ⊠ 𝒢^∨) ⊗ (ℰ ⊠ 𝒢) ⟶ 𝒪_{X ×_S Y}`, satisfies the two triangle identities. -/
@[instance_reducible]
noncomputable def externalTensorProductExactPairing (E : X.Modules) (G : Y.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    ExactPairing (externalTensorProduct f g E G)
      (externalTensorProduct f g (dualSheaf E) (dualSheaf G)) :=
  @exactPairingCongrRight _ _ _ _ _ _
    (@ExactPairing.tensor _ _ _ _ _ _ _
      (externalTensorProductFirstPairing f g E hE)
      (externalTensorProductSecondPairing f g G hG))
    (DCAG.SheafOfModules.tensorSheafBraiding (pullback f g).toRingedSpace.presheaf
      (structureSheafRing (pullback f g).toRingedSpace).property
      ((Scheme.Modules.pullback (pullback.fst f g)).obj (dualSheaf E))
      ((Scheme.Modules.pullback (pullback.snd f g)).obj (dualSheaf G)))

/-- **The external tensor product of two finite locally free modules is finite locally
free.** -/
theorem isFiniteLocallyFree_externalTensorProduct (E : X.Modules) (G : Y.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    IsFiniteLocallyFree.{u, u, u} (R := (pullback f g).ringCatSheaf)
      (externalTensorProduct f g E G) :=
  @isFiniteLocallyFree_tensorObj (pullback f g) _ _
    (isFiniteLocallyFree_pullback (pullback.fst f g) E hE)
    (isFiniteLocallyFree_pullback (pullback.snd f g) G hG)

/-- **`(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨`.** The dual of an external tensor product of finite locally free
modules is the external tensor product of the duals: the canonical comparison
`CategoryTheory.rightDualIso` of the two left duals of `ℰ ⊠ 𝒢`. -/
noncomputable def externalTensorProductDualIso (E : X.Modules) (G : Y.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    dualSheaf (externalTensorProduct f g E G) ≅
      externalTensorProduct f g (dualSheaf E) (dualSheaf G) :=
  @rightDualIso _ _ (onSpaceModulesMonoidal (pullback f g)) _
    (dualSheaf (externalTensorProduct f g E G)) _
    (dualSheafExactPairing (pullback f g) (externalTensorProduct f g E G)
      (isFiniteLocallyFree_externalTensorProduct f g E G hE hG))
    (externalTensorProductExactPairing f g E G hE hG)

end AlgebraicGeometry

end
