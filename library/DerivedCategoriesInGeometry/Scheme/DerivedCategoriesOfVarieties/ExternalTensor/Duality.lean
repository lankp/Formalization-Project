/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/DerivedVarieties/ExternalTensor/Duality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.VectorBundleKGroup
public import Mathlib.CategoryTheory.Abelian.Pseudoelements
public import Preliminaries.ModulesOnSites.InternalHomAndFlatness.InternalHomFirstVariable
public import Preliminaries.ModulesOnSites.Sheaf.FlatCriterion
public import Preliminaries.ModulesOnSites.Sheaf.FlatRelationSheaves
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleRankOne.Unconditional
public import Preliminaries.ModulesOnSites.Sheaf.StalkwiseExactness
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.SheavesOfModules.InternalHomCoherent.LocalKernel
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualExactPairing
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.FiniteLocallyFree
public import SchemeTheory.CohomologyOfSchemes.Coherent.Depth
public import SchemeTheory.CohomologyOfSchemes.CoherentOfFiniteType
public import SchemeTheory.Divisors.RegularImmersion.BaseChangeDivisor
public import SchemeTheory.MorphismsOfSchemes.Conormal.ModulePushforwardIso
public import SchemeTheory.MorphismsOfSchemes.Differentials.ExternalTensorProduct
public import SchemeTheory.MorphismsOfSchemes.ExternalTensorPullback.Bilinear
public import SchemeTheory.MorphismsOfSchemes.PartTwo.Basic
public import SchemeTheory.MorphismsOfSchemes.Thickenings.ConormalSheaf
public import SchemeTheory.PropertiesOfSchemes.OnSpaceMonoidalScheme
public import SchemeTheory.Varieties.FiberRank.GenericPoint

/-!
# The dual of an external tensor product

Let `f : X ⟶ S` and `g : Y ⟶ S` be morphisms of schemes, `ℰ` a finite locally free `𝒪_X`-module and
`𝒢` a finite locally free `𝒪_Y`-module. Then `(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨` on `X ×_S Y`.

## Main definitions

* `AlgebraicGeometry.externalTensorProductExactPairing`: `ℰ^∨ ⊠ 𝒢^∨` is a left dual of `ℰ ⊠ 𝒢`.
* `AlgebraicGeometry.externalTensorProductDualIso`: the isomorphism `(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨`.

## Main results

* `AlgebraicGeometry.isFiniteLocallyFree_externalTensorProduct`: the external tensor product of
  two finite locally free modules is finite locally free.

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

/-- `pr₁^*(ℰ^∨)` is a left dual of `pr₁^*ℰ`, for a finite locally free `𝒪_X`-module `ℰ`. -/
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

/-- `pr₂^*(𝒢^∨)` is a left dual of `pr₂^*𝒢`, for a finite locally free `𝒪_Y`-module `𝒢`. -/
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

/-- `ℰ^∨ ⊠ 𝒢^∨` is a left dual of `ℰ ⊠ 𝒢`. For a finite locally free `𝒪_X`-module `ℰ` and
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

/-- The external tensor product of two finite locally free modules is finite locally
free. -/
theorem isFiniteLocallyFree_externalTensorProduct (E : X.Modules) (G : Y.Modules)
    (hE : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E)
    (hG : IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) G) :
    IsFiniteLocallyFree.{u, u, u} (R := (pullback f g).ringCatSheaf)
      (externalTensorProduct f g E G) :=
  @isFiniteLocallyFree_tensorObj (pullback f g) _ _
    (isFiniteLocallyFree_pullback (pullback.fst f g) E hE)
    (isFiniteLocallyFree_pullback (pullback.snd f g) G hG)

/-- `(ℰ ⊠ 𝒢)^∨ ≅ ℰ^∨ ⊠ 𝒢^∨`. The dual of an external tensor product of finite locally free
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
