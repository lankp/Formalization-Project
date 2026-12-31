/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/MinusAdamsOperator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.SheavesOfModules.LeftDualOnSpace
public import Preliminaries.SheavesOfModules.OnSpace
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualPullback

/-!
# Duality of finite locally free modules

Let `ℰ` be a finite locally free module on a scheme. The dual `ℰ^∨` is a left dual of `ℰ` in the
monoidal category of modules, and it commutes with pullback.

## Main definitions

* `AlgebraicGeometry.VectorBundleKZero.dualSheafExactPairing`: the dual of a finite locally free
  module on a scheme is a left dual of it, with the canonical coevaluation `𝒪_X ⟶ ℰ ⊗ ℰ^∨` and the
  canonical evaluation `ℰ^∨ ⊗ ℰ ⟶ 𝒪_X`.
* `AlgebraicGeometry.VectorBundleKZero.pullbackDualSheafIso`: `f^*(ℰ^∨) ≅ (f^*ℰ)^∨`.

## Main results

* `AlgebraicGeometry.VectorBundleKZero.isLocallyFiniteFreeSummand_of_isFiniteLocallyFree`: a finite
  locally free sheaf of modules on a scheme is locally a direct summand of a finite free module.
* `AlgebraicGeometry.VectorBundleKZero.isFiniteLocallyFree_pullback`: the pullback of a finite
  locally free module is finite locally free, at the spelling of finite local freeness that
  `K₀(Vect(X))` is built over.

## References

* [Stacks Project, Tag 0FV8](https://stacks.math.columbia.edu/tag/0FV8)
* [Stacks Project, Tag 0GMX](https://stacks.math.columbia.edu/tag/0GMX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits MonoidalCategory
open DCAG.FiniteLocallyFree

universe u

namespace AlgebraicGeometry.VectorBundleKZero

open DCAG.SheafOfModules.OnSpace

attribute [local instance] DCAG.SheafOfModules.OnSpace.monoidal

variable (X : Scheme.{u})

/-- A finite locally free sheaf of modules on a scheme is locally a direct summand of a finite free
module. -/
theorem isLocallyFiniteFreeSummand_of_isFiniteLocallyFree
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    DCAG.SheafOfModules.IsLocallyFiniteFreeSummand X.toRingedSpace M := by
  have : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u}
      (R := structureSheafRing X.toRingedSpace) M :=
    @DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X M hM
  exact DCAG.SheafOfModules.OnSpace.isLocallyFiniteFreeSummand_of_isFiniteLocallyFree
    X.toRingedSpace M

/-- The dual of a finite locally free module on a scheme is a left dual of it, with the canonical
coevaluation `𝒪_X ⟶ ℰ ⊗ ℰ^∨` and the canonical evaluation `ℰ^∨ ⊗ ℰ ⟶ 𝒪_X`. -/
@[instance_reducible]
noncomputable def dualSheafExactPairing
    (M : SheafOfModules.{u} (structureSheafRing X.toRingedSpace))
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    ExactPairing M (dualSheaf X.toRingedSpace M) :=
  DCAG.SheafOfModules.OnSpace.dualSheafExactPairing X.toRingedSpace M
    (isLocallyFiniteFreeSummand_of_isFiniteLocallyFree X M hM)

variable {X}

section Pullback

/-- The pullback of a finite locally free module is finite locally free, at the spelling of finite
local freeness that `K₀(Vect(X))` is built over. -/
theorem isFiniteLocallyFree_pullback {Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    IsFiniteLocallyFree.{u, u, u} (R := Y.ringCatSheaf) ((Scheme.Modules.pullback f).obj M) :=
  @DCAG.StalkFreeBridge.finiteLocallyFree_isFiniteLocallyFree Y
    ((Scheme.Modules.pullback f).obj M)
    (DCAG.Chow.isFiniteLocallyFree_pullback f M
      (@DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X M hM))

/-- `f^*(ℰ^∨) ≅ (f^*ℰ)^∨`. -/
@[ega "0 5.4.5" "special case",
  ega "III 7.7.9" "(i)",
  ega "IV 18.5.1" "base change of the dual",
  sga "3 I 4.6.5" "Case F′ = O_S"]
noncomputable def pullbackDualSheafIso {Y : Scheme.{u}} (f : Y ⟶ X) (M : X.Modules)
    (hM : IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) M) :
    (Scheme.Modules.pullback f).obj (dualSheaf X.toRingedSpace M) ≅
      dualSheaf Y.toRingedSpace ((Scheme.Modules.pullback f).obj M) :=
  @asIso _ _ _ _ (DCAG.Chow.pullbackDualMap f M) (DCAG.Chow.pullbackDualMap_isIso f M
    (@DCAG.StalkFreeBridge.isFiniteLocallyFree_of_finiteLocallyFree X M hM))

end Pullback

end AlgebraicGeometry.VectorBundleKZero
