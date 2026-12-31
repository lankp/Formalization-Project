/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Modules/ExtensionByZeroExactness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Preliminaries.ModulesOnSites.ExtensionByZeroAdjunction
import Preliminaries.ModulesOnSites.ExtensionByZeroExactnessFreeModuleUniverse

/-!
# Extension by zero of sheaves of modules is exact

Let `U` be an object of a ringed site `(C, O)` and `j_!` the extension by zero from `C/U`.

## Main results

* `DCAG.Sites.ExtensionByZero.extensionByZero_exact`: `j_!` is exact.
* `DCAG.Sites.ExtensionByZero.extensionByZero_exact_iff`: a short complex on `C/U` is exact if and
  only if its extension by zero is.

## References

* [Stacks Project, Tag 03DJ](https://stacks.math.columbia.edu/tag/03DJ)
* [Stacks Project, Tag 0E8G](https://stacks.math.columbia.edu/tag/0E8G)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.Sites.ExtensionByZero

universe u

variable {C : Type u} [Category.{u} C] (J : GrothendieckTopology C)
  (R : Sheaf J RingCat.{u}) (U : C)
  [HasWeakSheafify J AddCommGrpCat.{u}]
  [J.WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- Restriction of sheaves of modules along `Over.forget U` has a left adjoint, the extension by
zero. -/
@[stacks 03DI "restriction to C/U has a left adjoint"]
instance sheafRestrictionIsRightAdjoint :
    (SheafOfModules.pushforward.{u} (F := Over.forget U)
      (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).IsRightAdjoint :=
  have := presheafRestrictionIsRightAdjoint J R U
  (SheafOfModules.PullbackConstruction.adjunction.{u}
    (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))).isRightAdjoint

/-- Extension by zero preserves monomorphisms. -/
lemma extensionByZero_preservesMonomorphisms :
    Functor.PreservesMonomorphisms (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) :=
  FreeModuleUniverse.extensionByZero_preservesMonomorphisms.{u, u, u, u} J R U

/-- Extension by zero of sheaves of modules from `C/U` to `C` is exact. -/
@[stacks 03DJ,
  stacks 04IX "extension by zero"]
theorem extensionByZero_exact :
    exactFunctor _ _ (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) :=
  FreeModuleUniverse.extensionByZero_exact.{u, u, u, u} J R U

/-- Extension by zero preserves finite limits. -/
instance instPreservesFiniteLimitsExtensionByZero :
    PreservesFiniteLimits (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U))) :=
  ((exactFunctor_iff _).mp (extensionByZero_exact J R U)).1

/-- A short complex of sheaves of modules on `C/U` is exact if and only if its extension by zero is.
-/
@[stacks 0E8G]
theorem extensionByZero_exact_iff (S : ShortComplex (SheafOfModules.{u} (R.over U))) :
    (S.map (SheafOfModules.pullback.{u}
      (F := Over.forget U) (𝟙 (R.over U) : (R.over U) ⟶ (R.over U)))).Exact ↔ S.Exact :=
  FreeModuleUniverse.extensionByZero_exact_iff.{u, u, u, u} J R U S

end DCAG.Sites.ExtensionByZero
