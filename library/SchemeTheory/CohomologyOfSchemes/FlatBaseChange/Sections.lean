/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChange/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.Flat.LocallyFree
public import Mathlib.RingTheory.Flat.Localization
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.PropertiesOfSchemes.FiniteLocallyFree

/-!
# The pull-back of the structure sheaf

Let `ψ : Y ⟶ Z` be a morphism of schemes.

## Main results

* `DCAG.AlgebraicGeometry.FlatBaseChange.isIso_pullbackObjUnitToUnit`: the homomorphism from the
  pull-back of the structure sheaf of `Z` to the structure sheaf of `Y` is an isomorphism.

## References

* [Stacks Project, Tag 0AKN](https://stacks.math.columbia.edu/tag/0AKN)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite AlgebraicGeometry TopologicalSpace
open scoped TensorProduct

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChange

/-! ### The pullback of the structure sheaf -/

/-- The direct image of modules along a morphism of schemes is a right adjoint. -/
instance isRightAdjoint_pushforward_toRingCatSheafHom {Y Z : Scheme.{u}} (ψ : Y ⟶ Z) :
    (SheafOfModules.pushforward.{u} ψ.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction ψ).isRightAdjoint

/-- The homomorphism from the pull-back of the structure sheaf to the structure sheaf is an
isomorphism. -/
instance isIso_pullbackObjUnitToUnit {Y Z : Scheme.{u}} (ψ : Y ⟶ Z) :
    IsIso (SheafOfModules.pullbackObjUnitToUnit ψ.toRingCatSheafHom) :=
  letI : (Opens.map ψ.base).Final := final_of_representablyFlat _
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal _

end DCAG.AlgebraicGeometry.FlatBaseChange

end
