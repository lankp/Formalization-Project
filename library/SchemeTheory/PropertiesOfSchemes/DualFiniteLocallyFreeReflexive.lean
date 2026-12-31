/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/DualFiniteLocallyFreeReflexive.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.SheavesOfModules.StalkFreeBridge.StalkFree
public import SchemeTheory.ChowHomologyAndChernClasses.BivariantLemmas.VirtualNormalBundleBaseChange
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.DualFiniteLocallyFree
public import SchemeTheory.Divisors.ReflexiveStalk.Basic

/-!
# A finite locally free module is reflexive

Let `X` be a scheme and `ℰ` a finite locally free `𝒪_X`-module. Then the canonical map
`ℰ ⟶ ℰ^∨∨` is an isomorphism.

Both `ℰ` and `ℰ^∨` are of finite presentation, so by the stalkwise criterion of Tag 0AY3,
`DCAG.AlgebraicGeometry.ReflexiveModules.isReflexive_of_forall_modStalk`, it suffices that
every stalk `ℰ_x` is a reflexive `𝒪_{X,x}`-module; and `ℰ_x` is finite free.

## Main results

* `DCAG.AlgebraicGeometry.ReflexiveModules.isReflexive_of_isFiniteLocallyFree` — a finite
  locally free module is reflexive.
* `DCAG.AlgebraicGeometry.ReflexiveModules.isIso_toDoubleDual_of_isFiniteLocallyFree` — the same,
  as an instance-ready statement about `toDoubleDual`.

## References

* [Stacks Project, Tag 0AY3](https://stacks.math.columbia.edu/tag/0AY3)
* [Stacks Project, Tag 01CP](https://stacks.math.columbia.edu/tag/01CP)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry DCAG.SheafOfModules.SheafHomStalk

universe u

namespace DCAG.AlgebraicGeometry.ReflexiveModules

/-- **A finite locally free module on a scheme is reflexive**: the canonical map `ℰ ⟶ ℰ^∨∨` is an
isomorphism. -/
theorem isReflexive_of_isFiniteLocallyFree {X : Scheme.{u}} (E : X.Modules)
    [hE : AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E] :
    IsReflexive E := by
  have : E.IsFinitePresentation := DCAG.Chow.isFinitePresentation_of_isFiniteLocallyFree E hE
  have : (dualSheaf E).IsFinitePresentation :=
    DCAG.Chow.isFinitePresentation_of_isFiniteLocallyFree _ (isFiniteLocallyFree_dualSheaf E hE)
  refine isReflexive_of_forall_modStalk E fun x => ?_
  obtain ⟨h1, h2⟩ := DCAG.StalkFreeBridge.freeAndFinite_stalk_of_isFiniteLocallyFree E x
  have h1' : Module.Free (ringStalk X.sheaf x) (modStalk E x) := h1
  have h2' : Module.Finite (ringStalk X.sheaf x) (modStalk E x) := h2
  infer_instance

/-- The canonical map `ℰ ⟶ ℰ^∨∨` of a finite locally free module is an isomorphism. -/
theorem isIso_toDoubleDual_of_isFiniteLocallyFree {X : Scheme.{u}} (E : X.Modules)
    [AlgebraicGeometry.SheafOfModules.IsFiniteLocallyFree.{u, u, u} (R := X.ringCatSheaf) E] :
    IsIso (toDoubleDual E) :=
  isReflexive_of_isFiniteLocallyFree E

end DCAG.AlgebraicGeometry.ReflexiveModules
