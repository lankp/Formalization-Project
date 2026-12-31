/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Fibres/BertiniPullbackTrivialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.Topology.OpensMapFinal

/-!
# The inverse image of the structure sheaf

## Main definitions

* `DCAG.Divisors.unitComparison`: the isomorphism `f^* 𝒪_Y ⟶ 𝒪_X`.
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.Divisors

variable {X Y : Scheme.{u}} (f : X ⟶ Y)

/-- The pushforward of sheaves of modules along a morphism of schemes is a right adjoint. -/
instance isRightAdjoint_pushforward :
    (SheafOfModules.pushforward.{u} f.toRingCatSheafHom).IsRightAdjoint :=
  (Scheme.Modules.pullbackPushforwardAdjunction f).isRightAdjoint

/-- The preimage functor on opens along `f` is final. -/
instance final_opensMap_base : (TopologicalSpace.Opens.map f.base).Final :=
  DCAG.Topology.final_opensMap f.base

/-- The canonical morphism `f^* 𝒪_Y ⟶ 𝒪_X`. -/
def unitComparison : (Scheme.Modules.pullback f).obj (SheafOfModules.unit Y.ringCatSheaf) ⟶
    SheafOfModules.unit X.ringCatSheaf :=
  SheafOfModules.pullbackObjUnitToUnit.{u} f.toRingCatSheafHom

/-- The canonical morphism `f^* 𝒪_Y ⟶ 𝒪_X` is an isomorphism. -/
instance isIso_unitComparison : IsIso (unitComparison f) :=
  SheafOfModules.instIsIsoPullbackObjUnitToUnitOfFinal f.toRingCatSheafHom

end DCAG.Divisors
