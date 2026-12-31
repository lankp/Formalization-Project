/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PicardFunctor.lean and
StacksFrontier/AlgebraicGeometry/Quot/PicardStackSection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import Preliminaries.SheavesOfModules.GradedSectionRing.Preadditive

/-!
# Invertible modules on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.IsInvertibleModule`: invertible modules on the small étale site.
* `AlgebraicGeometry.Space.structureModule`: the structure sheaf as a module.

## Main results

* `AlgebraicGeometry.Space.isInvertibleModule_modulePullback`: the pullback of an invertible module
  is invertible.

## References

* [Stacks, Tags 01CS and 0B8P]
-/

@[expose] public noncomputable section

open CategoryTheory

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-- A module `L` on the small étale site of the algebraic space `Z` is invertible if the tensor
product with `L` is an equivalence ([Stacks, Tag 01CS]). -/
abbrev IsInvertibleModule (Z : AlgebraicSpaces B S hS) (L : Modules.{u, u} B S hS Z.1 Z.2) :
    Prop :=
  DCAG.SheafOfModules.IsInvertible (structureSheaf B S hS Z.1 Z.2).obj
    (structureRingPresheaf_isSheaf B S hS Z.1 Z.2) L

/-- The pullback of an invertible module along a morphism of algebraic spaces is invertible. -/
@[stacks 0B8P "algebraic spaces"]
theorem isInvertibleModule_modulePullback {V W : AlgebraicSpaces B S hS} (q : W ⟶ V)
    (L : Modules.{u, u} B S hS V.1 V.2) (hL : IsInvertibleModule V L) :
    IsInvertibleModule W ((modulePullback B S hS q).obj L) :=
  isInvertible_modulePullback_obj B S hS q L hL

/-- The structure sheaf of the algebraic space `Z`, as a module over itself. -/
abbrev structureModule (Z : AlgebraicSpaces B S hS) : Modules.{u, u} B S hS Z.1 Z.2 :=
  SheafOfModules.unit _

/-- The structure sheaf is an invertible module. -/
theorem isInvertibleModule_structureModule (Z : AlgebraicSpaces B S hS) :
    IsInvertibleModule Z (structureModule Z) :=
  DCAG.SheafOfModules.isInvertible_unit _ _

end AlgebraicGeometry.Space
