/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/StalkFiniteType/RingCatStalk.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.ColimitFunctor
public import Mathlib.CategoryTheory.Comma.LocallySmall
public import Mathlib.Topology.Sheaves.Sheafify
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.SheavesOnSpaces.Functors.Module.SemilinearStalk
public import SchemeTheory.PropertiesOfSchemes.Stalk

/-!
# The two stalks of the structure sheaf of a scheme

## Main definitions

* `DCAG.StalkFiniteType.ringCatStalkRingEquiv`: the stalk of the structure sheaf of a scheme in
  rings is isomorphic to the local ring `𝒪_{X, x}`.
* `DCAG.StalkFiniteType.basisRingCatStalk`: a basis of a stalk over `𝒪_{X, x}` is a basis over the
  stalk of the structure sheaf in rings.

## Main results

* `DCAG.StalkFiniteType.ringCatStalk_smul_eq`: the two stalks act on the stalk of a sheaf of modules
  in the same way.
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry CategoryTheory.Limits TopologicalSpace Opposite

universe u

namespace DCAG.StalkFiniteType

variable {X : Scheme.{u}}

/-- The stalk of the structure sheaf of a scheme in rings is isomorphic to the local ring `𝒪_{X,
x}`. -/
def ringCatStalkRingEquiv (x : X) :
    ToType (TopCat.Presheaf.stalk X.ringCatSheaf.obj x) ≃+* ToType (X.presheaf.stalk x) :=
  SemilinearStalk.commStalkRingEquiv X.presheaf x

/-- The two stalks act on the stalk of a sheaf of modules in the same way. -/
theorem ringCatStalk_smul_eq (M : X.Modules) (x : X)
    (c : ToType (X.presheaf.stalk x))
    (m : ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :
    (ringCatStalkRingEquiv x).symm c • m = c • m :=
  (SemilinearStalk.comm_smul_eq X.presheaf x M.val ((ringCatStalkRingEquiv x).symm c) m).symm.trans
    (congrArg (fun y : ToType (X.presheaf.stalk x) ↦ y • m)
      ((ringCatStalkRingEquiv x).apply_symm_apply c))

/-- A basis of a stalk over `𝒪_{X, x}` is a basis over the stalk of the structure sheaf in rings. -/
def basisRingCatStalk {ρ : Type u} (M : X.Modules) (x : X)
    (b : Module.Basis ρ (ToType (X.presheaf.stalk x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x))) :
    Module.Basis ρ (ToType (TopCat.Presheaf.stalk X.ringCatSheaf.obj x))
      (ToType (TopCat.Presheaf.stalk M.val.presheaf x)) :=
  b.mapCoeffs (ringCatStalkRingEquiv x).symm (ringCatStalk_smul_eq M x)

end DCAG.StalkFiniteType

end
