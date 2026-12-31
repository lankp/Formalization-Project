/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/GlobalSections/CohomologyAtTheTerminalObject.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Sites.SheafCohomology.Basic
public import Mathlib.CategoryTheory.Sites.Spaces

/-!
# Sheaf cohomology over a terminal object is global sheaf cohomology

For an abelian sheaf `F` on a site, `CategoryTheory.Sheaf.H F n` is the `Ext` group from the
constant sheaf `ℤ`, and `CategoryTheory.Sheaf.H' F n U` is the `Ext` group from the free abelian
sheaf on `U`. If `U` is a terminal object, then the two sheaves are isomorphic, hence so are the
cohomology groups.

## Main definitions

* `DCAG.Cohomology.TerminalCohomology.freeOfTerminalIsoConstantSheaf`: the isomorphism of the two
  sheaves.
* `DCAG.Cohomology.TerminalCohomology.h'IsoH` and
  `DCAG.Cohomology.TerminalCohomology.h'AddEquivH`: the isomorphism `H^n(U, F) ≅ H^n(F)`.

## Main results

* `DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'`: `H^n(F) = 0` if and
  only if `H^n(U, F) = 0`.
* `DCAG.Cohomology.TerminalCohomology.subsingleton_H_iff_subsingleton_H'_top`: the same for the
  open sets of a topological space.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Abelian CategoryTheory.Limits Opposite TopologicalSpace

universe w' v u

namespace DCAG.Cohomology.TerminalCohomology

variable {C : Type u} [Category.{v} C]

/-- The presheaf represented by a terminal object is the constant presheaf at a singleton. -/
def yonedaObjIsoConstPUnit (U : C) (hU : IsTerminal U) :
    yoneda.obj U ≅ (Functor.const Cᵒᵖ).obj (PUnit.{v + 1}) :=
  NatIso.ofComponents
    (fun V ↦ Equiv.toIso
      (@Equiv.equivPUnit _ ⟨⟨hU.from V.unop⟩, fun _ ↦ hU.hom_ext _ _⟩))
    (fun _ ↦ rfl)

/-- The free abelian group on a singleton is `ℤ`. -/
def freeObjPUnitIsoULiftInt :
    AddCommGrpCat.free.obj (PUnit.{v + 1}) ≅ AddCommGrpCat.of (ULift.{v} ℤ) :=
  ((FreeAbelianGroup.uniqueEquiv PUnit.{v + 1}).trans AddEquiv.ulift.symm).toAddCommGrpIso

/-- The free abelian presheaf on a terminal object is the constant presheaf `ℤ`. -/
def freeYonedaIsoConstULiftInt (U : C) (hU : IsTerminal U) :
    yoneda.obj U ⋙ AddCommGrpCat.free ≅
      (Functor.const Cᵒᵖ).obj (AddCommGrpCat.of (ULift.{v} ℤ)) :=
  Functor.isoWhiskerRight (yonedaObjIsoConstPUnit U hU) AddCommGrpCat.free ≪≫
    Functor.constComp _ _ _ ≪≫ (Functor.const Cᵒᵖ).mapIso freeObjPUnitIsoULiftInt

variable (J : GrothendieckTopology C) [HasSheafify J AddCommGrpCat.{v}]

/-- The free abelian sheaf on a terminal object is the constant sheaf `ℤ`. -/
def freeOfTerminalIsoConstantSheaf (U : C) (hU : IsTerminal U) :
    (presheafToSheaf J AddCommGrpCat.{v}).obj (yoneda.obj U ⋙ AddCommGrpCat.free) ≅
      (constantSheaf J AddCommGrpCat.{v}).obj (AddCommGrpCat.of (ULift.{v} ℤ)) :=
  (presheafToSheaf J AddCommGrpCat.{v}).mapIso (freeYonedaIsoConstULiftInt U hU)

variable [HasExt.{w'} (Sheaf J AddCommGrpCat.{v})]

/-- For an abelian sheaf `F` and a terminal object `U` one has `H^n(U, F) ≅ H^n(F)`. -/
def h'IsoH (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (U : C) (hU : IsTerminal U) :
    Sheaf.H' F n U ≅ AddCommGrpCat.of (Sheaf.H.{w'} F n) :=
  ((extFunctor n).mapIso (freeOfTerminalIsoConstantSheaf J U hU).symm.op).app F

/-- The isomorphism `h'IsoH` as an additive equivalence. -/
def h'AddEquivH (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (U : C) (hU : IsTerminal U) :
    Sheaf.H' F n U ≃+ Sheaf.H.{w'} F n :=
  (h'IsoH J F n U hU).addCommGroupIsoToAddEquiv

/-- For a terminal object `U` one has `H^n(F) = 0` if and only if `H^n(U, F) = 0`. -/
theorem subsingleton_H_iff_subsingleton_H' (F : Sheaf J AddCommGrpCat.{v}) (n : ℕ) (U : C)
    (hU : IsTerminal U) :
    Subsingleton (Sheaf.H.{w'} F n) ↔ Subsingleton (Sheaf.H' F n U) :=
  ⟨fun _ ↦ (h'AddEquivH J F n U hU).toEquiv.subsingleton,
   fun _ ↦ (h'AddEquivH J F n U hU).toEquiv.symm.subsingleton⟩

section Opens

variable {X : Type u} [TopologicalSpace X]

variable [HasSheafify (Opens.grothendieckTopology X) AddCommGrpCat.{u}]
  [HasExt.{w'} (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u})]

/-- For an abelian sheaf `F` on a topological space `X` one has `H^n(F) = 0` if and only if the
cohomology presheaf vanishes at `X`. -/
theorem subsingleton_H_iff_subsingleton_H'_top
    (F : Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{u}) (n : ℕ) :
    Subsingleton (Sheaf.H.{w'} F n) ↔
      Subsingleton ((F.cohomologyPresheaf n).obj (op (⊤ : Opens X))) :=
  subsingleton_H_iff_subsingleton_H' (Opens.grothendieckTopology X) F n ⊤ isTerminalTop

end Opens

end DCAG.Cohomology.TerminalCohomology
