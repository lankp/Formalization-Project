/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Triangulated/ProbeKilling.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.CategoryTheory.Triangulated.Pretriangulated
public import Mathlib.CategoryTheory.Triangulated.TriangleShift
public import Mathlib.CategoryTheory.Linear.LinearFunctor
public import Mathlib.CategoryTheory.Shift.CommShift
public import Mathlib.LinearAlgebra.FiniteDimensional.Basic
public import Mathlib.LinearAlgebra.Dimension.RankNullity
public import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
public import Mathlib.Algebra.BigOperators.Finprod

/-!
# Morphisms from an object, measured by a fully faithful functor

## Main definitions

* `DCAG.Triangulated.ProbeKilling.Probe`: an object `P` with a fully faithful functor `G` compatible
  with the shifts and an isomorphism `G P ≅ U`.
* `DCAG.Triangulated.ProbeKilling.Probe.read`: the bijection of `Hom(P, Y⟦j⟧)` with
  `Hom(U, (G Y)⟦j⟧)`.
-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace DCAG.Triangulated.ProbeKilling

universe w v u

variable {C : Type u} [Category.{v} C] [Preadditive C] [HasZeroObject C] [HasShift C ℤ]
  [∀ n : ℤ, (shiftFunctor C n).Additive] [Pretriangulated C]

/-- An object `P` of `C` with an additive, fully faithful endofunctor `G` of `C` that is compatible
with the shifts, and an isomorphism `G P ≅ U`. The functor `G` need not be linear. -/
structure Probe (C : Type u) [Category.{v} C] [Preadditive C] [HasShift C ℤ] where
  /-- The object whose morphisms into shifts are to be killed. -/
  P : C
  /-- The object out of which the morphisms are measured. -/
  U : C
  /-- The measuring functor. -/
  G : C ⥤ C
  /-- The measuring functor commutes with the shifts. -/
  [commShift : G.CommShift ℤ]
  /-- The measuring functor is additive. -/
  [additive : G.Additive]
  /-- The measuring functor is fully faithful. -/
  ff : G.FullyFaithful
  /-- The measuring functor carries `P` to `U`. -/
  ι : G.obj P ≅ U

attribute [instance] Probe.commShift Probe.additive

namespace Probe

variable (p : Probe C)

/-- The bijection of `Hom(P, Y⟦j⟧)` with `Hom(U, (G Y)⟦j⟧)` given by `G`. -/
noncomputable def read (Y : C) (j : ℤ) : (p.P ⟶ Y⟦j⟧) ≃ (p.U ⟶ (p.G.obj Y)⟦j⟧) :=
  p.ff.homEquiv.trans (p.ι.homFromEquiv.trans ((p.G.commShiftIso j).app Y).homToEquiv)

end Probe

end DCAG.Triangulated.ProbeKilling
