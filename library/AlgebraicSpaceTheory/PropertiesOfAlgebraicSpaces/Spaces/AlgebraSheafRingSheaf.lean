/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AlgebraSheafUnderlyingModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.LimitsOfAlgebraicSpaces.Spaces.FiniteAlgebraColimits
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank

/-!
# The sheaf of rings underlying a sheaf of algebras on an algebraic space

## Main definitions

* `AlgebraicGeometry.Space.AlgebraSheaf.ringSheafOfSite`: the sheaf of rings underlying a sheaf of
  algebras.
-/

@[expose] public noncomputable section

open CategoryTheory

universe u m

namespace AlgebraicGeometry.Space.AlgebraSheaf

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
    {F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {hF : IsAlgebraicSpace B S hS F}

/-- The sheaf of rings underlying a sheaf of algebras on the small étale site of an algebraic space.
-/
abbrev ringSheafOfSite (A : AlgebraSheaf.{u, m} B S hS F hF) :
    Sheaf (SmallEtale.topology B S hS F) RingCat.{m} :=
  DCAG.SheafOfModules.Tensor.ringSheaf A.right

end AlgebraicGeometry.Space.AlgebraSheaf
