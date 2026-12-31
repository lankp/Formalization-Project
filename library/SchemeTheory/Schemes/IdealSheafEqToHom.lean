/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/IdealSheafEqToHom.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# The closed immersions of equal ideal sheaves
-/

@[expose] public section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- For equal ideal sheaves the identification of the closed subschemes commutes with the closed
immersions. -/
@[reassoc]
theorem eqToHom_subscheme_comp_subschemeι {X : Scheme.{u}} (I J : X.IdealSheafData) (h : I = J) :
    eqToHom (congrArg Scheme.IdealSheafData.subscheme h) ≫ J.subschemeι = I.subschemeι := by
  cases h; simp

end AlgebraicGeometry
