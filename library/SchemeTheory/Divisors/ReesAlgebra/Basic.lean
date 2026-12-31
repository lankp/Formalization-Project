/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebra/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.Divisors.ReesAlgebraSheaf

/-!
# The Rees algebra of an ideal sheaf

The Rees algebra `⊕_{n ≥ 0} Iⁿ` of a quasi-coherent ideal sheaf `I` as a graded sheaf of algebras
with its description on affine opens, chosen from an existence statement. What is stated on it uses
this description only, not the construction.

## Main definitions

* `AlgebraicGeometry.ReesAlgebraData`: a graded algebra over the structure sheaf whose degree-`n`
  piece is affine-locally `Iⁿ`
* `AlgebraicGeometry.reesAlgebraData`: the Rees algebra sheaf `⊕ₙ Iⁿ` with its description on affine
  opens
-/

@[expose] public section

namespace AlgebraicGeometry

universe u

/-- A graded algebra over the structure sheaf whose degree-`n` piece is affine-locally `Iⁿ`. -/
public abbrev ReesAlgebraData {X : Scheme.{u}} (I : X.IdealSheafData) :=
  DCAG.Blowup.ReesAlgebraData I

/-- The Rees algebra sheaf `⊕ₙ Iⁿ` with its description on affine opens. -/
public noncomputable def reesAlgebraData {X : Scheme.{u}} (I : X.IdealSheafData) :
    ReesAlgebraData I := Classical.choice (DCAG.Blowup.exists_reesAlgebraData I)

end AlgebraicGeometry

end
