/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.DoubleDegrees.Defs
public import Preliminaries.ModulesOnSites.Sheaf.SymmetricAlgebraConstruction.Scheme

/-!
# The symmetric algebra of a module with the module in degree two: definitions

For a module $E$ on a scheme $X$, the graded algebra $\operatorname{Sym}(E)$ with $E$ in degree two
is `(Scheme.Modules.symmetricAlgebra X E).doubleDegrees`: AxiomMath's symmetric algebra
([Stacks, Tag 01CG]), with its degrees doubled (`SheafOfModules.GradedAlgebra.doubleDegrees`).

## Main definitions

* `AlgebraicGeometry.symmetricAlgebraGenTwo`: the inclusion of $E$ as the piece of degree two.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01CG.
-/

@[expose] public section

open CategoryTheory

universe u

noncomputable section

namespace AlgebraicGeometry

variable {X : Scheme.{u}} (E : SheafOfModules.{u} X.ringCatSheaf)

/-- The inclusion of $E$ as the piece of degree two of $\operatorname{Sym}(E)$ with $E$ in degree
two. -/
def symmetricAlgebraGenTwo : E ⟶ (Scheme.Modules.symmetricAlgebra X E).doubleDegrees.piece 2 :=
  Scheme.Modules.symmetricAlgebraGen X E ≫
    ((Scheme.Modules.symmetricAlgebra X E).doubleDegreesPieceIso 1 2 rfl).inv

end AlgebraicGeometry
