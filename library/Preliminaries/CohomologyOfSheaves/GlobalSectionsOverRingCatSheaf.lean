/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GlobalSectionsOverRingCatSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Preliminaries.DerivedCategories.DerivedGlobalSections

/-!
# Global sections of sheaves of modules over a base ring

The category `X.Modules` of modules on a scheme is by definition `SheafOfModules X.ringCatSheaf`,
but instance search does not identify the two.  This module states the functor
`AlgebraicGeometry.globalSectionsOver` on the second one.

## Main definitions

* `AlgebraicGeometry.secsOver`: the functor $F \mapsto \Gamma(X, F)$ with values in $A$-modules, for
  a scheme $X$ over $\operatorname{Spec} A$. -/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open CategoryTheory

universe u

variable {A : Type u} [CommRing A] {X : Scheme.{u}} (f : X ⟶ Spec (.of A))

/-- The functor of global sections with values in $A$-modules, for a scheme $X$ over
$\operatorname{Spec} A$, on the category `SheafOfModules X.ringCatSheaf`. -/
def secsOver : SheafOfModules.{u} X.ringCatSheaf ⥤ ModuleCat.{u} A := globalSectionsOver f

/-- The functor of global sections with values in $A$-modules is additive. -/
instance secsOver_additive : (secsOver f).Additive :=
  inferInstanceAs ((globalSectionsOver f).Additive)

end AlgebraicGeometry

end
