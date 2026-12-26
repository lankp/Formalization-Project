/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf

/-!
# Global sections of modules on a scheme

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.globalSections`: global sections of $\mathcal{O}_X$-modules,
  as $\Gamma(X, \mathcal{O}_X)$-modules.

## Tags

scheme, sheaf of modules, global sections
-/

@[expose] public section

open CategoryTheory Opposite

universe u

namespace AlgebraicGeometry

/-- Global sections of $\mathcal{O}_X$-modules on a scheme $X$, as modules over
$\Gamma(X, \mathcal{O}_X)$.  It is an abbreviation of `SheafOfModules.evaluation`, read on
`X.Modules`, so that the instances of `SheafOfModules.evaluation` apply. -/
noncomputable abbrev Scheme.Modules.globalSections (X : Scheme.{u}) :
    X.Modules ⥤ ModuleCat.{u} Γ(X, ⊤) :=
  SheafOfModules.evaluation X.ringCatSheaf (op ⊤)

end AlgebraicGeometry
