/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Modules/OnSpaceMonoidalScheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.ModulesOnSites.Sheaf.OnSpaceMonoidal

/-!
# The tensor product of modules on a scheme

## Main definitions

* `AlgebraicGeometry.onSpaceModulesMonoidal`: `DCAG.SheafOfModules.OnSpace.monoidal` for `X.Modules`

## Implementation notes

`X.Modules` is a definition, which instance search does not unfold.  The structure is not a global
instance, since `DCAG.SheafInternalHom.schemeMonoidalCategory` and
`DCAG.SheafOfModules.sheafTensorMonoidal` are others on the same category.

## References

* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry

/-- The monoidal structure on the modules on a scheme given by the sheafified tensor product, with
the structure sheaf as unit ([Stacks, Tag 01CA]). -/
@[instance_reducible, sga "4 IV 12.7" "special case"]
def onSpaceModulesMonoidal (X : Scheme.{u}) : MonoidalCategory X.Modules :=
  DCAG.SheafOfModules.OnSpace.monoidal X.toRingedSpace

end AlgebraicGeometry
