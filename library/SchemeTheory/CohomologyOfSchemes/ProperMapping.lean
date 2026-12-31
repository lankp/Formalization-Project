/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ProperMapping.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.Basic
public import SchemeTheory.CohomologyOfSchemes.Coherence
public import Preliminaries.ModulesOnSites.Sheaf.CoherenceClosure

/-!
# Finite direct sums of coherent modules on a scheme

## Main results

* `DCAG.AlgebraicGeometry.ProperMapping.isCoherent_sigma_modules`: a finite direct sum of coherent
  modules on a scheme is coherent.

## References

* [Stacks Project, Tag 01BY](https://stacks.math.columbia.edu/tag/01BY)
-/

@[expose] public section

open CategoryTheory Limits SheafOfModules TopologicalSpace
open AlgebraicGeometry

universe u

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.AlgebraicGeometry.ProperMapping

section Modules

variable {X : Scheme.{u}}

/-- **A finite direct sum of coherent modules on a scheme is coherent.** -/
theorem isCoherent_sigma_modules {J : Type*} [Finite J] (M : J → X.Modules)
    (hM : ∀ j, _root_.SheafOfModules.IsCoherent (M j)) :
    _root_.SheafOfModules.IsCoherent (∐ M) :=
  DCAG.SheafOfModules.isCoherent_sigma M hM

end Modules

end DCAG.AlgebraicGeometry.ProperMapping

end
