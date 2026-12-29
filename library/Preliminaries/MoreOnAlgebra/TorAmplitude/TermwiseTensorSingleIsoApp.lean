/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/TermwiseTensorSingleIsoApp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
import all Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# The components of the termwise tensor comparison

`DCAG.TorAmplitude.termwiseTensorSingleIso` identifies termwise tensoring by a module `M`
with the total tensor product with `M` placed in degree `0`.  Its component at a complex is the
inclusion `DCAG.TorAmplitude.tensorSingleInclusion` of the summands of bidegree `(n, 0)`.

## Main results

* `DCAG.TorAmplitude.termwiseTensorSingleIso_hom_app`: the component at a complex `K` is
  `DCAG.TorAmplitude.tensorSingleInclusion M K`.
-/

open CategoryTheory CategoryTheory.Limits CategoryTheory.Functor
  CategoryTheory.MonoidalCategory HomologicalComplex

namespace DCAG.TorAmplitude

universe u

variable {R : Type u} [CommRing R]

/-- The component of `termwiseTensorSingleIso` at a complex is the inclusion of the summands of
bidegree `(n, 0)`. -/
public theorem termwiseTensorSingleIso_hom_app (M : ModuleCat.{u} R)
    (K : CochainComplex (ModuleCat.{u} R) ℤ) :
    (termwiseTensorSingleIso M).hom.app K = tensorSingleInclusion M K := by
  rfl

end DCAG.TorAmplitude
