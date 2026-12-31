/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/TorAmplitude/TermwiseTensorSingleIsoApp.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison
import all Preliminaries.MoreOnAlgebra.TorAmplitude.Comparison

/-!
# The components of the termwise tensor comparison

The isomorphism of `K ⊗ M` with `Tot(K ⊗ M[0])` is, in degree `n`, the inclusion of the summand of
bidegree `(n, 0)`.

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
