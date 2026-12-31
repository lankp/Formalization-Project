/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SigmaPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.AlgebraicGeometry.Limits

/-!
# Points of a coproduct of schemes

## Main results

* `AlgebraicGeometry.exists_sigmaι_eq`: every point of a coproduct of schemes comes from a point of
  a summand.
-/

@[expose] public section

open CategoryTheory Limits

namespace AlgebraicGeometry

universe u

/-- Every point of a coproduct of schemes is the image of a point of one of the summands. -/
theorem exists_sigmaι_eq {ι : Type*} [Small.{u} ι] (g : ι → Scheme.{u})
    (x : ↥(∐ g : Scheme.{u})) :
    ∃ (i : ι) (y : ↥(g i)), (Sigma.ι g i).base y = x :=
  (sigmaOpenCover g).exists_eq x

end AlgebraicGeometry
