/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraTotalModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationModule
import Preliminaries.Tags.EgaSgaAttribute
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import SchemeTheory.Divisors.ReesAlgebraSheaf

/-!
# The Rees algebra as a sheaf of commutative algebras

Let `ℐ` be an ideal sheaf on a scheme `X`. The Rees algebra `⨁ₙ ℐⁿ` is commutative, so it is a sheaf
of commutative algebras over `𝒪_X`.

## Main definitions

* `DCAG.Blowup.reesAlgebraSheaf`

## References

* [Stacks Project, Tag 01CF](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
* [Stacks Project, Tag 02O8](https://stacks.math.columbia.edu/tag/02O8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The Rees algebra of an ideal sheaf is commutative as a graded algebra. -/
instance isCommutative_reesGradedAlgebra :
    (reesGradedAlgebra I).IsCommutative :=
  ⟨fun i j U x y ↦ reesMultiplication_comm I i j U x y⟩

/-- The Rees algebra `⨁ₙ ℐⁿ` as a sheaf of commutative algebras over `𝒪_X`. -/
@[sga "2 XII 4.2" "partial"]
noncomputable abbrev reesAlgebraSheaf : DCAG.RelativeSpec.AlgebraSheaf X :=
  DCAG.RelativeSpec.gradedAlgebraSheaf X (reesGradedAlgebra I)
    (fun i j W a b ↦ reesMultiplication_comm I i j W a b)

end DCAG.Blowup

end
