/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesAlgebraTotalModule.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.UngradedRealizationModule
public import SchemeTheory.Divisors.ReesAlgebraModule
public import SchemeTheory.ConstructionsOfSchemes.Constructions.GradedAlgebraToAlgebraSheaf
public import Preliminaries.Tags.StacksAttribute

/-!
# The total module of the Rees graded module of an ideal sheaf

Let `X` be a scheme, `ℐ ⊆ 𝒪_X` an ideal sheaf and `ℱ` an `𝒪_X`-module. The Rees algebra
`𝓑 = ⨁ₙ ℐⁿ` (`DCAG.Blowup.reesGradedAlgebra`) is graded-commutative, so the graded `𝓑`-module
`⨁ₙ ℐⁿℱ` (`DCAG.Blowup.reesGradedModule`) has a total module, a sheaf of modules over the
ungraded sheaf of rings `⨁ₙ ℐⁿ`.

## Main definitions

* `DCAG.Blowup.isCommutative_reesGradedAlgebra`: the Rees algebra of an ideal sheaf is
  graded-commutative.
* `DCAG.Blowup.reesAlgebraSheaf`: the Rees algebra as a sheaf of commutative algebras over
  `𝒪_X`, whose sheaf of rings is `DCAG.Blowup.reesUngradedSheaf`
  (`DCAG.Blowup.ringSheaf_reesAlgebraSheaf`).

## References

* [Stacks Project, Section 17.21](https://stacks.math.columbia.edu/tag/01CF)
* [Stacks Project, Tag 0897](https://stacks.math.columbia.edu/tag/0897)
* [Stacks Project, Tag 02O8](https://stacks.math.columbia.edu/tag/02O8)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace

universe u

namespace DCAG.Blowup

variable {X : Scheme.{u}} (I : X.IdealSheafData)

/-- The Rees algebra `⨁ₙ ℐⁿ` of an ideal sheaf is graded-commutative. -/
instance isCommutative_reesGradedAlgebra :
    (reesGradedAlgebra I).IsCommutative :=
  ⟨fun i j U x y => reesMultiplication_comm I i j U x y⟩

/-- The Rees algebra of an ideal sheaf, as a sheaf of commutative algebras over `𝒪_X`. -/
@[sga "2 XII 4.2" "partial"]
noncomputable abbrev reesAlgebraSheaf : DCAG.RelativeSpec.AlgebraSheaf X :=
  DCAG.RelativeSpec.gradedAlgebraSheaf X (reesGradedAlgebra I)
    (fun i j W a b => reesMultiplication_comm I i j W a b)

end DCAG.Blowup

end
