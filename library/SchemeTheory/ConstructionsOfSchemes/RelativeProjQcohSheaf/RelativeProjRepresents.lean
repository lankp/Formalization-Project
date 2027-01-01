/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RelativeProjRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv

/-!
# The relative `Proj` represents the functor of quadruples

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`. The relative `Proj` of `𝒜` represents
the functor `F` of classes of quadruples.

## Main definitions

* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.F.representableByRelativeProjOfCharts`: the
  statement for a scheme with the charts of the relative `Proj`.
* `DCAG.AlgebraicGeometry.RelativeProjQcohSheaf.relativeProjRepresentableByFunctor`: the statement
  for the relative `Proj` constructed by glueing.

## References

* [Stacks Project, Tag 01NY](https://stacks.math.columbia.edu/tag/01NY)
* [Stacks Project, Tag 01NZ](https://stacks.math.columbia.edu/tag/01NZ)
* [Stacks Project, Tag 01NQ](https://stacks.math.columbia.edu/tag/01NQ)
* [Stacks Project, Tag 01NU](https://stacks.math.columbia.edu/tag/01NU)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
open AlgebraicGeometry DCAG.RingedSpace
open DCAG.AlgebraicGeometry.RelativeProj
open DCAG.AlgebraicGeometry.RelativeProjBridge

universe u

namespace DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

variable {S : Scheme.{u}} (A : SheafGradedAlgebra S)

/-- Let `X` be a scheme over `S` with the charts of the relative `Proj` of `𝒜`. Then `X` represents
the functor `F` of classes of quadruples. -/
@[stacks 01NY "for a scheme with the charts of the relative Proj"]
def F.representableByRelativeProjOfCharts (P : RelativeProjData A) :
    (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme :=
  F.representableByRelativeProj (ProjDegreeRepresentation.ofCharts A P)

/-- The relative `Proj` of a quasi-coherent graded algebra `𝒜` represents the functor `F` of classes
of quadruples. -/
@[stacks 01NZ]
def relativeProjRepresentableByFunctor :
    (F.limFunctor (situationAlgebra A)).RepresentableBy (relativeProj A).scheme :=
  relativeProjRepresentableByFunctorOfRepresentableBy A (relativeProj A)
    (F.representableByRelativeProjOfCharts A (relativeProj A))

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
