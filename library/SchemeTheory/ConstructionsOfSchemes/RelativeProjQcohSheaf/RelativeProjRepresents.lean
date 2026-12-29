/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProjQcohSheaf/RelativeProjRepresents.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv

/-!
# [Stacks, Tag 01NY] and [Stacks, Tag 01NZ] over a general base, unconditionally

Let `S` be a scheme and `𝒜` a quasi-coherent graded `𝒪_S`-algebra (Situation 01NN). This file
records the two tags in full generality, under Situation 01NN alone: an arbitrary relative
homogeneous spectrum of `𝒜` — in particular `Proj_S(𝒜)` of [Stacks, Tag 01NQ] — represents the
functor `F` of the display 01NX, and over a quasi-compact test scheme the morphisms into
`Proj_S(𝒜)` are exactly the graded-twist quotients.

Residue (i) of the source's proof of [Stacks, Tag 01NY] — the descent of [Stacks, Tag 01NU]
along the charts of the base, packaged as
`...RelativeProjQcohSheaf.ProjDegreeRepresentation` — is **constructed**, as
`...RelativeProjQcohSheaf.ProjDegreeRepresentation.ofCharts` of
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.ChartDegreeOpenEquiv`, so the two tags
follow from:
`...RelativeProjQcohSheaf.F.representableByRelativeProj` of
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.DegreeOpenCover` and
`...RelativeProjQcohSheaf.relativeProjRepresentableByFunctor` of
`SchemeTheory.ConstructionsOfSchemes.RelativeProjQcohSheaf.GluedRepresentsFunctor`.

## Main results

* `...RelativeProjQcohSheaf.F.representableByRelativeProjOfCharts`: **[Stacks, Tag 01NY] over a
  general base**, for an arbitrary relative homogeneous spectrum.
* `...RelativeProjQcohSheaf.relativeProjRepresentableByFunctorUnconditional`: **[Stacks, Tag
  01NZ]**, the relative homogeneous spectrum of [Stacks, Tag 01NQ] represents `F`.
* `...RelativeProjQcohSheaf.canonicalTwistQuotientEquivUnconditional`: the universal graded-twist
  quotient on a quasi-compact test scheme.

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

/-- **[Stacks, Tag 01NY] over a general base, unconditionally.** Let `S` be a scheme and `𝒜` a
quasi-coherent graded `𝒪_S`-algebra (Situation 01NN), and let `X` be a relative homogeneous
spectrum of `𝒜` — in particular `Proj_S(𝒜)` of [Stacks, Tag 01NQ]. Then `X` represents the
functor `F` of the display 01NX.

Residue (iii) is `...RelativeProj.RelativeProjData.isOpenCover_degreeOpen` and residue (i) is
`...RelativeProjQcohSheaf.ProjDegreeRepresentation.ofCharts`; nothing is assumed beyond
Situation 01NN. -/
-- Beyond what this declaration proves, recorded here rather than in the attribute:
--   NOT proved here: nothing is said about the morphism to S being the structure morphism of the
--   representation, nor about Tag 01NR's psi being the universal one
--   How it is proved, recorded here rather than in the attribute: this is
--   DegreeOpenCover.F.representableByRelativeProj fed
--   ChartDegreeOpenEquiv.ProjDegreeRepresentation.ofCharts, i.e. residue (iii) of the source proof
--   (RelativeProjData.isOpenCover_degreeOpen and RelativeProjData.degreeOpen_toNat_le_of_dvd, both
--   over an arbitrary base) together with residue (i) over a GENERAL base, the descent of Tag 01NU
--   along the charts. The forward map of that descent is ChartGlue.Fd.existsUnique_hom_degreeOpen,
--   it is a bijection by ChartDegreeOpenEquiv.Fd.homDegreeOpen_injective and
--   Fd.homDegreeOpen_surjective, and its compatibility with the transitions is
--   Fd.degreeOpenEquiv'_scale. The two inputs that complete it are
--   ChartBaseClause.Fd.chartHom_comp_toBase for the base clause of the converse of the chart
--   agreement, and ChartClassScale.Fd.chartClassInv_scale. This supersedes
--   AffineScaleRepresentation.F.representableByRelativeProjOfAffine, which restricted S to be
--   affine.
def F.representableByRelativeProjOfCharts (P : RelativeProjData A) :
    (F.limFunctor (situationAlgebra A)).RepresentableBy P.scheme :=
  F.representableByRelativeProj (ProjDegreeRepresentation.ofCharts A P)

/-- **[Stacks, Tag 01NZ] over a general base, unconditionally.** For a scheme `S` and a
quasi-coherent graded `𝒪_S`-algebra `𝒜` (Situation 01NN) the relative homogeneous spectrum
`Proj_S(𝒜)` of [Stacks, Tag 01NQ] represents the functor `F` of the display 01NX.

This is `...RelativeProjQcohSheaf.relativeProjRepresentableByFunctor` with its hypothesis
`hrep` — which is exactly [Stacks, Tag 01NY] — discharged by
`F.representableByRelativeProjOfCharts`. -/
-- Beyond what this declaration proves, recorded here rather than in the attribute:
--   NOT proved here, and not a consequence: that the universal quadruple's psi is the psi of Tag
--   01NR or
--   that its L is O(d) that comparison is discussed in RelativeProjQcohSheaf.Theta and this
--   repository
--   does not have it
--   How it is proved, recorded here rather than in the attribute: it is
--   GluedRepresentsFunctor.relativeProjRepresentableByFunctor, whose input hrep is exactly Tag 01NY
--   and is supplied by F.representableByRelativeProjOfCharts of this file. It supersedes
--   AffineScaleRepresentation.relativeProjRepresentableByFunctorOfAffine, which restricted S to be
--   affine.
def relativeProjRepresentableByFunctor :
    (F.limFunctor (situationAlgebra A)).RepresentableBy (relativeProj A).scheme :=
  relativeProjRepresentableByFunctorOfRepresentableBy A (relativeProj A)
    (F.representableByRelativeProjOfCharts A (relativeProj A))

end DCAG.AlgebraicGeometry.RelativeProjQcohSheaf

end
