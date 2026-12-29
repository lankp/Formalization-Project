/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/BlowupAffineChartReesUnconditional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Size.BlowupContains

/-!
# The blowup of an algebraic space over an affine étale chart, without side conditions

Let `S` be a scheme, let `X` be an algebraic space over `S`, let `Z ⊆ X` be a closed subspace
with quasi-coherent sheaf of ideals `ℐ`, and let `b : X' ⟶ X` be the blowup of `X` in `Z`.
**Stacks 085R** says that for an affine scheme `U = Spec A` étale over `X`, with `I ⊆ A` the
ideal corresponding to `ℐ|_U`, the fibre product `U ×_X X'` is canonically isomorphic over `U`
to `Proj(⨁_{d ≥ 0} Iᵈ)`, and is covered by the affine opens `Spec A[I/a]`, `a ∈ I`.

`AlgebraicSpaceTheory.DivisorsOnAlgebraicSpaces.Spaces.BlowupAffineChartRees` proves both clauses
with the three
set-theoretic conditions that the construction of Stacks 085Q carries as hypotheses: that the
relative `Proj`s of the Rees algebras on the presenting scheme, on the relation scheme and on the
scheme of composable pairs of the chart's own presentation belong to the big fppf site. This
file proves those three conditions for an arbitrary étale presentation, and so states both
clauses of Stacks 085R at the source's hypotheses alone.

## Main results

* `AlgebraicGeometry.Space.contains_relativeProj_reesChartSituation`,
  `AlgebraicGeometry.Space.contains_relativeProj_reesRelationSituation` and
  `AlgebraicGeometry.Space.contains_relativeProj_reesDoubleSituation`: the three size conditions.
* `AlgebraicGeometry.Space.exists_iso_proj_reesGrading_affineChart_unconditional`: **Stacks
  085R, the canonical isomorphism**.

## Implementation notes

For the self-presentation of a chart all three bases are objects of the site already, and
`DCAG.Blowup.size_relativeProj_reesSituation_le` — the bound special to the Rees algebra,
whose every graded piece is a submodule of the structure sheaf — says each relative `Proj` is no
larger than its base. So `AlgebraicGeometry.BigFppfSite.contains_relativeProj_reesSituation`
discharges each one outright. The bound is false for a general graded algebra, so this route is
specific to the blowup. Neither statement carries a `HasSheafify` instance: sheafification of
`Type`-valued presheaves for a Grothendieck topology is unconditional.

## References

* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
* [Stacks Project, Tag 085R](https://stacks.math.columbia.edu/tag/085R)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The three relative Projs are objects of the site -/

/-- **`P_U` is an object of the site.**  The relative `Proj` of the Rees algebra of a
quasi-coherent sheaf of ideals on the presenting scheme `U` of an étale presentation is no
larger than `U` itself (`DCAG.Blowup.size_relativeProj_reesSituation_le`, the bound special to
the Rees algebra), and `U`, being an object of the big fppf site over `S`, already satisfies the
site's size cutoff.  So the size side condition of the construction of Stacks 085Q holds with no
hypothesis at all. -/
theorem contains_relativeProj_reesChartSituation {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property) :
    B.Contains (reesChartSituation N hN P).relativeProj :=
  B.contains_relativeProj_reesSituation P.U.left.property (reesChartIdeal N hN P)

/-- **`P_R` is an object of the site.**  As
`AlgebraicGeometry.Space.contains_relativeProj_reesChartSituation`, for the relation scheme `R`
of the presentation in place of the presenting scheme. -/
theorem contains_relativeProj_reesRelationSituation {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property) :
    B.Contains (reesRelationSituation N hN P).relativeProj :=
  B.contains_relativeProj_reesSituation P.R.left.property (reesRelationIdeal N hN P)

/-- **`P_{R ×_U R}` is an object of the site.**  As
`AlgebraicGeometry.Space.contains_relativeProj_reesChartSituation`, for the scheme of composable
pairs of the presentation in place of the presenting scheme. -/
theorem contains_relativeProj_reesDoubleSituation {X : AlgebraicSpaces B S hS}
    (N : (SheafOfModules.unit (structureRingSheaf B S hS X)).Submodule)
    (hN : IsCartesianOnAffineCharts N.toSheafOfModules)
    (P : Presentation B S hS X.obj X.property) :
    B.Contains (reesDoubleSituation N hN P).relativeProj :=
  B.contains_relativeProj_reesSituation (presentationDouble P).left.property
    (reesDoubleIdeal N hN P)

end AlgebraicGeometry.Space

end
