/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveDegreeDeterminant.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Varieties.CurveDegreeTensor.Cohomological
public import Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerDegreeOne
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.ExteriorPowerRank
public import SchemeTheory.Varieties.EulerCharIso.Basic
public import SchemeTheory.CohomologyOfSchemes.ProperCohomologyFinite.OverFieldProper
public import SchemeTheory.Varieties.CurveEulerBridge.Basic
public import Preliminaries.SheavesOfModules.FiniteLocallyFreeRank.ShortExact
public import SchemeTheory.Varieties.TwistedSheaf.EmptySupport
public import SchemeTheory.Varieties.EulerChar.ProperVanishing
public import Preliminaries.Tags.StacksAttribute

/-!
# The degree of the determinant of a vector bundle on a curve, after [Stacks, Tag 0DJ5]

Let `k` be a field, `X` a proper scheme of dimension at most one over `k` and `ℰ` a finite
locally free `𝒪_X`-module of constant rank `n`. Tag 0DJ5 asserts

`deg(ℰ) = deg(⋀ⁿ ℰ) = deg(det(ℰ))`.

This file holds the inputs: the dévissage form of the first equality, and the second equality
read at the determinant *line bundle*. The tag itself, both equalities in one statement with
`det` the determinant of [Stacks, Tag 0FJN], is
`AlgebraicGeometry.curveDegree_eq_curveDegree_exteriorPower_eq_invertibleCurveDegree_determinant`
of `StacksFrontier.AlgebraicGeometry.Variety.Curve.DegreeExteriorDeterminant`.

## Main results

The elided prefix throughout is `AlgebraicGeometry`.

* `Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower_self`: `⋀ⁿ ℰ` has rank one, so the
  degree of a rank-`n` module and the degree of its top exterior power are both degrees in the
  sense of `AlgebraicGeometry.curveDegree`.
* `Scheme.Modules.exteriorPowerOneIsoSelf`: `⋀¹ ℰ ≅ ℰ` at the scheme-level spelling of the
  exterior power.

## Implementation notes

### The second equality here is the near-definitional reading, said rather than dressed up

The scheme-level determinant *line bundle* of a finite locally free module of constant rank `n`
in this repository is its top exterior power:
`AlgebraicGeometry.Scheme.Modules.isInvertible_exteriorPower_self` of
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/ExteriorPowerRank.lean`, whose
docstring reads
"**The determinant line bundle.** The top exterior power `⋀^r F` ... is invertible". Read that
way, `det(ℰ)` and `⋀ⁿ ℰ` are the same object and the whole content of `deg(⋀ⁿ ℰ) = deg(det(ℰ))`
is the passage from `AlgebraicGeometry.curveDegree` at rank one to
`AlgebraicGeometry.invertibleCurveDegree`, which is
`AlgebraicGeometry.invertibleCurveDegree_eq_curveDegree`. That is what
`curveDegree_exteriorPower_self_eq_invertibleCurveDegree` below states, and it is a one-line
proof. It is a convenience, not a formalization of Tag 0DJ5's second equality, and it carries no
attribute: it assumes an invertibility instance for `⋀ⁿ ℰ` that the source does not assume.

The reading of the second equality that Tag 0DJ5 is registered at takes `det` to be the
annihilator determinant of [Stacks, Tag 0FJN],
`SheafOfModules.TensorExteriorSymmetricAlgebras.determinant` of
`StacksFrontier/Algebra/Category/ModuleCat/Sheaf/ExteriorAlgebraDeterminant.lean` — the direct sum
over all degrees of the annihilators of the degree-one part — which is a different sheaf of
modules, compared with `⋀ⁿ ℰ` by a theorem rather than by unfolding. That comparison,
`SheafOfModules.TensorExteriorSymmetricAlgebras.determinantIsoExteriorPower` of
`library/Preliminaries/ModulesOnSites/Sheaf/ExteriorDeterminantTopPower.lean`, is
[Stacks, Tag 0B37] and is available; it is also what makes the invertibility of `det(ℰ)`
derivable from the rank of `ℰ` alone, so that nothing about `det(ℰ)` has to be assumed. Both
equalities of the tag in one statement, with that determinant, are
`AlgebraicGeometry.curveDegree_eq_curveDegree_exteriorPower_eq_invertibleCurveDegree_determinant`
of `StacksFrontier.AlgebraicGeometry.Variety.Curve.DegreeExteriorDeterminant`, where Tag 0DJ5 is
registered.

### What the first equality carries, and why

Two things, both named in the attribute's clause string. [Stacks, Tag 02O6] over a field is
**not** among them: both degree inputs below need it — additivity along a short exact sequence
is `AlgebraicGeometry.curveDegree_add_of_shortExact_of_isProper` (Tag 0AYS) and additivity in
a tensor product is `AlgebraicGeometry.curveDegree_tensorSheaf_eq_add` (Tag 0AYX) — but each of
those now proves it rather than assuming it, by
`AlgebraicGeometry.forall_finiteDimensional_cohomologyOverField_of_isProper`.

1. `[IsCurve k f]`, a proper *curve*, whereas Tag 0DJ5 is stated for a proper scheme of
   dimension at most one. This is inherited verbatim from Tag 0AYX as formalized in
   `library/SchemeTheory/Varieties/CurveDegreeTensor/Cohomological.lean`, which is the tensor
   input; the reduction from dimension at most one to the curve case is [Stacks, Tag 0AYW],
   whose every form in
   `StacksFrontier/AlgebraicGeometry/ComponentMultiplicity/Devissage.lean` carries the steps of
   that reduction as hypotheses.

2. `ExteriorDevissage`, the dévissage. Its two halves have different status in this library and
   are deliberately packaged together because the induction consumes them together.

   * The short exact sequence with invertible quotient and rank-`(m + 1)` kernel is the step of
     [Stacks, Tag 0AYP], which **is** available:
     `DCAG.Divisors.exists_modification_hasInvertibleFiltration` of
     `library/SchemeTheory/Divisors/Modification/InvertibleFiltration.lean`. It is not
     used directly for three reasons. It produces the filtration only after a *modification*
     `X' ⟶ X` and only on an *integral* `X`, so consuming it needs the degree's invariance under
     a modification ([Stacks, Tag 0AYU], formalized in
     `StacksFrontier/AlgebraicGeometry/CurveDegreeInvariance/Morphism.lean` with its own carried
     hypotheses) and the reduction to the integral components ([Stacks, Tag 0AYW], likewise);
     and `DCAG.WeilCohomology.HasInvertibleFiltration`, the record it produces, does not carry
     the rank of each stage, which the degree needs, and no lemma in this library recovers the
     rank of the kernel of a short exact sequence from the ranks of the other two terms —
     `AlgebraicGeometry.SheafOfModules.rank_add_of_shortExact` only *relates* three ranks all of
     which are already given.
   * The identification
     `⋀^{m+1}(ℱ) ⊗ ℒ ≅ ⋀^{m+2}(ℰ)` is the isomorphism clause of [Stacks, Tag 0B38]. That clause
     **is** in this library: `DCAG.SheafOfModules.TopWedge.isIso_detComparison` of
     `Preliminaries.ModulesOnSites.Sheaf.ExteriorPowerShortExactIso` shows the
     canonical comparison `DCAG.SheafOfModules.TopWedge.detComparison` is an isomorphism in the
     constant-rank form, taking the short exact sequence and the two ranks as its only inputs; the
     general form is in
     `StacksFrontier.Algebra.Category.ModuleCat.Sheaf.ExteriorAnnihilatorShortExactIso`. So this
     half
     of `ExteriorDevissage` is now derivable, and only the short exact sequence of the first half
     is not. (`library/Preliminaries/ModulesOnSites/Sheaf/ExteriorPowerShortExact.lean`'s
     own note that "the assertion that the comparison is
     an **isomorphism** is not proved" describes that file, not the library.)

   So `ExteriorDevissage` is exactly the input the source's proof reads off Tags 0AYP and 0B38,
   and nothing more: it says nothing about degrees, Euler characteristics or the base field.

### Rank one, and rank zero

`curveDegree_exteriorPower_one_eq` is the rank-one case with no dévissage hypothesis at all,
since `⋀¹ ℰ ≅ ℰ`; it is also the base case of the induction. Rank zero is **not** covered: at
rank zero `ℰ` is a zero object and `⋀⁰ ℰ` has rank `binom(0,0) = 1`, so the statement compares
`deg(ℰ) = 0` with `deg(⋀⁰ ℰ)`, and closing it needs `⋀⁰ ℰ ≅ 𝒪_X`, which this library does not
have at scheme level — `SheafOfModules.GradedAlgebra` carries no degree-zero unit isomorphism.
The main theorem is therefore stated at rank `n + 1`.

## References

* [Stacks Project, Tag 0DJ5](https://stacks.math.columbia.edu/tag/0DJ5)
* [Stacks Project, Tag 0AYP](https://stacks.math.columbia.edu/tag/0AYP)
* [Stacks Project, Tag 0AYS](https://stacks.math.columbia.edu/tag/0AYS)
* [Stacks Project, Tag 0AYW](https://stacks.math.columbia.edu/tag/0AYW)
* [Stacks Project, Tag 0AYX](https://stacks.math.columbia.edu/tag/0AYX)
* [Stacks Project, Tag 0B38](https://stacks.math.columbia.edu/tag/0B38)
* [Stacks Project, Tag 0FJN](https://stacks.math.columbia.edu/tag/0FJN)
* [Stacks Project, Tag 02O6](https://stacks.math.columbia.edu/tag/02O6)
-/

@[expose] public noncomputable section

open CategoryTheory

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- **The top exterior power of a module of constant rank `r` has rank one.** Its rank is
`binom(r, r) = 1` by `AlgebraicGeometry.Scheme.Modules.isFiniteLocallyFreeOfRank_exteriorPower`.
This is the instance that makes `AlgebraicGeometry.curveDegree` applicable to `⋀ʳ ℰ`. -/
@[sga "6 X 5.1" "special case"]
theorem isFiniteLocallyFreeOfRank_exteriorPower_self {X : Scheme.{u}} (F : X.Modules) (r : ℕ)
    [SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} F r] :
    SheafOfModules.IsFiniteLocallyFreeOfRank.{u, u, u} (exteriorPower F (r : ℤ)) 1 := by
  simpa only [Nat.choose_self] using isFiniteLocallyFreeOfRank_exteriorPower F r r

/-- **`⋀¹ ℰ ≅ ℰ`** at the scheme-level spelling of the exterior power. This is
`SheafOfModules.TensorExteriorSymmetricAlgebras.exteriorPowerOneIso` for the package
`SheafOfModules.algebras` that `AlgebraicGeometry.Scheme.Modules.exteriorPower` is defined
from. -/
def exteriorPowerOneIsoSelf {X : Scheme.{u}} (F : X.Modules) :
    exteriorPower F (1 : ℤ) ≅ F :=
  (_root_.SheafOfModules.algebras _ F).exteriorPowerOneIso

end AlgebraicGeometry.Scheme.Modules

end
