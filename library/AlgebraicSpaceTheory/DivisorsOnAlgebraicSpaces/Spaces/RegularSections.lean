/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/RegularSections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestriction
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ClosedImmersionQC
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleLocalRingChart
public import Mathlib.RingTheory.Nilpotent.GeometricallyReduced
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.EtaleChartAtPoint
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleMorphisms
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricPoints
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Mathlib.SetTheory.Cardinal.ENat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.GeometricRepresentative
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsRepresented
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SurjectiveOnPoints
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.EtaleSiteOfFppfSite
public import SchemeTheory.Varieties.Geometrically.Reduced
public import Preliminaries.CommutativeAlgebra.Etale.FilteredColimit.Basic
public import Preliminaries.CommutativeAlgebra.Flat.FaithfullyFlat.Descent
public import Preliminaries.CommutativeAlgebra.GeometricallyReduced.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Reduced
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SheafSupport
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleStalkExactness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.FlatnessAndReducedness
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NormalityAndDimension
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.NoetherianCompletions
public import Preliminaries.MoreOnAlgebra.Henselian.PermanenceOfProperties.DepthRegularityAndFibres

/-!
# Regular global functions on an algebraic space

Let `X` be an algebraic space over a scheme `S` and let `f ∈ Γ(X, 𝒪_X)` be a global regular
function.  Following Stacks 0843, `f` is a *regular section* of `𝒪_X` when multiplication by
`f` is a monomorphism `𝒪_X ⟶ 𝒪_X` of `𝒪_X`-modules on the small étale site of `X`.  Stacks
0844 gives three equivalent tests for this: that the image of `f` in every étale local ring
of `X` at a geometric point is a nonzerodivisor, that the restriction of `f` to every affine
étale chart is a nonzerodivisor, and that the restriction of `f` to one surjective étale
scheme chart is a regular section there.

## Main definitions

* `AlgebraicGeometry.Space.chartValue` is the restriction of a global function on `X` to an
  étale chart, as a global regular function on the scheme underlying the chart, and
  `AlgebraicGeometry.Space.chartFunctionSections` reads that restriction as a global section
  of the chart's structure sheaf on its Zariski site.
* `AlgebraicGeometry.Space.chartPoint` is the point of the scheme underlying a small étale
  neighbourhood of a geometric point at which the local ring is taken.

## Implementation notes

`Γ(X, 𝒪_X)` is the type of global sections of the structure sheaf regarded as a sheaf of
modules over itself, a compatible family of regular functions on the étale charts, and
condition (1) is `AlgebraicGeometry.IsRegularSection` of Stacks 0843 applied to it.  The
small étale site need not have a terminal chart, so this limit over all charts is what
global sections on a site means; the sheaf of rings indexing the modules is the one of the
small étale ringed site of Stacks 03AD, so regularity of the canonical section of an
effective Cartier divisor (Stacks 0841) is an instance of the predicate.

Condition (1) reduces to regularity on *every* chart by the sectionwise criterion on an
arbitrary site, `AlgebraicGeometry.isRegularSection_iff_forall_isSMulRegular_obj`; conditions
(3) and (4) then compare that with the Zariski-local criteria of Stacks 01WZ on a chart,
which apply because every Zariski open of an étale chart is itself an étale chart
(`AlgebraicGeometry.Space.openChart`).

Condition (2) passes through Stacks 04KF: the étale local ring at a geometric point is the
strict henselization of the local ring of any small étale neighbourhood at the induced point,
and that henselization is faithfully flat over the local ring, so a germ is a nonzerodivisor
in one exactly when it is in the other.  The germ in condition (2) is taken over an arbitrary
small étale neighbourhood of the geometric point; germs over different neighbourhoods agree
by `etaleLocalRingGerm_chartValue_eq`, so quantifying over them states the source's condition
on `𝒪_{X, x̄}` without first having to exhibit a neighbourhood.

## References

* [Stacks Project, Tag 0844](https://stacks.math.columbia.edu/tag/0844)
* [Stacks Project, Tag 0843](https://stacks.math.columbia.edu/tag/0843)
* [Stacks Project, Tag 01WZ](https://stacks.math.columbia.edu/tag/01WZ)
* [Stacks Project, Tag 04KF](https://stacks.math.columbia.edu/tag/04KF)
* [Stacks Project, Tag 04KG](https://stacks.math.columbia.edu/tag/04KG)
-/

@[expose] public noncomputable section

open CategoryTheory IsLocalRing Opposite

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u) (hX : IsAlgebraicSpace B S hS X)

/-- The point of the scheme underlying a small étale neighbourhood of a geometric point at
which the local ring of the chart is taken: the image of the closed point of the field
spectrum defining the geometric point. -/
abbrev chartPoint {x : GeometricPoint B S hS X} (V : SmallEtaleNeighborhood x) :
    chartScheme V.chart :=
  (chartGeometricPoint V).hom (closedPoint (chartGeometricPoint V).residueField)

include hX in
/-- A geometric point of `X` lifts to every surjective étale scheme chart of `X`, so such a
chart is the chart of a small étale neighbourhood of the point. -/
theorem exists_chartLift_of_isSurjective (C : SmallEtale B S hS X)
    (hC : IsSurjective B S hS C.obj.hom) (x : GeometricPoint B S hS X) :
    ∃ p : x.val.siteObject ⟶ C.obj.left,
      C.obj.hom.app (op x.val.siteObject) p = x.val.value := by
  obtain ⟨t, ht⟩ := hC x.image
  obtain ⟨y, -, hmap⟩ := exists_geometricPoint_lift_of_isEtale B S hS
    (_root_.AlgebraicGeometry.isAlgebraicSpace_yoneda B S hS C.obj.left) hX C.obj.hom
    (isEtale_of_presheaf_etale B S hS C.property) x t ht
  obtain ⟨xv, hxv⟩ := x
  cases hmap
  exact ⟨y.val.value, rfl⟩

end AlgebraicGeometry.Space

end
