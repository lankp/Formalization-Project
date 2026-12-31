/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/SmallEtaleSitePoint.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Mathlib.CategoryTheory.Functor.TypeValuedFlat
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleNeighborhood
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleComparison
public import Preliminaries.SitesAndSheaves.Point.OfPrecoverage
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A geometric point as a point of the small étale site

A geometric point `x` of an algebraic space `F` over `S` defines a point of the small étale site of
`F`.  Its fibre functor sends an étale chart to the set of lifts of `x`.

## Main definitions

* `AlgebraicGeometry.Space.etaleSitePoint`: the point of the small étale site given by `x`.

## Main results

* `AlgebraicGeometry.Space.isCofiltered_smallEtaleNeighborhood`: the small étale neighbourhoods of
  `x` form a cofiltered category.
* `AlgebraicGeometry.Space.geometricFiber_jointly_surjective`: a lift of `x` to an étale chart lifts
  to a member of every covering of the chart.

## References

* [Stacks Project, Tag 04JY](https://stacks.math.columbia.edu/tag/04JY)
* [Stacks Project, Tag 04K0](https://stacks.math.columbia.edu/tag/04K0)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)
  (F : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u)

/-- The small étale neighbourhoods of a geometric point of an algebraic space form a cofiltered
category. -/
@[sga "4 IV 6.8.2" "filteredness clause"]
theorem isCofiltered_smallEtaleNeighborhood (hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) : IsCofiltered (SmallEtaleNeighborhood x) :=
  IsCofiltered.of_exists_of_isCofiltered_of_fullyFaithful
    (EtaleNeighborhood.ofSmallEtale hF x)
    EtaleNeighborhood.exists_smallEtaleNeighborhood_refinement

/-- The category of elements of the functor of lifts of a geometric point of an algebraic space is
cofiltered. -/
theorem isCofiltered_geometricFiber_elements (hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) : IsCofiltered (geometricFiber B S hS F x).Elements :=
  have := isCofiltered_smallEtaleNeighborhood B S hS F hF x
  IsCofiltered.of_equivalence (neighborhoodFiberElementsEquiv B S hS F x)

/-! ### Lifts to coverings -/

/-- A lift of a geometric point to an étale chart lifts to a member of every covering of the chart.
-/
theorem geometricFiber_jointly_surjective
    (x : GeometricPoint B S hS F) {U : SmallEtale B S hS F} (R : Presieve U)
    (hR : R ∈ SmallEtale.precoverage B S hS F U)
    (p : (geometricFiber B S hS F x).obj U) :
    ∃ (V : SmallEtale B S hS F) (f : V ⟶ U) (_ : R f)
      (q : (geometricFiber B S hS F x).obj V),
      (geometricFiber B S hS F x).map f q = p := by
  obtain ⟨E, rfl, hE⟩ := hR
  let T := BigFppfOver.toScheme B S hS
  obtain ⟨i, y, hy⟩ := ((Scheme.presieve₀_mem_precoverage_iff (P := @Etale) _).1 hE.2).1
    (T.map p.1 (default : Spec (.of x.val.carrier)))
  have : IsAlgClosed x.val.carrier := x.property
  have := etale_toScheme_toOver_map B S hS F (E.f i)
  obtain ⟨l, hl, -⟩ := Scheme.exists_fac_of_etale_of_isSepClosed (Ω := x.val.carrier)
    (T.map ((SmallEtale.toOver B S hS F).map (E.f i))) (T.map p.1) y hy
  obtain ⟨q, -, hq⟩ := exists_toScheme_map_eq ((SmallEtale.toOver B S hS F).map (E.f i)) p.1 l hl
  have hchart := congrArg (fun k ↦ k.app (Opposite.op x.val.siteObject) q)
    (CostructuredArrow.w (E.f i).hom)
  exact ⟨E.X i, E.f i, E.presieve₀_f i,
    ⟨q, hchart.symm.trans ((congrArg (U.obj.hom.app _) hq).trans p.2)⟩, Subtype.ext hq⟩

/-- The category of elements of the functor of lifts of a geometric point is initially small in the
universe of the schemes. -/
theorem initiallySmall_geometricFiber_elements (_hF : IsAlgebraicSpace B S hS F)
    (x : GeometricPoint B S hS F) :
    InitiallySmall.{u} (geometricFiber B S hS F x).Elements :=
  initiallySmall_of_essentiallySmall _

/-! ### The point of the site -/

/-- The point of the small étale site of an algebraic space given by a geometric point.  Its fibre
functor sends an étale chart to the set of lifts of the geometric point. -/
@[stacks 04K0 "the point of the site"]
noncomputable def etaleSitePoint (x : GeometricPoint B S hS F)
    (hF : IsAlgebraicSpace B S hS F) : (SmallEtale.topology B S hS F).Point.{u} :=
  have := isCofiltered_geometricFiber_elements B S hS F hF x
  have := initiallySmall_geometricFiber_elements B S hS F hF x
  GrothendieckTopology.Point.ofPrecoverage (geometricFiber B S hS F x)
    (fun R hR p ↦ geometricFiber_jointly_surjective B S hS F x R hR p)

/-- The fibre functor of `etaleSitePoint` is the functor of lifts of the geometric point. -/
@[simp, stacks 04K0 "the fibre functor"]
theorem etaleSitePoint_fiber (x : GeometricPoint B S hS F)
    (hF : IsAlgebraicSpace B S hS F) :
    (etaleSitePoint B S hS F x hF).fiber = geometricFiber B S hS F x := rfl

end AlgebraicGeometry.Space

end
