/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/EnoughGeometricPoints.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings.
-/
module

public import Mathlib.CategoryTheory.Sites.Point.Conservative
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import SchemeTheory.TopologiesOnSchemes.Etale.BoundedCovering
import SchemeTheory.TopologiesOnSchemes.SmallEtaleEssentiallySmall

/-!
# The small étale site has enough points

## Main definitions

* `AlgebraicGeometry.geometricSitePoints`: the points of the small étale site of a scheme that its
  geometric points define.

## Main results

* `AlgebraicGeometry.isConservativeFamilyOfPoints_geometricSitePoints`: this family is conservative.

## References

* [Stacks Project, Tag 040R](https://stacks.math.columbia.edu/tag/040R)
* [Stacks Project, Tag 00YK](https://stacks.math.columbia.edu/tag/00YK)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry

/-- The geometric point of `S` at a point `x`, with an algebraic closure of the residue field at `x`
as its field. -/
noncomputable def GeometricPoint.ofPoint (S : Scheme.{u}) (x : S) : GeometricPoint S where
  residueField := AlgebraicClosure (S.residueField x)
  hom := (Scheme.SpecToEquivOfField (AlgebraicClosure (S.residueField x)) S).symm
    ⟨x, CommRingCat.ofHom (algebraMap (S.residueField x) (AlgebraicClosure (S.residueField x)))⟩

/-- The geometric point `GeometricPoint.ofPoint S x` lies over `x`. -/
@[simp]
theorem GeometricPoint.ofPoint_liesOver (S : Scheme.{u}) (x : S) :
    (GeometricPoint.ofPoint S x).LiesOver x := by
  dsimp [GeometricPoint.ofPoint, GeometricPoint.LiesOver, Scheme.SpecToEquivOfField]
  apply Scheme.fromSpecResidueField_apply

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- Presheaves of sets on the small étale site have a sheafification. -/
noncomputable instance hasSheafify_smallEtaleTopology_type :
    HasSheafify (SmallEtale.topology B S hS) (Type u) :=
  hasSheafifyEssentiallySmallSite _ _

/-- The points of the small étale site of `S` that the geometric points of `S` define. -/
noncomputable def geometricSitePoints :
    ObjectProperty (GrothendieckTopology.Point.{u} (SmallEtale.topology B S hS)) :=
  ObjectProperty.ofObj fun x : S ↦ geometricPointSitePoint B S hS (.ofPoint S x)

/-- The family `geometricSitePoints` is small. -/
instance small_geometricSitePoints :
    ObjectProperty.Small.{u} (geometricSitePoints B S hS) :=
  inferInstanceAs (ObjectProperty.Small.{u} (ObjectProperty.ofObj _))

/-- The geometric points of `S` form a conservative family of points of the small étale site. -/
theorem isConservativeFamilyOfPoints_geometricSitePoints :
    (geometricSitePoints B S hS).IsConservativeFamilyOfPoints := by
  refine .mk' fun {X} R hR ↦ SmallEtale.mem_topology_of_jointlySurjective fun t ↦ ?_
  set s : GeometricPoint S := .ofPoint S ((B.inclusion.map X.obj.hom) t) with hs
  obtain ⟨l, hl, hlt⟩ := Scheme.exists_fac_of_etale_of_isSepClosed
    (B.inclusion.map X.obj.hom) s.hom t
    (by rw [hs]; exact (GeometricPoint.ofPoint_liesOver ..).symm)
  obtain ⟨Y, g, hg, y, hy⟩ := hR
    ⟨geometricPointSitePoint B S hS s, ObjectProperty.ofObj_apply _ _⟩ ⟨l, hl⟩
  refine ⟨Y, g, hg, y.1 default, ?_⟩
  have hfac : y.1 ≫ (SmallEtale.toScheme B S hS).map g = l := congrArg Subtype.val hy
  exact (congrArg (fun k : _ ⟶ (SmallEtale.toScheme B S hS).obj X ↦ k default) hfac).trans hlt

/-- The small étale site has enough points. -/
instance topology_hasEnoughPoints :
    GrothendieckTopology.HasEnoughPoints.{u} (SmallEtale.topology B S hS) where
  exists_objectProperty :=
    ⟨geometricSitePoints B S hS, small_geometricSitePoints B S hS,
      isConservativeFamilyOfPoints_geometricSitePoints B S hS⟩

end AlgebraicGeometry
