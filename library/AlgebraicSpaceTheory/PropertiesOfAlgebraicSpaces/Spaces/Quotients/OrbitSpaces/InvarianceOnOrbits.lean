/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Quotients/OrbitSpaces/InvarianceOnOrbits.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import Mathlib.RingTheory.Algebraic.Cardinality
public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.DecentAlgebraicSpaces.Spaces.FibreDegreeStratification
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.Flat
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Mod
public import Mathlib.CategoryTheory.Monoidal.Cartesian.FunctorCategory
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Over
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.FibreProduct
public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Limits
public import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.RelationsOverSpace
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.PointsAndCoverings.GeometricPoints
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Topologies.Fpqc.SheafCondition

/-!
# Set-theoretic invariance is constancy on orbits

Fix a scheme `S` in a big fppf site `B` and a presheaf `Z` on the big fppf site of `S`, and
let `j : R ⟶ U ×_Z U` be a pre-relation. A morphism `φ : U ⟶ X` to an algebraic space is
set-theoretically invariant under `j` — it identifies the two endpoints of every arrow of
`j` between points over an algebraically closed field — exactly when, over every
algebraically closed field over the base, the induced map on points is constant on the
orbits of `j`.

The two conditions differ only in that an orbit is cut out by chains of arrows which are
allowed to appear after an extension of the field. Invariance is applied over an algebraic
closure of that extension, which is again a field of the site, and the resulting equality of
sections descends to the original field because the spectrum of a field extension is a
one-element fpqc covering and an algebraic space is separated for every fpqc covering.

## Implementation notes

The codomain `X` carries `AlgebraicGeometry.IsAlgebraicSpace`, as in the source, where every
object in sight is an algebraic space over the base. It is used exactly once, through
`AlgebraicGeometry.IsAlgebraicSpace.isSeparatedFor_fpqc`: an equality of sections of `X` over
an algebraic closure of an extension field has to be brought back to the original field, and
a field extension is not an fppf covering, only an fpqc one. The base `Z` and the two
objects `R`, `U` of `CategoryTheory.Over Z` stay arbitrary presheaves, matching
`AlgebraicGeometry.Space.IsSetTheoreticallyInvariant` and
`AlgebraicGeometry.Space.PreRelation.orbit`.

The algebraically closed extension of a field-valued point is its algebraic closure; the
spectrum of an algebraic extension stays inside the size cutoff of the site, so the
resulting point is again a field-valued point, and a geometric point because the closure is
algebraically closed.

## References

* [Stacks Project, Tag 048W](https://stacks.math.columbia.edu/tag/048W)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u

namespace AlgebraicGeometry.Space

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}
  {Z : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u} {R U : Over Z}
  {X : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}

/-! ### The algebraic closure of a field-valued point -/

/-- The spectrum of an algebraic closure of the field of a field-valued point is again an
object of the site: an algebraic extension does not increase cardinality past the cutoff. -/
theorem contains_spec_algClosure (q : FieldValuedPoint B S hS Z) :
    B.Contains (Spec (.of (AlgebraicClosure q.carrier))) :=
  Scheme.size_Spec_lt_of_mk_le_max B.aleph0_lt_cutoff B.cutoff_isStrongPrelimit q.contained
    (by
      calc Cardinal.mk (AlgebraicClosure q.carrier)
          ≤ max (Cardinal.mk q.carrier) Cardinal.aleph0 :=
            Algebra.IsAlgebraic.cardinalMk_le_max q.carrier (AlgebraicClosure q.carrier)
        _ = max Cardinal.aleph0 (Cardinal.mk q.carrier) := max_comm _ _)

end AlgebraicGeometry.Space

end
