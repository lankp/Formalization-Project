/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EtaleCohomology/StalkIsomorphismCriterion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Category.Ring.Limits
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
public import SchemeTheory.EtaleMorphismsOfSchemes.Morphisms.DescentFullyFaithful
public import SchemeTheory.EtaleCohomology.Etale.SupportSections
public import SchemeTheory.EtaleMorphismsOfSchemes.UnramifiedTopological.Sections
public import SchemeTheory.EtaleCohomology.ClosedImmersionsPushforward.LiftingMorphisms
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import Mathlib.AlgebraicGeometry.IdealSheaf.Basic
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.AlgebraicGeometry.PullbackCarrier
public import Mathlib.Topology.LocallyClosed
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallEtaleBaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.Algebra.Category.Grp.Colimits
public import Mathlib.Algebra.DirectSum.Basic
public import Mathlib.AlgebraicGeometry.AlgClosed.Basic
public import Mathlib.CategoryTheory.Filtered.FinallySmall
public import SchemeTheory.EtaleCohomology.EnoughGeometricPoints
public import SchemeTheory.EtaleCohomology.PullbackStalk.SitePoint
public import Mathlib.CategoryTheory.Action.Continuous
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.EtaleCohomology.GeometricPointFiber
public import SchemeTheory.TopologiesOnSchemes.Etale.Sites
public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.CategoryTheory.Action.Concrete
public import Mathlib.FieldTheory.Galois.Infinite
public import Mathlib.FieldTheory.Galois.Profinite
public import SchemeTheory.EtaleCohomology.Morphisms.Etale.OverField
public import Mathlib.FieldTheory.KrullTopology
public import Mathlib.CategoryTheory.Adjunction.Unique
public import Mathlib.CategoryTheory.Elements
public import Mathlib.CategoryTheory.Limits.Types.Colimits
public import SchemeTheory.TopologiesOnSchemes.Etale.JointlySurjectiveSieves
public import Mathlib.Algebra.Category.Grp.FilteredColimits
public import Mathlib.CategoryTheory.Sites.LocallyBijective
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Stalks at geometric points detect isomorphisms of abelian étale sheaves

Let `B` be a big étale site containing a scheme `X`. A morphism of abelian sheaves on the small
étale site of `X` whose induced map on the stalk at every geometric point of `X` is an
isomorphism is itself an isomorphism.

The proof does not go through a conservative family of abstract points of the site. It shows
directly that such a morphism is locally surjective and locally injective, and the covering
sieves witnessing this are produced from the criterion that a sieve of the small étale site
whose members are jointly surjective on points is covering. The link between a point of the
underlying scheme and a geometric point is `AlgebraicGeometry.GeometricPoint.ofPoint`: the
algebraic closure of the residue field there gives a geometric point lying over it, and a lift of
that geometric point to the object we started from. Germs of sections at that lift then move the
hypothesis about stalks to a statement about sections over an étale neighbourhood.

## Implementation notes

The stalk at a geometric point is the fibre of `AlgebraicGeometry.geometricPointSitePoint`, so
Mathlib's germ calculus for a point of a site applies to it verbatim; that is the content of
`AlgebraicGeometry.etaleStalk_eq_presheafFiber`, and the functor
`AlgebraicGeometry.etaleStalkPresheafFunctor` used to state the hypotheses is that fibre functor
on the nose. The geometric point attached to a point of an étale object lives over the base
through the structure morphism of that object, which is why the hypothesis quantifies over
geometric points of `X` and not of the object.

The coefficient universe `v` is a universe of its own, independent of the universe `u` of
schemes: Mathlib's germ calculus takes the universe of the carriers of the coefficient category
independently of the universe of the points of the site, so all that is asked of `v` is
`UnivLE.{u, v}`, which is what makes the colimits defining the stalks exist. The two universes
therefore need not agree, and the germ calculus is used at a coefficient category which is not
concrete over the universe of the points. That is the reason this is proved from local
bijectivity rather than from `ObjectProperty.IsConservativeFamilyOfPoints`, whose conclusion is
available only when the two universes agree.

## References

* [Stacks Project, Tag 03PU](https://stacks.math.columbia.edu/tag/03PU)
* [Stacks Project, Tag 040R](https://stacks.math.columbia.edu/tag/040R)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

universe u v

namespace AlgebraicGeometry

variable (B : BigEtaleSite.{u}) (X : Scheme.{u}) (hX : B.Contains X)

variable {F G : Sheaf (SmallEtale.topology B X hX) AddCommGrpCat.{v}}

private instance [UnivLE.{u, v}] :
    PreservesFilteredColimitsOfSize.{u, u} (forget AddCommGrpCat.{v}) :=
  preservesFilteredColimitsOfSize_of_univLE.{v, v, u, u} (forget AddCommGrpCat.{v})

end AlgebraicGeometry

end
