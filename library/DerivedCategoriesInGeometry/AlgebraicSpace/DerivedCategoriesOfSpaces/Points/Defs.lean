/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.MoreOnMorphisms.LocalCompleteIntersection.Syntomic
public import Preliminaries.MoreOnAlgebra.TorAmplitude.Local
public import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
public import Preliminaries.MoreOnAlgebra.BaseChange
public import Preliminaries.DividedPowerAlgebra.TateResolution.TwistedDerivation
public import Preliminaries.DividedPowerAlgebra.TateResolution.TorComputation
public import Preliminaries.DividedPowerAlgebra.TateResolution.ResolutionOfAnyAlgebra
public import Preliminaries.DividedPowerAlgebra.LocalCompleteIntersection.Basic
public import Preliminaries.DividedPowerAlgebra.CompleteIntersection.RegularSequenceQuotient
public import Preliminaries.CommutativeAlgebra.CompleteIntersection.FieldGlobalToRingMap
public import AlgebraicSpaceTheory.CohomologyOfAlgebraicSpaces.Spaces.SmallEtaleCohomology
public import SchemeTheory.Varieties.Geometrically.Reduced
public import SchemeTheory.Divisors.Meromorphic.RegularSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.ChartZariskiStalkOrdinary
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartRestrictionSections
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ChartStalkTensorIsomorphism
public import Preliminaries.CommutativeAlgebra.Ideal.WeaklyAssociatedPrime.FlatTensorProduct
public import SchemeTheory.MoreOnFlatness.EtaleLocalization.EtalePullback
public import AlgebraicSpaceTheory.AlgebraicSpaces.Defs
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RepresentedZariskiRestriction
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.DerivedCategory.Defs
public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional
public import Preliminaries.Tags.Attribute

/-!
# The degrees of a complex at a point of an algebraic space: definitions

Let $X$ be an algebraic space, $K$ an object of $D(\mathcal{O}_X)$ and $x \in |X|$.  This file
defines the set of degrees in which the cohomology of $K$ does not vanish at $x$, its supremum, and
the stalks of the cohomology sheaves on a scheme, which compute the set on an étale germ.  The API
is in
`AlgebraicSpace/DerivedCategoriesOfSpaces/Points/PointwiseSup.lean`.

## Main definitions

* `DCAG.AlgebraicSpace.cohomologyStalk`: the stalk $\mathcal{H}^i(E)_u$ of a cohomology
  sheaf of an object of $D(\mathcal{O}_U)$ at a point $u$ of the scheme $U$.
* `DCAG.AlgebraicSpace.cohomologyDegrees`: the degrees $i$ with
  $x \in \operatorname{Supp}\mathcal{H}^i(K)$.
* `DCAG.AlgebraicSpace.supAt`: the pointwise supremum $\operatorname{sup}_x(K)$.

## Implementation notes

The import of
`AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.PseudoCoherentCohomologyUnconditional`
provides the abelian structure `AlgebraicGeometry.Space.modules_abelian` on the modules, with which
the cohomology sheaves are formed here and in the files that use these definitions.

## References

* [Lan26k] P. Lank, *Krull dimension is a Fourier–Mukai invariant*, 3.5 and 3.6.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

universe u

namespace DCAG.AlgebraicSpace

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {X : AlgebraicSpaces B S hS}

/-- The degrees `i` for which the point `x` lies in the support of the cohomology sheaf
$\mathcal{H}^i(K)$.  For `K` with quasi-coherent cohomology they are the degrees of nonzero
cohomology of the stalk of `K` on any étale germ at `x` (`mem_cohomologyDegrees_iff`). -/
def cohomologyDegrees (K : D B S hS X) (x : Pts X) : Set ℤ :=
  {i | x ∈ supportOfSheaf B S hS X.1 ((SheafOfModules.toSheaf
    (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS X.1 X.2).O)).obj
      ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS X.1 X.2) i).obj K))}

/-- **Definition 3.6** (`def:pointwise_sup`).  The pointwise supremum
$\operatorname{sup}_x(K)$ of `K` at `x`: the largest degree `i` with
$x \in \operatorname{Supp}\mathcal{H}^i(K)$, for `x` in the support of a bounded above `K`
(`isGreatest_supAt`).

Source statement: Let $X$ be a locally Noetherian quasi-separated algebraic space. Choose $K\in
D^-_{\operatorname{coh}}(X)$ and $x\in|X|$. By Lemma 3.5 applied to the identity of $X$, the set
$\{i\in\mathbb{Z}:\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u\neq 0\}$, does not depend on the choice of
étale germ $a\colon(U,u)\to(X,x)$. The support $\operatorname{Supp}(K)$ consists of the points for
which this set is nonempty (which agrees with that of [the section on supports]). If
$x\in\operatorname{Supp}(K)$, then the set of integers of nonvanishing of cohomology is bounded
above. Define
$\operatorname{sup}_x(K):=\max\{i\in\mathbb{Z}:\mathcal{H}^i(\mathbf{L}a^{\ast}K)_u\neq0\}$. We call
$\operatorname{sup}_x(K)$ the pointwise supremum of $K$ at $x$.

The set is `cohomologyDegrees`, which every étale germ computes (`mem_cohomologyDegrees_iff`); it is
nonempty exactly on the support (`mem_supp_iff_nonempty_cohomologyDegrees`) and bounded above
(`le_of_mem_cohomologyDegrees`). -/
@[paper Lan26k "def:pointwise_sup"]
def supAt (K : D B S hS X) (x : Pts X) : ℤ :=
  sSup (cohomologyDegrees K x)

/-- The stalk $\mathcal{H}^i(E)_u$ at a point `u` of the scheme `U` of a cohomology sheaf of an
object `E` of $D(\mathcal{O}_U)$, the sheaf being restricted to the Zariski site of `U`. -/
def cohomologyStalk {U : BigFppfOver B S hS} (E : D B S hS (yonedaSpace B S hS U)) (i : ℤ)
    (u : (BigFppfOver.toScheme B S hS).obj U) : Ab.{u} :=
  TopCat.Presheaf.stalk (representedZariskiRestriction B S hS U (yonedaSpace B S hS U).2
    ((DerivedCategory.homologyFunctor (Space.Modules.{u, u} B S hS (yonedaSpace B S hS U).1
      (yonedaSpace B S hS U).2) i).obj E)).val.presheaf u

end DCAG.AlgebraicSpace
