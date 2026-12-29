/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/IdealAnnihilatorSubsheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.Tags.StacksAttribute
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.CategoryTheory.Adjunction.Limits
public import Mathlib.CategoryTheory.Limits.Preserves.Shapes.BinaryProducts
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposModules
public import Preliminaries.ModulesOnSites.Sheaf.ToposModuleAdjointPullPush
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.ToposThickening.RestrictScalarsEssentialImage
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.Basic
public import Preliminaries.ModulesOnSites.Sheaf.RingedPoint
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposLowerShriekUnit
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import Preliminaries.ModulesOnSites.Colimits
public import Mathlib.CategoryTheory.Limits.Types.Coequalizers
public import Mathlib.CategoryTheory.Limits.Elements
public import Mathlib.CategoryTheory.Sites.Point.Skyscraper
public import Preliminaries.SitesAndSheaves.Density
public import Mathlib.CategoryTheory.Sites.Point.Basic
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Limits
public import Mathlib.CategoryTheory.Abelian.Exact
public import Mathlib.CategoryTheory.Limits.ExactFunctor
public import Mathlib.CategoryTheory.Limits.Preserves.FunctorCategory
public import Mathlib.CategoryTheory.Sites.EpiMono
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Mathlib.CategoryTheory.Adjunction.Comma

/-!
# Sections of a module annihilated by an ideal sheaf on an algebraic space

Let `F` be an algebraic space, `I ⊆ 𝒪_F` a sheaf of ideals and `G` an `𝒪_F`-module on the
small étale site of `F`.  The sections of `G` that `I` annihilates form a submodule sheaf of
`G`: over an étale chart `W` it consists of those `s ∈ G(W)` such that every section of `I`
over every chart `W' → W` kills the restriction of `s` to `W'`.  This is the subsheaf whose
quasi-coherence is the subject of [Stacks, Tag 0856].

## Main definitions

* `AlgebraicGeometry.Space.annihilatorSubmodule` is that submodule sheaf of `G`.  It is the
  object named by [Stacks, Tag 0857], the *subsheaf of sections annihilated by `I`*.

## Implementation notes

An ideal sheaf is a submodule sheaf of the structure sheaf viewed as a module over itself,
which is the vocabulary `AlgebraicGeometry.Space.definingIdealSheaf` already uses; no
quasi-coherence or finiteness of `I` is needed for anything in this file.

The subsheaf is the general-site construction
`DCAG.SheafOfModules.annihilatorSubmodule` read on the small étale ringed site of `F`, so
its sheaf condition is not re-derived here.  That construction asks for commutativity of the
coefficient ring sheaf as a hypothesis, because sheaves of modules are indexed by a sheaf of
possibly non-commutative rings; on a ringed site the hypothesis is
`AlgebraicGeometry.RingedSite.mul_comm_ringSheaf`, commutativity being transported from the
`CommRingCat`-valued structure sheaf.  The module sections live in the universe of the
schemes, which is the universe the general construction forces them to share with the
coefficient rings.

## References

* [Stacks Project, Tag 0856](https://stacks.math.columbia.edu/tag/0856)
* [Stacks Project, Tag 0857](https://stacks.math.columbia.edu/tag/0857)
-/

@[expose] public section

open CategoryTheory Opposite

universe u v w

namespace AlgebraicGeometry

/-- The sections of the structure sheaf of a ringed site commute, in the shape the
general-site annihilator construction takes as a hypothesis.  Sheaves of modules are indexed
by a `RingCat`-valued sheaf, where commutativity is not an instance; it is transported here
from the `CommRingCat`-valued structure sheaf of the ringed site. -/
theorem RingedSite.mul_comm_ringSheaf (X : RingedSite.{u, v, w}) (U : (X.C)ᵒᵖ)
    (a b : ((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).obj.obj U) : a * b = b * a := by
  let _ : CommRing (((DCAG.SheafOfModules.Tensor.ringSheaf X.O)).obj.obj U) :=
    inferInstanceAs (CommRing (X.O.obj.obj U))
  exact mul_comm a b

end AlgebraicGeometry

end
