/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/GradedAlgebraOpenSubspace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GradedSitePushforwardEquivalence
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.QuasicoherentAlgebras

/-!
# The graded algebra of a slice site, read on the open subspace

Let `X` be a ringed space and `U` an open of it. A sheaf of graded algebras on the **slice
site** `(Opens X).over U` and one on the **open subspace** `X|_U`, whose site is `Opens ↥U`,
live on two different presentations of the same ringed topos. This file identifies them, by
`DCAG.SheafOfModules.openSubspaceEquiv` — Mathlib's
`TopologicalSpace.Opens.sheafOfModulesEquivOver`, read through
`DCAG.SheafOfModules.openSubspace_eq_restrict`, so that the target really is Mathlib's
`X.restrict U.isOpenEmbedding` and not a second notion of open subspace.

The identification is the degreewise one and nothing more: the forward functor of
`openSubspaceEquiv` is the pushforward along the site functor
`DCAG.SheafOfModules.openSubspaceSiteFunctor` with the identity structure map
(`DCAG.SheafOfModules.openSubspaceEquiv_functor`), so
`SheafOfModules.GradedAlgebra.pushforward` at that structure map *is* the transport, with
every comparison below `rfl`.

## Main definitions

* `DCAG.SheafOfModules.openSubspaceGradedAlgebra`: **a sheaf of graded algebras on the slice
  site over `U`, read as one on the open subspace `U`.**

## Main results

* `DCAG.SheafOfModules.openSubspaceGradedAlgebra_piece`: its degree-`n` piece is the image of
  the degree-`n` piece under `DCAG.SheafOfModules.openSubspaceEquiv`.

## Implementation notes

**The lift of `TopologicalSpace.Opens.overEquivalence` to sheaves of modules is available.** It is
`TopologicalSpace.Opens.sheafOfModulesEquivOver`, in Mathlib, recorded here as
`DCAG.SheafOfModules.openSubspaceEquiv` and used by the main tree in `ExteriorPowerFiniteType`,
`ExteriorPowerShortExact` and `QuasicoherentAlgebras` itself.

**What the identification carries, and what it took.** Invertibility of a morphism present on
both sides transports in both directions with nothing but the pushforward being an equivalence,
hence reflecting isomorphisms: that is `isIso_openSubspaceUnitalHom_app_iff`, and invertibility
is what the gluing primitive
`SheafOfModules.GradedAlgebra.UnitalHom.isIso_app_of_coversTop` consumes.

`SheafOfModules.GradedAlgebra.IsExteriorAlgebra` is a universal property, quantifying over all
sheaves of graded algebras on its site, so it does *not* transport on the strength of the
pushforward being a functor — the implementation notes of
`library/Preliminaries/ModulesOnSites/Sheaf/GradedSitePushforward.lean` say so, and a note
here previously left it at that. It does nonetheless cross this identification, in the direction
a local-to-global argument uses, and what that took is
`SheafOfModules.GradedAlgebra.IsExteriorAlgebra.of_sitePushforward` of
`library/Preliminaries/ModulesOnSites/Sheaf/GradedSitePushforwardEquivalence.lean`: the test
algebra of the property being proved travels *forwards* along the pushforward, so only fullness
and faithfulness of `SheafOfModules.GradedAlgebra.UnitalHom.sitePushforward` are needed, and
not — as one might expect, and as the earlier note suggested — essential surjectivity on graded
algebras. All three hypotheses are discharged here by the equivalence:
`full_pushforward_openSubspaceStructureMap`,
`faithful_pushforward_openSubspaceStructureMap`, and essential surjectivity of
`DCAG.SheafOfModules.openSubspaceSiteFunctor`, which is the inverse of an equivalence of
categories.

The direction *into* the open subspace is a different statement and is not proved here: it
would need a sheaf of graded algebras on the slice site to be produced from one on the open
subspace, which is essential surjectivity on graded algebras. The gluing does not use it.

**Which graded algebra is transported** is a separate question from the transport, and is
settled in
`library/Preliminaries/CohomologyOfSheaves/InternalHom/HomComplexAlgebraOpenSubspace.lean`: for
the graded algebra of the cohomology sheaves of an internal Hom complex, the transport off the
slice site is the same algebra formed on `X.restrict V`, by
`DCAG.SheafOfModules.openSubspaceHomologyGradedAlgebraOfSpaceHom`. That needs the nested
slice equivalence applied to internal Homs and is not an instance of anything here.

**Universes.** Everything is the single universe `u` that `RingedSpace.{u, u}` and the slice
site force, as in
`library/Preliminaries/SheavesOfModules/Category/ModuleCat/Sheaf/QuasicoherentAlgebras.lean`.

## References

* [Stacks Project, Tag 0FQW](https://stacks.math.columbia.edu/tag/0FQW)
* [Stacks Project, Tag 0FR9](https://stacks.math.columbia.edu/tag/0FR9)
-/

@[expose] public noncomputable section

open CategoryTheory Opposite TopologicalSpace AlgebraicGeometry RingedSpaceModuleAdjunction

universe u

namespace DCAG.SheafOfModules

variable {X : RingedSpace.{u, u}} (U : Opens X.carrier)

/-- The structure map of `DCAG.SheafOfModules.openSubspaceEquiv`: the identity, the
pushforward of the slice structure sheaf along the site functor being the structure sheaf of the
open subspace by definition. -/
abbrev openSubspaceStructureMap :
    structureSheafRing (openSubspace U) ⟶
      ((openSubspaceSiteFunctor U).sheafPushforwardContinuous RingCat.{u}
        (Opens.grothendieckTopology ↥U)
        ((Opens.grothendieckTopology X.carrier).over U)).obj ((structureSheafRing X).over U) :=
  𝟙 _

/-- **A sheaf of graded algebras on the slice site over `U`, read on the open subspace `U`.**
Its pieces are the images of the pieces under `DCAG.SheafOfModules.openSubspaceEquiv`, and its
multiplication and unit are those of `A` read at the opens of `X` contained in `U`. -/
def openSubspaceGradedAlgebra
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u} ((structureSheafRing X).over U)) :
    _root_.SheafOfModules.GradedAlgebra.{u, u} (structureSheafRing (openSubspace U)) :=
  _root_.SheafOfModules.GradedAlgebra.pushforward (openSubspaceStructureMap U) A

/-- **The degree-`n` piece of the transported algebra is the transport of the degree-`n`
piece**, along `DCAG.SheafOfModules.openSubspaceEquiv`. -/
@[simp]
theorem openSubspaceGradedAlgebra_piece
    (A : _root_.SheafOfModules.GradedAlgebra.{u, u} ((structureSheafRing X).over U)) (n : ℤ) :
    (openSubspaceGradedAlgebra U A).piece n = (openSubspaceEquiv U).functor.obj (A.piece n) :=
  rfl

/-- The transport reflects isomorphisms, being the forward functor of an equivalence. -/
instance reflectsIsomorphisms_pushforward_openSubspaceStructureMap :
    (_root_.SheafOfModules.pushforward.{u} (openSubspaceStructureMap U)).ReflectsIsomorphisms :=
  inferInstanceAs ((openSubspaceEquiv U).functor).ReflectsIsomorphisms

/-- The transport is full, being the forward functor of an equivalence. -/
instance full_pushforward_openSubspaceStructureMap :
    (_root_.SheafOfModules.pushforward.{u} (openSubspaceStructureMap U)).Full :=
  inferInstanceAs ((openSubspaceEquiv U).functor).Full

/-- The transport is faithful, being the forward functor of an equivalence. -/
instance faithful_pushforward_openSubspaceStructureMap :
    (_root_.SheafOfModules.pushforward.{u} (openSubspaceStructureMap U)).Faithful :=
  inferInstanceAs ((openSubspaceEquiv U).functor).Faithful

end DCAG.SheafOfModules

end
