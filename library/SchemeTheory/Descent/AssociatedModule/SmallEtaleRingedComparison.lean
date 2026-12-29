/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/SmallEtaleRingedComparison.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.SmallEtaleEssSurjReduction
public import SchemeTheory.EtaleMorphismsOfSchemes.SmallEtalePostcompose
public import SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence

/-!
# The small étale localization as an equivalence of ringed sites

`AlgebraicGeometry.SmallEtale.localizationEquivalence` identifies the small étale site of the
scheme `Y` of an object `U` of the small étale site of `S` with the localization `S_étale/U`.
That statement is about *sites* only: it carries a comparison of topologies
(`AlgebraicGeometry.SmallEtale.localizationEquivalence_topology`) and of the functors to the big
étale site (`AlgebraicGeometry.SmallEtale.localizationEquivalence_restriction`), and no
structure-sheaf or module content whatsoever.

**This file upgrades it to an equivalence of ringed sites and then to an equivalence of the
categories of sheaves of modules.**  The structure sheaves match *on the nose*:
`AlgebraicGeometry.SmallEtale.reindexRing_localizationEquivalence` is a `rfl`, because both
structure sheaves send an object to the global functions on its underlying scheme and
post-composition with the structure morphism of `U` does not change that scheme.  With the two
ringed sites so identified, the generic transport machinery of
`SchemeTheory.TopologiesOnSchemes.QuasicoherentSiteEquivalence` applies: global
presentations and quasi-coherence travel in both directions, and a module on `S_étale` may be
read as a module on `Y_étale`.

That crossover is what the globalization step
`AlgebraicGeometry.SmallEtale.EssImageAssociatedModuleGlue` was missing.  The step as stated in
`library/SchemeTheory/Descent/AssociatedModule/SmallEtaleEssSurjReduction.lean:132`
hypothesises *global presentations* of `𝒢|_{S_étale/X_i}`, which stays inside the slice; the
source's proof instead wants, on each member, a quasi-coherent module `𝓕_i` on the *scheme*
`X_i` with `(𝓕_i)^a ≅ 𝒢|_{(X_i)_étale}`.  Passing from the first to the second is exactly the
crossover, and it is discharged here, unconditionally.  The residue that remains is therefore
`AlgebraicGeometry.SmallEtale.EssImageAssociatedModuleQcohGlue`, which mentions no presentation
of any kind.

The whole file is the small étale counterpart of
`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/MemberLocalStep.lean`, which does the
same for the big fppf site; the names mirror the ones there.  What is étale-specific is the
equivalence of sites itself: on the big site it is Mathlib's
`CategoryTheory.Over.iteratedSliceEquiv`, whereas here it is
`AlgebraicGeometry.SmallEtale.localizationEquivalence`, whose inverse exists because a scheme
étale over `S` with a morphism to `U` is étale over `U`.

## Main definitions

* `AlgebraicGeometry.SmallEtale.objScheme` and `AlgebraicGeometry.SmallEtale.contains_objScheme`:
  the scheme underlying an object of the small étale site of `S`, and its membership in the site.
* `AlgebraicGeometry.SmallEtale.objRestrictFunctor` and
  `AlgebraicGeometry.SmallEtale.objRestrictEquivalence`: reindexing along the localization
  equivalence, as a functor and as an **equivalence of the categories of sheaves of modules**
  `Mod(S_étale/U, 𝒪) ≌ Mod(Y_étale, 𝒪)`.
* `AlgebraicGeometry.SmallEtale.objRestrict`: **the crossover** — restriction of a module on
  `S_étale` to the small étale site of the scheme of `U`.

## Main results

* `AlgebraicGeometry.SmallEtale.isDenseSubsite_localizationEquivalence_inverse`: the two
  topologies correspond under the localization equivalence.

## Implementation notes

Nothing here carries a `stacks` attribute.  Every statement that would be a clause of Stacks
03DX is still conditional on the residue, and a hypothesis is part of a citation; the
unconditional statements below — the ringed comparison, the transport of presentations and
quasi-coherence, the local step — are inputs to that clause rather than the clause itself, and
the clause of Stacks 04M0/04M1 they resemble is about algebraic spaces, not about an object of
the small étale site of a scheme.

`AlgebraicGeometry.SmallEtale.isDenseSubsite_localizationEquivalence_inverse` is obtained from
`AlgebraicGeometry.SmallEtale.localizationEquivalence_topology` and Mathlib's instance
`CategoryTheory.Equivalence.instIsDenseSubsiteFunctorInducedTopology` read at the symmetric
equivalence, not from cover preservation: the two cover-preservation lemmas inside
`library/SchemeTheory/EtaleMorphismsOfSchemes/SmallEtalePostcompose.lean` are `private`, and the
public
topology comparison is all that is needed.

`AlgebraicGeometry.SmallEtale.objRestrict` is spelled with
`SheafOfModules.pushforward (𝟙 (DCAG.SheafOfModules.reindexRing …))` rather than through
`AlgebraicGeometry.SmallEtale.objRestrictEquivalence`, even though the two are the same functor
(`AlgebraicGeometry.SmallEtale.objRestrictEquivalence_functor`): that is the exact shape in
which `DCAG.SheafOfModules.hasGlobalPresentation_reindex` and
`DCAG.SheafOfModules.isQuasicoherentOnSite_reindex_iff` state their conclusions, so the
transports need no bridging isomorphism.

The index type of the covering family is `Type (u + 1)`, the universe of the objects of the
small étale site, matching
`AlgebraicGeometry.SmallEtale.EssImageAssociatedModuleGlue`.

## What this does not give

It does **not** discharge the residue.  What is left is the part of the source's proof that is
not local: turning the canonical isomorphisms of `𝒢` over the fibre products `X_i ×_S X_j` into
a descent datum on the `𝓕_i` by full faithfulness of `𝓕 ↦ 𝓕^a`, gluing that datum by the
effectivity of descent for quasi-coherent modules (Stacks 023T, proved unconditionally as
`AlgebraicGeometry.QuasicoherentDescentData.isEffective_fpqcPrecoverage`), and assembling the
local isomorphisms by the sheaf property of `SheafHom` (Stacks 03EM).

The missing input for the first of those is a comparison of the associated-module functor with
base change along a morphism of the small étale site — Stacks 03DV at an arbitrary morphism.
The library has it only for an *open* of `S`,
`AlgebraicGeometry.SmallEtale.associatedModuleOverObjIso`
(`library/SchemeTheory/Descent/AssociatedModule/SmallEtaleOpenCoverQuasicoherence.lean`
`:261`), and even there the target is the slice ringed site rather than the small étale site of
the open subscheme.  Without that comparison the transition isomorphisms of the descent datum
cannot be written down, which is the same obstruction the big fppf site meets in
`AlgebraicGeometry.BigFppfOver.AssociatedModuleGlueDescentDatum`
(`StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/QcohGlueAssembly.lean`).

## References

* [Stacks Project, Tag 03DX](https://stacks.math.columbia.edu/tag/03DX)
* [Stacks Project, Tag 03DV](https://stacks.math.columbia.edu/tag/03DV)
* [Stacks Project, Tag 03DM](https://stacks.math.columbia.edu/tag/03DM)
* [Stacks Project, Tag 03DN](https://stacks.math.columbia.edu/tag/03DN)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03EM](https://stacks.math.columbia.edu/tag/03EM)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.SmallEtale

variable (B : BigEtaleSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The scheme underlying an object of the small étale site of `S`. -/
abbrev objScheme (U : SmallEtale B S hS) : Scheme.{u} := U.obj.left.obj

/-- The scheme underlying an object of the small étale site of `S` is one of the site, so it has
a small étale site of its own. -/
theorem contains_objScheme (U : SmallEtale B S hS) : B.Contains (objScheme B S hS U) :=
  U.obj.left.property

section Object

variable (U : SmallEtale B S hS)

/-! ### The localization equivalence as an equivalence of ringed sites -/

/-- **The two topologies correspond under the localization equivalence.**  A sieve of the
localization of the small étale site of `S` at `U` is covering exactly when its image in the
small étale site of the scheme of `U` is.

This is `AlgebraicGeometry.SmallEtale.localizationEquivalence_topology` repackaged: the
comparison functor is cover dense, being an equivalence, so the topology it induces from the
slice topology makes it a dense subsite inclusion, and that induced topology *is* the small
étale topology of the scheme of `U`. -/
instance isDenseSubsite_localizationEquivalence_inverse :
    (localizationEquivalence B S hS U).inverse.IsDenseSubsite
      ((topology B S hS).over U)
      (topology B (objScheme B S hS U) (contains_objScheme B S hS U)) := by
  rw [← localizationEquivalence_topology B S hS U]
  exact inferInstanceAs ((localizationEquivalence B S hS U).symm.functor.IsDenseSubsite _
    ((localizationEquivalence B S hS U).symm.inverse.inducedTopology _))

/-! ### The crossover on sheaves of modules -/

/-- Reindexing a module on the localization of the small étale site of `S` at `U` along
`AlgebraicGeometry.SmallEtale.localizationEquivalence` — a module on the small étale site of the
scheme of `U`, over its own structure sheaf by
`AlgebraicGeometry.SmallEtale.reindexRing_localizationEquivalence`. -/
noncomputable abbrev objRestrictFunctor :
    SheafOfModules.{u} ((structureSheaf B S hS).over U) ⥤
      SheafOfModules.{u} (structureSheaf B (objScheme B S hS U) (contains_objScheme B S hS U)) :=
  SheafOfModules.pushforward.{u}
    (𝟙 (DCAG.SheafOfModules.reindexRing
      (topology B (objScheme B S hS U) (contains_objScheme B S hS U))
      (localizationEquivalence B S hS U) ((structureSheaf B S hS).over U)))

/-- **The localization equivalence of the small étale site, on sheaves of modules.**  The
modules on the localization of `S_étale` at `U` are the modules on the small étale site of the
scheme of `U`, the two ringed sites being the same by
`AlgebraicGeometry.SmallEtale.reindexRing_localizationEquivalence`. -/
noncomputable def objRestrictEquivalence :
    SheafOfModules.{u} ((structureSheaf B S hS).over U) ≌
      SheafOfModules.{u} (structureSheaf B (objScheme B S hS U) (contains_objScheme B S hS U)) :=
  DCAG.SheafOfModules.reindexEquivalence (localizationEquivalence B S hS U)
    ((structureSheaf B S hS).over U)

/-- **The crossover `𝒢 ↦ 𝒢|_{Y_étale}`.**  Restrict a module on `S_étale` to the localization at
`U` and read the result on the small étale site of the scheme `Y` of `U`, which is the same
ringed site.

This is the identification the source's proof of Stacks 03DX (2) uses when it passes from
`𝒢|_{S_étale/X_i}` to `𝒢|_{(X_i)_étale}`; before this file the library had no such functor for
the small étale site, only `AlgebraicGeometry.BigFppfOver.objRestrict` for the big fppf site. -/
noncomputable abbrev objRestrict :
    SheafOfModules.{u} (structureSheaf B S hS) ⥤
      SheafOfModules.{u} (structureSheaf B (objScheme B S hS U) (contains_objScheme B S hS U)) :=
  SheafOfModules.overFunctor.{u} (structureSheaf B S hS) U ⋙ objRestrictFunctor B S hS U

end Object

end AlgebraicGeometry.SmallEtale

end
