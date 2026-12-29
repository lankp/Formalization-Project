/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModulePullbackToSmallZariski.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.BaseRingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Stacks.EssentiallySmallSite
public import Preliminaries.ModulesOnSites.LocallyRingedSites.IsLocallyRingedCriterion
public import Preliminaries.ModulesOnSites.LocallyRingedSites.MorphismsGeneral
public import Preliminaries.ModulesOnSites.RingedToposPullbackEssentiallySmall
public import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
public import Mathlib.CategoryTheory.Limits.EssentiallySmall
public import Mathlib.CategoryTheory.Sites.Equivalence
public import Preliminaries.ModulesOnSites.RingedToposSmallModel
public import Preliminaries.SitesAndSheaves.MorphismOfSites.MorphismDefs
public import Preliminaries.SitesAndSheaves.MorphismOfSitesLimits
public import SchemeTheory.Descent.AssociatedModule.UnitQuasicoherent
public import SchemeTheory.Descent.FpqcHomSheafRefinement
public import Preliminaries.ModulesOnSites.Sheaf.PullbackTensor
public import Preliminaries.ModulesOnSites.RingedToposModulesPullbackToposGeneral
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleMorphismBaseChange
public import SchemeTheory.Descent.AssociatedModule.SmallEtaleRingedSiteHomGeneral
public import SchemeTheory.EtaleCohomology.RecoveringMorphisms.RingedSiteHom
public import SchemeTheory.EtaleCohomology.SmallEtaleRingedSite
public import Mathlib.CategoryTheory.Functor.KanExtension.Adjunction
public import SchemeTheory.TopologiesOnSchemes.BigSites.LeftKanExtensionExactness
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiPrecoverage
public import SchemeTheory.TopologiesOnSchemes.Etale.Precoverage
public import Mathlib.CategoryTheory.Limits.MorphismProperty
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.ProEtaleCohomology.ProEtale.Site.Limits
public import Preliminaries.SetTheory.Cutoff
public import SchemeTheory.TopologiesOnSchemes.BigSites.ZariskiLimits
public import SchemeTheory.TopologiesOnSchemes.ZariskiTopology.Sites
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoi
public import Preliminaries.SitesAndSheaves.Cocontinuous.MorphismsOfTopoi
public import SchemeTheory.Descent.QuasiCoherentModulesAndAffines
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.SiteStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.BigSites.AbelianSheaves
public import SchemeTheory.TopologiesOnSchemes.BigSites.ChangeOfBigSites
public import Preliminaries.CohomologyOnSites.ChangeOfTopology.BigSiteObjectCohomology
public import SchemeTheory.TopologiesOnSchemes.Fppf.FibreProducts
public import Mathlib.CategoryTheory.Sites.Over
public import Mathlib.CategoryTheory.Sites.DenseSubsite.SheafEquiv
public import Preliminaries.ModulesOnSites.Sheaf.RingedToposHom
public import SchemeTheory.Descent.Topologies.BigFppfStructureSheaf
public import Mathlib.AlgebraicGeometry.Pullbacks
public import Mathlib.CategoryTheory.Limits.Constructions.Over.Connected
public import Mathlib.CategoryTheory.Limits.IsConnected
public import SchemeTheory.TopologiesOnSchemes.BigSites.CoveringRefinesSieve
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.CoverPreserving
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSite
public import SchemeTheory.TopologiesOnSchemes.Support.SyntomicSiteRepresentatives
public import SchemeTheory.TopologiesOnSchemes.Syntomic.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Syntomic.StandardRefinement
public import SchemeTheory.TopologiesOnSchemes.SyntomicTopology.Coverings
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismComp
public import Preliminaries.SitesAndSheaves.Topos.ToposMorphismDefs
public import SchemeTheory.TopologiesOnSchemes.AffineRefinement
public import SchemeTheory.TopologiesOnSchemes.Zariski.StandardCovering
public import Mathlib.AlgebraicGeometry.Cover.MorphismProperty
public import Mathlib.AlgebraicGeometry.Cover.QuasiCompact
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyOpen
public import SchemeTheory.TopologiesOnSchemes.Etale.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Etale.SiteAxioms
public import SchemeTheory.TopologiesOnSchemes.Fppf.Equivalence
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteCoverings
public import SchemeTheory.TopologiesOnSchemes.Smooth.BigSiteOver
public import SchemeTheory.TopologiesOnSchemes.Smooth.StandardRefinement
public import Preliminaries.ModulesOnSites.FlatMorphisms.RingedSites
public import Preliminaries.SitesAndSheaves.Topos.MorphismOfTopoiRing
public import Mathlib.CategoryTheory.Comma.Over.Pullback
public import SchemeTheory.Descent.Topologies.SmallEtaleStructureSheaf
public import SchemeTheory.TopologiesOnSchemes.Etale.Limits
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.Comparison
public import Mathlib.CategoryTheory.Functor.Flat
public import SchemeTheory.TopologiesOnSchemes.Etale.SmallToBigTopos
public import SchemeTheory.Descent.QuasiCoherent.TopologyComparison
public import SchemeTheory.MorphismsOfSchemes.Syntomic.BaseChange
public import SchemeTheory.MorphismsOfSchemes.Syntomic.Comp
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.TopologiesOnSchemes.ChangeOfSites.ChosenEtaleSite
public import SchemeTheory.TopologiesOnSchemes.Fppf.ChosenCoverings
public import SchemeTheory.EtaleCohomology.Topologies.Fpqc.FinerTopologies
public import SchemeTheory.EtaleCohomology.Topologies.StandardCoverings
public import Preliminaries.ModulesOnSites.RingedToposHom
public import Preliminaries.ModulesOnSites.RingedToposSiteHomOfRingedSiteGeneral
public import Preliminaries.SitesAndSheaves.MorphismOfSites.TopologicalComparison

/-!
# The associated module commutes with pullback along the `f_sites` landing in `Y_Zar`

Topologies, Section 03FE lists twenty-seven morphisms of sites and Remark 070R makes each of
them a morphism of ringed sites.  Six of the twenty-seven land in the **small Zariski site** of
`Y`: the five

`(Sch/X)_fppf ⟶ Y_Zar`, `(Sch/X)_syntomic ⟶ Y_Zar`, `(Sch/X)_smooth ⟶ Y_Zar`,
`(Sch/X)_étale ⟶ Y_Zar`, `(Sch/X)_Zar ⟶ Y_Zar`,

which are entries (20) to (24) of the list, and the mixed small pair `X_étale ⟶ Y_Zar`, which is
entry (26).  **This file proves Stacks 03FH (2) for those six.**

## What clause (2) says at these entries

Clause (2) of Remark 03FH reads `(f^*𝓕)^a = f_sites^*(𝓕^a)` for an `𝒪_Y`-module `𝓕`.  The
*target* of each of these six `f_sites` is the ringed site `(Y_Zar, 𝒪_Y)` itself, and clause (1)
of the same remark identifies `𝓕 ↦ 𝓕^a` there with the pullback under
`id_{small, Zar, Zar} : (Y_Zar, 𝒪) ⟶ (Y_Zar, 𝒪_Y)`, which is the identity reading.  So `𝓕^a` is
`𝓕` and the clause reads

`(f^*𝓕)^a ≅ f_sites^*𝓕`,

with `(f^*𝓕)^a` the associated module of the *source* site — the big `τ`-site of `X` for entries
(20) to (24), the small étale site of `X` for entry (26).

## `f_sites^*` is the pullback along the single morphism

Section 03FE obtains these six by composing the generators it has already constructed; for
entries (20) to (24) its two factorizations are

`(Sch/X)_τ --id_{τ,Zar}--> X_Zar --f_small,Zar--> Y_Zar` and
`(Sch/X)_τ --f_big--> (Sch/Y)_Zar --π_Y--> Y_Zar`,

which have the same underlying continuous functor, and for entry (26) it is
`X_étale --f_small--> Y_étale --id_{small,étale,Zar}--> Y_Zar`.

In each of the six statements below `f_sites^*` is
`AlgebraicGeometry.RingedSite.HomGeneral.pullbackModulesGeneral` of the **single** morphism of
ringed sites, that is `SheafOfModules.pullback` of its own structure map, characterised as the
left adjoint of the pushforward along its own continuous functor.  It is *not* the composite of
the two factors' pullbacks, and for entries (20) to (24) that distinction is the whole content:
in this development `id_{τ,Zar}^*` **is** `AlgebraicGeometry.BigFppfOver.baseAssociatedModule`
and `f_small,Zar^*` **is** `AlgebraicGeometry.Scheme.Modules.pullback f`, each by `rfl`, so over
the composite the two sides of the clause are the same functor and the statement would assert
nothing.  Over the single morphism it is Modules on Sites, Lemma 03D8 —
`AlgebraicGeometry.RingedSite.HomGeneral.pullbackModulesGeneralCompIso` — which is exactly the
proof Remark 03FH gives for clause (2): "this follows from (1) and the fact that pullbacks are
compatible with compositions of morphisms of ringed sites".

## The hypotheses

There are none beyond the ambient data.  Section 03FE's own condition for entries (20) to (24)
to be on its list is that `τ` be a stronger topology than the Zariski one, and that holds for
every one of the five, so the statement is uniform in `τ : SiteKind`; for entry (26) the étale
topology is likewise always finer than the Zariski one.  Nothing is assumed of `𝓕` — no
quasi-coherence — and nothing of `f` beyond `X` lying in the chosen big site.  For entries (20)
to (24) even `Y` is unconstrained: the target site is the site of opens of the space of `Y` with
`𝒪_Y`, which does not refer to the chosen big site at all.

## Which presentation of `Y_Zar`

Entry (26) is stated at its registered morphism,
`AlgebraicGeometry.smallEtaleToSmallZariskiRingedSiteHom`, whose target already is
`AlgebraicGeometry.Scheme.zariskiRingedSite`, the opens presentation.

Entries (20) to (24) are stated at
`AlgebraicGeometry.BigFppfOver.bigToSmallZariskiOpensRingedSiteHom`, the same composite of the
same two generators built in the opens presentation of both small Zariski sites.  The registered
`AlgebraicGeometry.BigFppfSite.bigToSmallZariskiRingedSiteHom` takes the other presentation on
both sides: its target is `AlgebraicGeometry.smallZariskiRingedSite`, the small Zariski site
presented by the Zariski-local schemes over `Y`, and its source is
`AlgebraicGeometry.BigFppfSite.carriedOverRingedSite`, whose topology is
`AlgebraicGeometry.BigFppfOver.baseOverTopology` for `τ = fppf` on the nose and for the other
four only up to the equalities
`AlgebraicGeometry.BigFppfSite.bigZariskiOver_topology_toBigZariskiSite` and its three siblings.
Clause (2) is a statement about `𝒪_Y`-modules, and `AlgebraicGeometry.Scheme.Modules.pullback`,
`AlgebraicGeometry.BigFppfOver.baseAssociatedModule` and the twenty-one entries already proved
are all stated over the opens presentation, which is why it is the one used here.  The two
presentations of the small Zariski site are compared by Topologies, Lemma 020X, which Stacks
03FG records, and the comparison of their categories of modules is
`AlgebraicGeometry.SmallZariski.associatedModule`.

## Main definitions

* `AlgebraicGeometry.Scheme.Hom.zariskiRingedSiteHom`: `f_small,Zar` of Remark 070R part (2) in
  the opens presentation, `(X_Zar, 𝒪_X) ⟶ (Y_Zar, 𝒪_Y)`.
* `AlgebraicGeometry.SmallEtale.associatedModuleSmallEtaleToSmallZariskiPullbackIso` and
  `.associatedModuleSmallEtaleToSmallZariskiObjPullbackIso`: **Stacks 03FH (2) for entry (26)**,
  as functors and at one module.

## Implementation notes

`AlgebraicGeometry.Scheme.Hom.zariskiRingedSiteHom` is the inverse image of opens together with
`f^♯ : 𝒪_Y ⟶ f_*𝒪_X`.  That the inverse image of opens defines a morphism of sites is
`DCAG.ZariskiSite.isMorphismOfSites_opensMap`, Stacks 00X2, read at the universe of the
structure rings through
`CategoryTheory.Functor.IsMorphismOfSites.toIsMorphismOfSites` — the two sites are genuinely
small there, so the chosen sheaf pullback is itself the left exact left adjoint the unrestricted
condition asks for.  Its structure map is the term
`AlgebraicGeometry.Scheme.Hom.zariskiSharp` of
`library/SchemeTheory/MoreOnMorphisms/SchemeCotangentComplex.lean`, written out rather than imported
so that
this file does not depend on the cotangent-complex development.

The pullback of modules along it is `AlgebraicGeometry.Scheme.Modules.pullback f` by `rfl`: the
structure map read on sheaves of not necessarily commutative rings is
`AlgebraicGeometry.Scheme.Hom.toRingCatSheafHom`, and both functors are
`SheafOfModules.pullback` of it.  This is the identification
`AlgebraicGeometry.SmallZariski.schemeModulesPullback_eq` already records in the other
presentation.

The two clauses then reduce to inputs that are already available: for entries (20) to (24) to
nothing at all beyond Lemma 03D8, both factors of the composite being the two functors the
clause compares, and for entry (26) to Lemma 03D8 together with the clause for `f_small` on the
small étale sites, `AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso`, which is entry
(25).

## What this file does not claim

Nothing here is a statement about the other twenty-one entries of the Section 03FE list.  Those
are `AlgebraicGeometry.BigFppfOver.associatedModuleBasePullbackIso` and
`.associatedModuleBaseMixedPullbackIso` for the fifteen big-to-big entries,
`.associatedModuleSmallEtaleMixedPullbackIso` for entries (16) to (19),
`AlgebraicGeometry.SmallEtale.associatedModuleBaseChangeIso` for entry (25) and
`AlgebraicGeometry.SmallZariski.lcAssociatedModulePullbackIso` for entry (27).

## References

* [Stacks Project, Tag 03FH](https://stacks.math.columbia.edu/tag/03FH)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
* [Stacks Project, Tag 03FE](https://stacks.math.columbia.edu/tag/03FE)
* [Stacks Project, Tag 03FG](https://stacks.math.columbia.edu/tag/03FG)
* [Stacks Project, Tag 03D8](https://stacks.math.columbia.edu/tag/03D8)
* [Stacks Project, Tag 00X2](https://stacks.math.columbia.edu/tag/00X2)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

/-! ### `f_small,Zar` in the opens presentation -/

/-- **`f_small,Zar` of Remark 070R part (2), in the opens presentation of the small Zariski
sites.**  A morphism of schemes `f : X ⟶ Y` as a morphism of ringed sites

```
  (f_small, f_small^♯) : (X_Zar, 𝒪_X) ⟶ (Y_Zar, 𝒪_Y),
```

the underlying morphism of sites being the inverse image of opens `V ↦ f^{-1}(V)` and the
structure map `f^♯ : 𝒪_Y ⟶ f_*𝒪_X` the one of the morphism of schemes.

No `stacks` attribute is attached: 070R part (2) for the small Zariski sites, which is entry
(27) of the Topologies, Section 03FE list, is registered on
`AlgebraicGeometry.smallZariskiRingedSiteHom`, over the presentation of the small Zariski site
by the Zariski-local schemes over the base.  This is the same morphism of ringed sites in the
presentation by the opens of the space, which is where the `𝒪_Y`-modules of Remark 03FH live. -/
public def Scheme.Hom.zariskiRingedSiteHom {X Y : Scheme.{u}} (f : X ⟶ Y) :
    RingedSite.HomGeneral X.zariskiRingedSite Y.zariskiRingedSite where
  u := Opens.map f.base
  isMorphismOfSites := (DCAG.ZariskiSite.isMorphismOfSites_opensMap f.base).toIsMorphismOfSites
  fsharp := ObjectProperty.homMk f.c

/-- The functor of sites underlying `f.zariskiRingedSiteHom` is the inverse image of opens
`Opens.map f.base`. -/
@[simp]
public theorem Scheme.Hom.zariskiRingedSiteHom_u {X Y : Scheme.{u}} (f : X ⟶ Y) :
    f.zariskiRingedSiteHom.u = Opens.map f.base := rfl

end AlgebraicGeometry

end
