/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Descent/AssociatedModule/BaseRingedSite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Descent.AssociatedModule.Functor
public import SchemeTheory.MorphismsOfSchemes.Syntomic.OpenImmersion
public import SchemeTheory.Descent.BigFppfStructureSheaf
public import Preliminaries.Stacks.FiberedCategory.Inertia
public import Preliminaries.SitesAndSheaves.Gerbe.Equivalence
public import Preliminaries.SitesAndSheaves.InheritedTopology.Functoriality
public import Preliminaries.Categories.FiberedInGroupoidsEquiv
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.ModulesOnSites.RingedSite
public import Preliminaries.ModulesOnSites.RingedToposHom

/-!
# The associated-module functor of each of the five big sites of a scheme

`AlgebraicGeometry.BigFppfOver.associatedModule` is the pullback of sheaves of modules along
the morphism of ringed sites `((Sch/S)_fppf, 𝒪) → (S_Zar, 𝒪_S)`.  Nothing in that morphism is
fppf-specific: over an open `U` the comparison of structure sheaves is the identification of
`Γ(𝒪_S, U)` with the global functions of the open subscheme `U`, and the structure sheaf of
each of the five big sites over `S` has the *same* underlying presheaf
(`AlgebraicGeometry.FibredSite.baseRingStructureSheaf_obj` is `rfl`).  What has to be supplied
for a coarser topology is the *continuity* of the inclusion of the small Zariski site, and
continuity gets harder as the target topology gets coarser: a sieve covering for `τ` is
covering for fppf, not conversely.

This module supplies it for all five `τ : SiteKind` at once.  An open covering of an open of
`S` consists of open immersions, and an open immersion is étale, smooth, syntomic and an open
immersion; so the family it cuts out in the big category of schemes is a covering family for
each of the five covering predicates, and the chosen fppf family representing it combinatorially
is one too, because combinatorially equivalent families generate the same presieve.  With
continuity in hand the comparison of structure sheaves is literally the fppf one, and the
associated-module functor, its right adjoint and their adjunction are the pullback, the
pushforward and the pullback–pushforward adjunction along it.

## Main definitions

* `AlgebraicGeometry.Scheme.zariskiRingedTopos` and
  `AlgebraicGeometry.Scheme.zariskiRingedSite`: the ringed topos `(S_Zar, 𝒪_S)` of a scheme, and
  the same data read as a ringed site.

## Main results

* `AlgebraicGeometry.BigFppfOver.preservesColimitsOfSize_baseAssociatedModule`: the
  associated-module functor of each of the five sites preserves all colimits.

## Implementation notes

`AlgebraicGeometry.BigFppfOver.sieve₀_mem_baseTopology_of_isOpenImmersion` is stated for an
arbitrary jointly surjective family of open immersions rather than for the family cut out by an
open covering.

The three coarser presieve-level covering predicates — `AlgebraicGeometry.IsZariskiCovering`,
`AlgebraicGeometry.IsEtaleCovering` and `AlgebraicGeometry.SmoothCovering` — transfer to the
chosen fppf representative directly from the equality of presieves.
`AlgebraicGeometry.SyntomicCovering` is instead stated for an indexed family, so it is
transferred through `AlgebraicGeometry.Scheme.presieve₀_mem_precoverage_iff` read at the
representative family itself.

Each of the five morphism properties is named explicitly at the call sites rather than left to
unification: the covering predicates are stated against `AlgebraicGeometry.Scheme.etalePrecoverage`
and `AlgebraicGeometry.Scheme.zariskiPretopology`, which are not syntactically
`AlgebraicGeometry.Scheme.precoverage _`, so an underscore leaves the property a metavariable and
the `IsOpenImmersion`-to-property instance search has nothing to search for.

`AlgebraicGeometry.BigFppfOver.baseStructureMap` is *definitionally* the fppf comparison
`AlgebraicGeometry.BigFppfOver.structureMap`: the two sheaves of rings it compares have the same
underlying presheaves, and the topology enters only through the (proof-irrelevant) sheaf
conditions and the continuity instance.

The small Zariski site `S_Zar` is presented by the opens of the underlying space of `S`, to
which it is equivalent by Tag 020X, and `𝒪_S` is then the structure sheaf of the scheme itself
rather than an isomorphic copy of it.  Accordingly the target of the morphism of ringed sites
is `AlgebraicGeometry.Scheme.zariskiRingedTopos`, while its source is the big site, whose
objects form a type one universe higher.  The two therefore have different object universes,
and the morphism is recorded as an `AlgebraicGeometry.RingedToposSiteHom`, whose geometric
datum is exactly a continuous functor between the underlying sites in the opposite direction,
as in the Stacks convention for a morphism of sites.  The structure sheaves take values in
`CommRingCat`, as a ringed topos does; forgetting commutativity recovers the `RingCat`-valued
comparison `AlgebraicGeometry.BigFppfOver.baseStructureMap` over which the associated-module
functor is formed, so the associated-module functor is the pullback of sheaves of modules
along this morphism.

## References

* [Stacks Project, Tag 070U](https://stacks.math.columbia.edu/tag/070U)
* [Stacks Project, Tag 070R](https://stacks.math.columbia.edu/tag/070R)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace

universe u

namespace AlgebraicGeometry

/-- The ringed topos `(S_Zar, 𝒪_S)` of a scheme: the small Zariski site of `S`, presented by
the opens of its underlying space, together with the structure sheaf `𝒪_S`. -/
public def Scheme.zariskiRingedTopos (S : Scheme.{u}) : RingedTopos.{u, u, u} where
  C := S.Opens
  J := Opens.grothendieckTopology ↥S
  O := S.sheaf

/-- The sheaf of rings of `AlgebraicGeometry.Scheme.zariskiRingedTopos S` is `S.sheaf`. -/
@[simp]
public theorem Scheme.zariskiRingedTopos_O (S : Scheme.{u}) :
    S.zariskiRingedTopos.O = S.sheaf := rfl

/-- The ringed site `(S_Zar, 𝒪_S)` of a scheme, in the sense of Stacks 03AD: the same data as
`AlgebraicGeometry.Scheme.zariskiRingedTopos`, read through `AlgebraicGeometry.RingedSite`.  It
is a reducible abbreviation because the sheaf-of-modules and sheafification instances are stated
for the projections `.C`, `.J` and `.O`, which have to reduce at instance transparency for those
instances to be found. -/
public abbrev Scheme.zariskiRingedSite (S : Scheme.{u}) : RingedSite.{u, u, u} where
  C := S.Opens
  J := Opens.grothendieckTopology ↥S
  O := S.sheaf

/-- The sheaf of rings of `AlgebraicGeometry.Scheme.zariskiRingedSite S` is `S.sheaf`. -/
@[simp]
public theorem Scheme.zariskiRingedSite_O (S : Scheme.{u}) :
    S.zariskiRingedSite.O = S.sheaf := rfl

end AlgebraicGeometry

namespace AlgebraicGeometry.BigFppfOver

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The morphism of ringed sites and the associated-module functor -/

/-- Abelian presheaves on each of the five big sites over `S` have a sheafification. -/
public instance hasWeakSheafify_baseOverTopology (τ : SiteKind) :
    HasWeakSheafify (baseOverTopology B S hS τ) AddCommGrpCat.{u} :=
  hasWeakSheafify B S hS τ

/-- Weak equivalences of abelian presheaves on each of the five big sites over `S` are the
locally bijective maps. -/
public instance wEqualsLocallyBijective_baseOverTopology (τ : SiteKind) :
    (baseOverTopology B S hS τ).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  wEqualsLocallyBijective B S hS τ

end AlgebraicGeometry.BigFppfOver

end
