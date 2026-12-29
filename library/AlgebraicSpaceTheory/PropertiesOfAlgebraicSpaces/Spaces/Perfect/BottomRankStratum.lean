/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/Perfect/BottomRankStratum.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.AlgebraicSpaces.Spaces.Morphisms
public import AlgebraicSpaceTheory.MorphismsOfAlgebraicSpaces.Spaces.FinitePresentation
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleDerivedModulePullback
public import Preliminaries.ModulesOnSites.FiniteLocallyFreeOfRank

/-!
# The locus on an algebraic space where the bottom cohomology of a derived pullback is free

Let `X` be an algebraic space over a scheme `S` contained in a big fppf site `B`, let `E` be an
object of the derived category of `𝒪_X`-modules on the small étale site of `X`, let `a` be an
integer and let `r` be a natural number. A morphism `f : Y ⟶ X` of algebraic spaces is
*universally of bottom rank `r`* when, for every further morphism `g : Y' ⟶ Y`, the
`𝒪_{Y'}`-module `H^a(L(g ∘ f)^* E)` is finite locally free of rank `r` in the sense of the rank
clause of [stacks 0409]. A morphism `j : Z ⟶ X` which is an immersion of algebraic spaces is a
*bottom rank `r` stratum* for `E` in degree `a` when `H^a(Lj^* E)` is finite locally free of rank
`r` and a morphism `f : Y ⟶ X` factors through `j` exactly when it is universally of bottom rank
`r`. These are the two descriptions by which [stacks 0D21] characterises its locally closed
subspace.

Three things are proved about this notion, and all three are unconditional. Being universally of
bottom rank `r` is stable under precomposition, and at the identity it gives back finite local
freeness of rank `r` of `H^a(Lf^* E)`. A bottom rank `r` stratum is itself universally of bottom
rank `r`, because it factors through itself through the identity. And the two descriptions
determine the stratum: any two bottom rank `r` strata for the same data are related by a unique
isomorphism over `X`, because an immersion of algebraic spaces is a monomorphism of presheaves.

The existence of a stratum is not unconditional, and the two inputs it needs are carried as named
hypotheses, in the manner of
`AlgebraicGeometry.Space.isEtaleLocallyConstructible_setOf_eq` and of the derived
pullback-stalk comparison of
`library/AlgebraicSpaceTheory/PropertiesOfAlgebraicSpaces/Spaces/GeometricStalkCohomologyMap.lean`.
The first,
`AlgebraicGeometry.Space.BottomRankStratum.HasDerivedModulePullbacks`, is the existence of
`Lf^*` itself: the derived pullback of
`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` carries
`CategoryTheory.Functor.HasLeftDerivedFunctor` as a premise, which nothing in this development
discharges for a morphism of algebraic spaces, so even the statement needs it. The second,
`AlgebraicGeometry.Space.BottomRankStratum.BottomRankBaseChange`, is the derived-pullback
computation: that rank `r` local freeness of `H^a(Lf^* E)` is inherited by further pullbacks.
Under it the universal condition of description (2) collapses to the plain one, and a subspace
representing the plain condition is a bottom rank `r` stratum.

## Main definitions

* `AlgebraicGeometry.Space.BottomRankStratum.HasDerivedModulePullbacks`: the premise that the
  derived pullback `Lf^*` of [stacks 06YY] exists for every morphism of algebraic spaces.

## Implementation notes

The rank is a natural number, where the source says `r ≥ 0`.

The universal condition quantifies over all morphisms `g : Y' ⟶ Y` out of the source rather than
asking finite local freeness of `H^a(Lf^* E)` alone. That is what the source asks, and on a
general `E` the two are not the same: the bottom cohomology of a derived pullback is not the
pullback of the bottom cohomology. Making them the same is exactly the content of
`BottomRankBaseChange`.

**The two spellings of the structure sheaf.** The derived pullback is stated over
`AlgebraicGeometry.Space.ringedToposStructureRingSheaf`, the structure sheaf of the small étale
*ringed topos* with commutativity forgotten, while the rank clause of [stacks 0409] is stated
over `AlgebraicGeometry.RingedSite.ringSheaf` of
`AlgebraicGeometry.Space.smallEtaleRingedSite`. The two are definitionally equal — the
implementation note of
`PropertiesOfAlgebraicSpaces/Spaces/SmallEtaleDerivedModulePullback.lean` that denies it is
stale — so a module produced by the first is fed to the second with no bridge. The types here
are written in the first spelling, which is the one the derived pullback and its instances
resolve against.

The derived category model is `CategoryTheory.HasDerivedCategory.standard`, installed as a local
instance, as it is in the file defining the derived pullback; a statement proved at one model of
`HasDerivedCategory` says nothing about another.

**Why `E` carries no hypothesis.** The source takes `E` perfect of Tor amplitude in `[a, b]`.
Nothing below uses either, and the statements are correspondingly stated for an arbitrary object
of `D(𝒪_X)`: perfectness and the Tor amplitude are what power the construction of `Z`, which is
not carried out here.

### Relation to [stacks 0D21]

The tag asserts, for `E` perfect of Tor amplitude in `[a, b]`, the existence of a locally closed
subspace `j : Z ⟶ X` with descriptions (1) and (2), together with its finite presentation, the
base-change formula (3), and, when `β_a ≤ r` everywhere, the closedness of `j` and the
equivalence of (4)(a), (4)(b) and — for `r = 1` — (4)(c). This file registers no part of it; the
tag is proved in
`MoreOnMorphismsOfSpaces/Spaces/Perfect/BottomRankStratumExistence.lean`
as `AlgebraicGeometry.Space.BottomRankLocus.exists_isBottomRankStratum_isFinitePresentation`.

`IsBottomRankStratum.existsUnique_iso` is the uniqueness carried by the word "characterized"; as
in the scheme case it is a consequence of description (2), not a part of the tag, and is
untagged. `isBottomRankStratum_id` is the degenerate case `Z = X`, an instance of descriptions
(1) and (2) under the derived-pullback computation alone. It is untagged because it omits the finite
presentation of `j`, which for the identity would be quasi-compactness and quasi-separatedness of
`X` over itself and is not proved here.

## References

* [The Stacks Project, Lemma 75.26.6 (0D21)](https://stacks.math.columbia.edu/tag/0D21)
* [The Stacks Project, Lemma 36.31.4 (0BDL)](https://stacks.math.columbia.edu/tag/0BDL)
* [The Stacks Project, Section 03G8](https://stacks.math.columbia.edu/tag/03G8)
* [The Stacks Project, Section 06YY](https://stacks.math.columbia.edu/tag/06YY)
* [The Stacks Project, Definition 0409](https://stacks.math.columbia.edu/tag/0409)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

universe u

namespace AlgebraicGeometry.Space.BottomRankStratum

attribute [local instance 10000] HasDerivedCategory.standard

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-! ### The derived pullback premise -/

/-- **The derived pullback `Lf^*` exists for every morphism of algebraic spaces.**

`AlgebraicGeometry.Space.smallEtaleDerivedModulePullback` carries
`CategoryTheory.Functor.HasLeftDerivedFunctor` as an instance premise, and nothing in this
development discharges it for a morphism of algebraic spaces: what would is a resolving datum at
the K-flat class, which [stacks 06YS] supplies only for a site which is
`CategoryTheory.SmallCategory`, and the small étale site of an algebraic space is only
essentially small. Every statement below about `H^a(Lf^* E)` therefore carries this premise. -/
def HasDerivedModulePullbacks : Prop :=
  ∀ {X Y : AlgebraicSpaces B S hS} (f : X ⟶ Y),
    (smallEtaleModulePullbackOnHomotopy B S hS f).HasLeftDerivedFunctor
      (smallEtaleModuleQuasiIso B S hS Y)

end AlgebraicGeometry.Space.BottomRankStratum

end
