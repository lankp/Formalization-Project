/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Quot/PicardFunctor.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Quot.RelativeHom
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePullbackInvertible
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesMonoidal
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleModulePushforwardIdIso
public import Mathlib.CategoryTheory.Sites.InducedTopology
public import Mathlib.CategoryTheory.Sites.LeftExact
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.PicardSchemesOfCurves.Group

/-!
# The relative Picard functor of a morphism of algebraic spaces

Let `f : X ⟶ B` be a morphism of algebraic spaces over a scheme `S`.  Every scheme `T` over `B`
gives a base change `X_T = X ×_B T`, again an algebraic space, and the invertible
`𝒪_{X_T}`-modules on its small étale site have a group of isomorphism classes `Pic(X_T)`
(Stacks 01CX).  Pulling an invertible module back along the transition map `X_U ⟶ X_T` of two
test schemes makes `T ↦ Pic(X_T)` a presheaf of sets on the schemes over `B`, and the *relative
Picard functor* `Pic_{X/B}` is its sheafification for the fppf topology.  This file constructs
the presheaf and the sheafification.

The Picard group of an algebraic space `Z` is `DCAG.SheafOfModules.PicardGroup` of the
structure sheaf of the small étale site of `Z`, so a Picard class is literally an isomorphism
class of
invertible `𝒪_Z`-modules and two invertible modules have the same class exactly when they are
isomorphic.  Pullback acts on classes because a functor carries isomorphic modules to isomorphic
modules; the two functor laws then say that the inverse image along an identity, and the inverse
image along a composite, change a module only up to isomorphism, which is what the comparisons
of Stacks 03LU supply.

## Main definitions

* `AlgebraicGeometry.Space.ModulePullbackInvertible`: the assertion that the inverse image of an
  invertible module along a morphism of algebraic spaces is invertible.

## Main results

* `AlgebraicGeometry.Space.modulePullbackInvertible`: the inverse image of an invertible module
  along a morphism of algebraic spaces is invertible.  This is what makes the pullback of Picard
  classes exist.

## Implementation notes

**The invertibility of an inverse image is not a hypothesis.**  Without it there would be no map
`Pic(X_T) → Pic(X_U)` at all, and it is `AlgebraicGeometry.Space.ModulePullbackInvertible`; that
statement is proved here by `AlgebraicGeometry.Space.modulePullbackInvertible`, which reads
`AlgebraicGeometry.Space.isInvertible_modulePullback_obj` — the same assertion for the small
étale ringed topoi of two algebraic spaces — through the two spellings of invertibility compared
in `library/Preliminaries/ModulesOnSites/Sheaf/InvertibleCompare.lean`.  Nothing below takes
it as an argument.

**The pseudofunctoriality of the direct images is not a hypothesis.**  The identity law of the
presheaf needs `(𝟙 X_T)^* L ≅ L`, which is
`AlgebraicGeometry.Space.ModulePushforwardCoherence.modulePullbackIdIso` of the
pseudofunctoriality data of Stacks 03LU, and that data is inhabited with no hypothesis by
`AlgebraicGeometry.Space.modulePushforwardCoherence`.  The presheaf and its sheafification
therefore take no coherence argument; the two pullback-of-classes laws
`AlgebraicGeometry.Space.picardPullback_id` and
`AlgebraicGeometry.Space.PicardSituation.picardMap_id` still accept the data as an explicit
argument, and the presheaf hands them that proved term.  The composition law needs nothing at
all, because
`AlgebraicGeometry.Space.modulePullbackCompIso` is unconditional and an isomorphism of modules is
already an equality of Picard classes.  No coherence *between* the comparisons is needed anywhere:
Picard classes are isomorphism classes, so only the existence of each comparison matters, not how
two of them compose.

**Why the two base-change laws are strict.**  `AlgebraicGeometry.Space.baseChangeMap_id` and
`AlgebraicGeometry.Space.baseChangeMap_comp` are equalities of morphisms of algebraic spaces,
being uniqueness statements for a fibre product, so the functor laws of the presheaf reduce to
the two statements about `picardPullback` at a *single* morphism and no transport along an
equality of test schemes appears.

**Universes.**  An invertible `𝒪_Z`-module is a `AlgebraicGeometry.Space.Modules.{u, u}`: the
tensor product of sheaves of modules, through which invertibility is defined, exists only when
the module sections share the universe of the structure sheaf, which on the small étale site is
the universe `u` of the schemes.  The objects of that site lie in `Type (u + 1)`, so `Pic(Z)` —
a type of isomorphism classes of such modules — lies in `Type (u + 1)`, and the presheaf takes
values there.  That is also the universe in which the schemes over the base form a category with
morphisms in `Type u`, so the size-matched sheafification of `Type`-valued presheaves applies to
the fppf topology on them with no appeal to essential smallness.

**The tag.**  Stacks 0D25 states that `Pic_{X/B}` *is* the fppf sheafification of `T ↦ Pic(X_T)`,
so both halves carry the tag: the presheaf being sheafified and the sheafification.  The source's
second reading of the same functor, on the schemes over `S` together with a map to the base, is
not formed here.

**Where Stacks 0D27 is.**  The sequence `0 ⟶ Pic(T) ⟶ Pic(X_T) ⟶ Pic_{X/B}(T)` is written
down here, and injectivity of the first arrow is proved from
`AlgebraicGeometry.Space.ModulePushforwardUnitIso`, the first paragraph of the source's proof
read on modules.  That assertion is stated here and proved, with no hypothesis, by
`AlgebraicGeometry.Space.modulePushforwardUnitIso` in
`StacksFrontier/AlgebraicGeometry/Quot/PicardPushforwardUnitIso.lean`, a file that imports this one.
Exactness at `Pic(X_T)`, the descent argument of Descent, Proposition 023T, and the complete
statement `AlgebraicGeometry.Space.PicardSituation.exact_picardSequence` are in
`StacksFrontier/AlgebraicGeometry/Quot/PicardExactSequence.lean`.

## References

* [Stacks Project, Tag 0D25](https://stacks.math.columbia.edu/tag/0D25)
* [Stacks Project, Tag 0D27](https://stacks.math.columbia.edu/tag/0D27)
* [Stacks Project, Tag 023T](https://stacks.math.columbia.edu/tag/023T)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
* [Stacks Project, Tag 01CX](https://stacks.math.columbia.edu/tag/01CX)
* [Stacks Project, Tag 0B8P](https://stacks.math.columbia.edu/tag/0B8P)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 02X2](https://stacks.math.columbia.edu/tag/02X2)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits

namespace AlgebraicGeometry.Space

universe u

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### The Picard group of an algebraic space -/

/-- An `𝒪_Z`-module on the small étale site of an algebraic space `Z` is *invertible* when
tensoring by it is an equivalence of the category of `𝒪_Z`-modules, which is Stacks 01CS at the
structure sheaf of `Z`. -/
abbrev IsInvertibleModule (Z : AlgebraicSpaces B S hS) (L : Modules.{u, u} B S hS Z.1 Z.2) :
    Prop :=
  DCAG.SheafOfModules.IsInvertible (structureSheaf B S hS Z.1 Z.2).obj
    (structureRingPresheaf_isSheaf B S hS Z.1 Z.2) L

/-! ### Pullback of Picard classes -/

/-- **Stacks 0B8P for the small étale sites of algebraic spaces.**  The assertion that the
inverse image of an invertible `𝒪_V`-module along a morphism `W ⟶ V` of algebraic spaces is an
invertible `𝒪_W`-module.

It is proved by `AlgebraicGeometry.Space.modulePullbackInvertible`. -/
def ModulePullbackInvertible (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S) : Prop :=
  ∀ {V W : AlgebraicSpaces B S hS} (q : W ⟶ V) (L : Modules.{u, u} B S hS V.1 V.2),
    IsInvertibleModule V L → IsInvertibleModule W ((modulePullback B S hS q).obj L)

/-- **The inverse image of an invertible module along a morphism of algebraic spaces is
invertible.**  This is `AlgebraicGeometry.Space.isInvertible_modulePullback_obj`, read through
the two spellings of invertibility of
`library/Preliminaries/ModulesOnSites/Sheaf/InvertibleCompare.lean`. -/
@[stacks 0B8P "the inverse image of an invertible module along a morphism of algebraic spaces is
invertible"]
theorem modulePullbackInvertible : ModulePullbackInvertible B S hS := by
  intro V W q L hL
  exact DCAG.SheafOfModules.IsInvertible.ofAlgebraicGeometry _ _ _
    (isInvertible_modulePullback_obj B S hS q L
      (DCAG.SheafOfModules.IsInvertible.toAlgebraicGeometry _ _ _ hL))

end AlgebraicGeometry.Space

end
