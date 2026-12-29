/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/DerivedStalk/ClosedImmersionPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.SheavesOfModules.ClosedImmersion.DerivedPushforwardComparison
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.DerivedStalk.StalkwiseIsomorphism
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward

/-!
# The derived stalk of `Ri_*` along a closed immersion

Let `i : (Z, 𝒪_Z) ⟶ (X, 𝒪_X)` be a morphism of ringed spaces whose underlying map is a closed
embedding. Pushforward of sheaves of modules along `i` is exact (Stacks 08KS), so:

* `Ri_*` is the functor `i_*` induces on derived categories directly, with no resolution;
* off the image of `i` every stalk of `i_* M` vanishes (Stacks 00AE), and therefore so does the
  whole derived stalk of `Ri_* K`.

## Main results

* `DCAG.ClosedImmersion.derivedPushforwardIsoMapDerivedCategory`: `Ri_* ≅ i_*` on derived
  categories, and its closed-immersion-of-schemes instance
  `derivedPushforwardIsoMapDerivedCategoryOfSchemes`.
* `DCAG.ClosedImmersion.isZero_stalk_modulePushforward_of_notMemRange`: the sheaf-level
  vanishing of the stalk of `i_* M` off the image.

## Implementation notes

`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i` is the total right derived
  functor of
`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.pushforwardToDerivedCategory i`, which is
  *syntactically*
`(modulePushforward i).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh` — the
functor `DCAG.ClosedImmersion.mapDerivedCategoryIsoTotalRightDerived` is stated for. So the
first result is that isomorphism inverted, with no bridge.

`PreservesFiniteColimits (modulePushforward i)` is an instance *binder* on the ringed-space
statements rather than a hypothesis discharged inside them. It has to be: it appears in the
elaboration of `(modulePushforward i).mapDerivedCategory`, which is part of the **statement**,
and an instance seated by `haveI` in the proof arrives too late, the error
"failed to synthesize instance PreservesFiniteColimits (modulePushforward i)" being reported against
the type line of a declaration whose body seats exactly that instance. It is not a weakening:
`DCAG.ClosedImmersion.preservesFiniteColimits_modulePushforward` inhabits it for every closed
embedding, it is `Prop`-valued, and the scheme-level corollaries below are stated with it
discharged.

The derived-level vanishing is proved through homology rather than through a composite of
`mapDerivedCategory`s, because `(F ⋙ G).mapDerivedCategory ≅ F.mapDerivedCategory ⋙
G.mapDerivedCategory` is not in the library. Instead the `n`-th homology of the derived stalk is
rewritten as the stalk of the `n`-th cohomology sheaf of `i_* K`
(`AlgebraicGeometry.SheafOfModules.derivedStalkHomologyIso`), then as the stalk of `i_*` of the
`n`-th cohomology sheaf of `K` (`CategoryTheory.Functor.mapDerivedCategoryHomologyIso`), which is
zero sheaf-level. Vanishing of all homology is turned into vanishing of the object via
`DerivedCategory.isIso_iff` applied to the zero endomorphism: on a zero object the zero
endomorphism and the identity agree, so the zero endomorphism is invertible in every degree,
hence invertible, hence the identity is zero.

Nothing here is tagged. Stacks 0E23's single clause is the assertion that a base change
comparison is an isomorphism; these are inputs to it. Stacks 00AE and Stacks 08KS are already
tagged where they are proved, and the derived restatements are not clauses of either.

## References

* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
* [Stacks Project, Tag 0E23](https://stacks.math.columbia.edu/tag/0E23)
* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction

noncomputable section

namespace DCAG.ClosedImmersion

universe u

attribute [local instance] HasDerivedCategory.standard

section RingedSpace

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- **`Ri_*` is `i_*`.** For a morphism of ringed spaces along which pushforward of sheaves of
modules is right exact — a closed embedding, by Stacks 08KS — the chosen unbounded derived
pushforward is the functor `i_*` induces on derived categories.

`DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i` is by definition the total
  right derived functor of
`(modulePushforward i).mapHomotopyCategory _ ⋙ DerivedCategory.Qh`, so this is
`mapDerivedCategoryIsoTotalRightDerived` inverted. -/
def derivedPushforwardIsoMapDerivedCategory
    [PreservesFiniteColimits (modulePushforward i)] :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i ≅ (modulePushforward
      i).mapDerivedCategory :=
  (mapDerivedCategoryIsoTotalRightDerived (modulePushforward i)).symm

/-- **Stacks 00AE for sheaves of modules.** At a point outside the image of a closed embedding
the stalk of `i_* M` is a zero object of `ModuleCat 𝒪_{X,x}`.

The stalk of a sheaf of modules vanishes exactly when the stalk of its underlying presheaf of
abelian groups does (`AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff`), and that
stalk is a terminal object by `ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange`;
in `AddCommGrpCat` a terminal object is a zero object. -/
theorem isZero_stalk_modulePushforward_of_notMemRange
    (hi : Topology.IsClosedEmbedding (ConcreteCategory.hom i.hom.base))
    (M : SheafOfModules.{u} (structureSheafRing Z)) (x : X.carrier)
    (hx : x ∉ Set.range (ConcreteCategory.hom i.hom.base)) :
    IsZero ((AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X) x).obj
      ((modulePushforward i).obj M)) := by
  rw [AlgebraicGeometry.SheafOfModules.isZero_stalkFunctor_obj_iff]
  exact IsZero.of_iso (isZero_zero AddCommGrpCat.{u})
    ((ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange
      i.hom.base M.isSheaf hi x hx).uniqueUpToIso HasZeroObject.zeroIsTerminal)

end RingedSpace

section Scheme

/-- `derivedPushforwardIsoMapDerivedCategory` for a closed immersion of schemes, where the
exactness instance is supplied by
`preservesFiniteColimits_modulePushforward_of_isClosedImmersion`. -/
def derivedPushforwardIsoMapDerivedCategoryOfSchemes {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.derivedPushforward i.toLRSHom.toShHom ≅
      (modulePushforward i.toLRSHom.toShHom).mapDerivedCategory :=
  derivedPushforwardIsoMapDerivedCategory _

end Scheme

end DCAG.ClosedImmersion

end

end
