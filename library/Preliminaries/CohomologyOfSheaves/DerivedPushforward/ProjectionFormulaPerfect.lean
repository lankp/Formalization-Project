/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaPerfect.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaBaseChange
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaStrictlyPerfect
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormulaUnitKFlat
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.DerivedLocality.InvertibilityOnAnOpenCover
public import Preliminaries.CohomologyOfSheaves.BaseChange.TorIndependence.DerivedBaseChangeGlobal
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.BasicProperties
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The projection formula for a perfect complex

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces, `E ∈ D(𝒪_X)` and `K ∈ D(𝒪_Y)`.
This file carries the *localization on the base* half of [Stacks, Tag 0B54] — the step that
reduces the projection formula for a perfect complex on `Y` to the projection formula for a
strictly perfect complex on a member of an open covering of `Y` — and, with it, states and proves
the projection formula for a perfect complex, **whose only hypothesis is that `K` is perfect**,
which is the source's only hypothesis too.

## Main results

* `DCAG.Cohomology.ProjectionFormulaPerfect.isIso_derivedPullback_map_projectionFormulaMap`:
  **the transport step.**  On a Cartesian square of ringed spaces whose horizontal arrows are
  open immersions, if the projection-formula morphism of [Stacks, Tag 0B53] is invertible for the
  other vertical arrow at the pulled-back objects, then the derived pullback along the bottom
  arrow of the projection-formula morphism for `f` is invertible.
* `DCAG.Cohomology.ProjectionFormulaPerfect.isIso_projectionFormulaMap_derivedPullback_obj`:
  the projection-formula morphism upstairs at `Lj_U^*K`, from a strictly perfect model of the
  restriction of a representative of `K` to `U`.

## The dévissage

The source reduces to `K = 𝒪_Y[n]` in three steps: localize on `Y` until `K` is strictly
perfect, pass from a strictly perfect complex to its finite free terms by stupid truncations
and direct summands, and check the case `𝒪_Y[n]`. The last two steps are
`DCAG.Cohomology.ProjectionFormulaPerfect.isIso_projectionFormulaMap_of_isStrictlyPerfect`
(in `ProjectionFormulaStrictlyPerfect`), whose base case `K = 𝒪_Y[i]⟦n⟧` for all integers `i`,
`n` is `DCAG.Cohomology.DerivedProjectionFormula.isIso_projectionFormulaMap_singleUnit_degree`
(in `ProjectionFormulaUnitShifts`, Stacks 08EU in every degree), obtained from the abstract
projection formula at a ⊗-invertible object. This file supplies the first step.

## Route

Three things stood between [Stacks, Tag 0B6B] — the compatibility of the projection-formula
morphism with a commutative square, which
`DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap_derivedBaseChangeMap` proves
with no hypothesis beyond commutativity — and the localization on the base.  Two of them are
proved elsewhere in the library:

* **Invertibility of the derived base-change map at the square.**
  `DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersions` supplies
  it for a Cartesian square both of whose horizontal arrows are open immersions, with no
  boundedness, flatness or quasi-coherence hypothesis.  It asks for a
  `CategoryTheory.IsPullback`, and the square used below *is* one: `RingedSpace` is
  `AlgebraicGeometry.SheafedSpace CommRingCat`, where
  `AlgebraicGeometry.SheafedSpace.IsOpenImmersion.sheafedSpace_hasPullback_of_right` gives the
  fibre product of `f` with an open immersion `j` and
  `AlgebraicGeometry.SheafedSpace.IsOpenImmersion.sheafedSpace_pullback_fst_of_right` makes its
  first projection an open immersion again.  So the genuine categorical pullback of `f` along
  the inclusion of an open subspace of `Y` is available, and nothing has to be deduced from the
  mere commutativity of `AlgebraicGeometry.RingedSpace.restrictHom_comp_ofRestrict`.
* **The identification of the derived pullback along an open immersion with restriction.**
  `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackModuleRestrictionIso` and
  `DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso` are it, the second
  in the `ExtensionByZeroModules.jStar` spelling that the locality statement uses.

The third is
`DCAG.Cohomology.isIso_of_isIso_jStar_mapDerivedCategory_map` of
`library/Preliminaries/CohomologyOfSheaves/DerivedLocality/InvertibilityOnAnOpenCover.lean`:
locality of invertibility in `D(𝒪_Y)` over an *arbitrary* open cover of a ringed space.  The
library had it for a two-open cover only, and privately; the indexed statement existed at the
level of the slice site, where the restriction functor is
`CategoryTheory.SheafOfModules.overFunctor` rather than a functor to modules on an open
subspace.

## Implementation notes

*Why the diagram is consumed through `isIso_of_comp_eq` and `refine`.*  Tag 0B6B is the
commutativity of a square of composites.  Reading `IsIso` off it means knowing that five of the
six arrows are invertible, and each of those five is a component of a natural isomorphism, a
functor applied to one, or a base-change map.  Instance search does not find them: the
comparison of [Stacks, Tag 079U] is the `hom` of
`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`, and the tensor bifunctors
are indexed by a *product* category, which carries two `CategoryTheory.Category` instances
(`CategoryTheory.prod` and `CategoryTheory.uniformProd`); a hypothesis stated at one of them is
invisible to a goal stated at the other.  Every such obligation is therefore produced as a
`refine` subgoal — so that the goal itself, with whichever instance Tag 0B6B put there, is what
the witness is checked against — and the invertibility of a `CategoryTheory.Prod.mkHom` is given
by its explicit inverse rather than by a lemma whose statement would fix one of the two
instances.  No transparency option is relaxed and no heartbeat is raised.

*Why the reduction is cut into three declarations.*  Written as one proof it does not elaborate
inside the default heartbeat budget, and raising the budget is not an option here.  The three
pieces are the comparison `derivedPullbackRestrictComplexIso`, the per-cover-member step
`isIso_projectionFormulaMap_derivedPullback_obj`, and the locality wrap-up; each is small, and
naming the intermediate isomorphisms is what stops the elaborator from re-deriving them.

*Why the sheafification instances are re-stated.*  `DCAG.AssociatedSheaf.hasModuleSheafify` and
`DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective` are stated at `AddCommGrpCat.{max
u v}`, and as local instances at that shape the universe constraint `max u v =?= u` is left
unsolved — elaboration of the statement below dies on it.  `hasSheafifyOpens` and
`wEqualsLocallyBijectiveOpens` are those two theorems with `v := u`, so that the instance has no
universe metavariable in it.  Both classes are `Prop`s inhabited for every ringed space, so
installing them locally is not a hypothesis on anything.

*Why `asIso` is applied explicitly.*  In `derivedQIsoOfQuasiIso` the invertibility of
`DerivedCategory.Q.map q` is passed as the explicit instance argument of
`CategoryTheory.asIso` rather than put in scope and found by search.  Found by search it is not:
the complex `AlgebraicGeometry.RingedSpace.restrictComplex A U` lives in the
`StrictlyPerfect.structureSheafOfRings` spelling of the modules on the open subspace and the
localization functor is reached through the `structureSheafRing` one, and the
two agree only at default transparency.

## References

* [Stacks Project, Tag 0B54](https://stacks.math.columbia.edu/tag/0B54)
* [Stacks Project, Tag 0B6B](https://stacks.math.columbia.edu/tag/0B6B)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 08HY](https://stacks.math.columbia.edu/tag/08HY)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction StrictlyPerfect
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedOpenImmersion
open DCAG.Cohomology.DerivedProjectionFormula
open DCAG.DerivedTensor.RingedSite

universe u

noncomputable section

namespace DCAG.Cohomology.ProjectionFormulaPerfect

/-- Sheafification of presheaves of abelian groups on the open-cover site of a ringed space, with
the universe of the values pinned to the universe of the space.

This is `DCAG.AssociatedSheaf.hasModuleSheafify` at `v := u`.  That theorem is stated at
`AddCommGrpCat.{max u v}`, and installed as a local instance in that shape it leaves the
constraint `max u v =?= u` for the elaborator, which does not solve it. -/
theorem hasSheafifyOpens (Z : RingedSpace.{u, u}) :
    HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u} :=
  DCAG.AssociatedSheaf.hasModuleSheafify.{u, u} Z

/-- Weak equivalences of presheaves of abelian groups on the open-cover site of a ringed space
are the locally bijective maps, with the universe of the values pinned to the universe of the
space.  This is `DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective` at `v := u`; see
`hasSheafifyOpens`. -/
theorem wEqualsLocallyBijectiveOpens (Z : RingedSpace.{u, u}) :
    (Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u} :=
  DCAG.AssociatedSheaf.moduleSheafifyWEqualsLocallyBijective.{u, u} Z

attribute [local instance] HasDerivedCategory.standard

/-- **Invertibility read off a commuting square of composites.**  If `a ≫ b = c ≫ d` with `a`,
`b` and `d` invertible, then `c` is invertible.

The three invertibility hypotheses are explicit arguments rather than instances: at the shape
this is used, each of them lives in a category of pairs whose `CategoryTheory.Category` instance
is not the one instance search would pick, so they have to be handed over. -/
theorem isIso_of_comp_eq {C : Type*} [Category C] {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : W ⟶ Z} {d : Z ⟶ Y} (hab : a ≫ b = c ≫ d)
    (ha : IsIso a) (hb : IsIso b) (hd : IsIso d) : IsIso c := by
  have hcd : IsIso (c ≫ d) := hab ▸ IsIso.comp_isIso
  exact (isIso_comp_right_iff c d).mp hcd

variable {X' X Y' Y : RingedSpace.{u, u}}
  (g' : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)
  [HasSheafify (Opens.grothendieckTopology X'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y'.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y'.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-- **The projection-formula morphism of [Stacks, Tag 0B53] is invertible after derived pullback
along an open immersion of the base, as soon as it is invertible upstairs.**

Let

```
          g'
   X' ----------→ X
   |              |
f' |              | f
   v      g       v
   Y' ----------→ Y
```

be a Cartesian square of ringed spaces whose horizontal arrows `g` and `g'` are open immersions,
and let `E ∈ D(𝒪_X)`, `K ∈ D(𝒪_Y)`.  If the projection-formula morphism for `f'` at
`L(g')^*E` and `Lg^*K` is invertible, then `Lg^*` of the projection-formula morphism for `f` at
`E` and `K` is invertible.

This is [Stacks, Tag 0B6B] read for invertibility.  Of the six arrows of that square, five are
invertible here — the two comparisons of [Stacks, Tag 079U] because they are components of
`DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso`, the two derived base-change
maps by
`DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersions`, and the
projection-formula morphism for `f'` by hypothesis — so the sixth, `Lg^*` of the
projection-formula morphism for `f`, is invertible too.

There is no boundedness, flatness, quasi-coherence or perfectness hypothesis on `E` or `K`. -/
@[stacks 08EU "the localization step of the source's proof: for a Cartesian square of ringed \
spaces whose horizontal arrows are open immersions, invertibility of the projection-formula map \
for f' at the restricted complexes implies invertibility of the derived pullback along g of the \
map for f; unconditional in both complexes, but only one implication of the source's reduction \
— the affine case and the passage from an open cover back to the base are not proved"]
theorem isIso_derivedPullback_map_projectionFormulaMap
    [SheafedSpace.IsOpenImmersion g'] [SheafedSpace.IsOpenImmersion g]
    (sq : IsPullback g' f' f g)
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (h : IsIso (projectionFormulaMap f' ((derivedPullback g').obj E)
      ((derivedPullback g).obj K))) :
    IsIso ((derivedPullback g).map (projectionFormulaMap f E K)) := by
  have hbc := DCAG.Cohomology.DerivedBaseChange.isIso_derivedBaseChangeMap_of_isOpenImmersions
    g' f' f g sq
  have key : _ = _ := projectionFormulaMap_derivedBaseChangeMap g' f' f g sq.w E K
  refine isIso_of_comp_eq key
    ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso g).app _).isIso_hom ?_ ?_
  · refine @IsIso.comp_isIso _ _ _ _ _ _ _ ?_ h
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact ⟨⟨Prod.mkHom (inv (DCAG.Cohomology.DerivedBaseChange.derivedBaseChangeMap
      g' f' f g sq.w E)) (𝟙 _), by ext <;> simp, by ext <;> simp⟩⟩
  · refine @IsIso.comp_isIso _ _ _ _ _ _ _ (hbc _) ?_
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    refine @IsIso.comp_isIso _ _ _ _ _ _ _
      ((DCAG.Cohomology.DerivedPullbackTensor.derivedPullbackTensorIso g').app _).isIso_hom ?_
    refine @Functor.map_isIso _ _ _ _ _ _ _ _ ?_
    exact ⟨⟨Prod.mkHom (𝟙 _) ((derivedPullbackSquareIso g' f' f g sq.w).hom.app K),
      by ext <;> simp, by ext <;> simp⟩⟩

end DCAG.Cohomology.ProjectionFormulaPerfect

end

end
