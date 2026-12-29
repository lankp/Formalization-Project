/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/ProjectionFormulaInvertibility.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula
public import Preliminaries.SheavesOfModules.Duality.ProjectionFormulaUnit
public import Mathlib.CategoryTheory.Category.Basic
public import Mathlib.CategoryTheory.Iso

/-!
# Invertibility of the derived projection-formula map

Let `f : (X, 𝒪_X) ⟶ (Y, 𝒪_Y)` be a morphism of ringed spaces, `E ∈ D(𝒪_X)` and `K ∈ D(𝒪_Y)`.
`DCAG.Cohomology.DerivedProjectionFormula.projectionFormulaMap` ([Stacks, Tag 0B53]) is the
canonical morphism

`Rf_*E ⊗^𝐋_{𝒪_Y} K ⟶ Rf_*(E ⊗^𝐋_{𝒪_X} Lf^*K)`.

[Stacks, Tag 08EU] asserts that it is an *isomorphism* when `f` is a quasi-compact and
quasi-separated morphism of schemes and `E`, `K` lie in `D_QCoh(𝒪_X)`, `D_QCoh(𝒪_Y)`.  This file
proves two things about that assertion: that it is invariant under isomorphism in each variable,
unconditionally; and that it holds at `K = 𝒪_Y[0]` — the case the source's proof calls
immediate — for an arbitrary morphism of ringed spaces and an arbitrary `E`, from the
right-unitor coherence of the comparison of [Stacks, Tag 079U], which is carried.

## Main results

* `isIso_projectionFormulaMap_of_iso_right` and `isIso_projectionFormulaMap_congr_right`:
  invertibility of the projection-formula map depends on `K` only through its isomorphism class.
* `isIso_projectionFormulaMap_of_iso_left` and `isIso_projectionFormulaMap_congr_left`: the same
  in the source complex `E`.

## What is carried, and why

The source's proof of [Stacks, Tag 08EU] is a dévissage in `K`: reduce to `Y` affine, then to
`K` a direct sum of shifts of `𝒪_Y` using that all three functors commute with direct sums and
are exact functors of triangulated categories, then to `K = 𝒪_Y[k]`, where the claim is
immediate.  Three inputs of that argument are unavailable in this library, and each is carried
as a named hypothesis of `isIso_projectionFormulaMap_unitObject` rather than hidden:

*The right unitors of the two derived tensor products,* `ρY : Rf_*E ⊗^𝐋_{𝒪_Y} 𝒪_Y ≅ Rf_*E` and
`ρX`.  These exist — they are
`DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso`, [Stacks, Tag 0FPT] — but
that declaration is indexed by an `AlgebraicGeometry.RingedSite`, while the projection-formula
map is indexed by a `RingedSpace`, and the two sheaf-of-rings spellings are not interchangeable
by instance search.  They are therefore taken as hypotheses, in the shape in which `rightUnitIso`
supplies them.

*Naturality of the right unitor on `X`,* `hρX`.  Proved, but not in the shape consumed here.
It is true that the file constructing `rightUnitIso` proves no naturality statement about it —
`leftUnitIso_eq`, an unfolding by `rfl`, is the only theorem in that file, and the pentagon, the
hexagon and the unit triangles are declared out of scope there.  It is proved in a different
module: `DCAG.DerivedTensor.RingedSite.DerivedTensorProduct.rightUnitIso_hom_naturality` of
`library/Preliminaries/CohomologyOnSites/DerivedTensor/ConstraintNaturality.lean`, through
`rightUnitTrans_app_Q` and `rightUnitIso_hom_eq`, which give the unitor's value at the class of
a complex as `comparisonRight ≫ Q (tensorComplexUnitIso)`.  Two mismatches, neither
mathematical, keep it a hypothesis here: that statement is *curried*,
`(T.tensor.map u).app (unitObject X)`, where `hρX` is uncurried, so crossing to it is
`Functor.uncurry_obj_map` followed by `map_id` and `comp_id`; and it is indexed by a
`RingedSite`, which is the mismatch already described for `ρY` and `ρX`.  The same directory's
`library/Preliminaries/CohomologyOnSites/DerivedTensor/RightUnitorNaturality.lean` proves
`rightUnitorNatIso_naturality_uncurry` in precisely `hρX`'s
shape, but about a parallel right unitor whose identification with `rightUnitIso` that file
records as not established.  The ordinary unit isomorphism
`DCAG.SheafOfModules.tensorComplexUnitIso` is natural too, by
`tensorComplexUnitIso_hom_naturality` in the same module.

*The unit comparison* `ν : Lf^*(𝒪_Y[0]) ≅ 𝒪_X[0]`.  Constructed, in
`DCAG.Cohomology.DerivedPullbackUnit.derivedPullbackUnitIso` of
`library/Preliminaries/CohomologyOfSheaves/DerivedPullback/UnitComparison.lean`: it composes
`DCAG.Cohomology.FlatSingleDerivedPullback.derivedPullbackSingleIso`, which gives
`Lf^*(F[0]) ≅ (f^*F)[0]` for a flat `𝒪_Y`-module `F`, at the unit — flat by
`DCAG.SheafOfModules.DerivedTensorProduct.isFlat_unit` — with the degree-zero image of the
ordinary `f^*𝒪_Y ≅ 𝒪_X` of `RingedSpaceModuleAdjunction.modulePullbackObjUnitIso`, and
`derivedPullbackSingleUnitIso_inv_comp_derivedPullbackUnitIso_hom` records that on
representatives it is that ordinary comparison and nothing more.  Only two of the three
spellings of the sheaf of rings arise: both ingredients are stated over
`structureSheafRing`, and the
`DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf` that flatness is stated over is the same
expression, by `DCAG.KFlat.ringSheaf_eq`.  It remains a hypothesis below, which keeps
this file independent of that one; no mathematics is missing.

*The right-unitor coherence of [Stacks, Tag 079U],* `hcoh`: that the comparison
`Lf^*(Z ⊗^𝐋_{𝒪_Y} 𝒪_Y) ⟶ Lf^*Z ⊗^𝐋_{𝒪_X} Lf^*𝒪_Y`, followed by `𝟙 ⊗ ν` and the right unitor on
`X`, is `Lf^*` of the right unitor on `Y`.  This is the derived analogue of
`DCAG.RingedSpace.comparison_rightUnitor`, which is the corresponding statement for the
*ordinary* comparison of [Stacks, Tag 01CD].  The derived statement is **proved**, as
`DCAG.Cohomology.DerivedProjectionFormula.rightUnitorCoherence_app_q_of_kFlat` in
`ProjectionFormulaUnitKFlat.lean`, for an arbitrary morphism of ringed spaces and with no
hypothesis; `isIso_projectionFormulaMap_unitObject_unconditional` (`:541` of that file) is this
file's theorem with all five of its binders supplied from it, from
`DCAG.RingedSpace.derivedTensorRightUnitorNatIso` and from `derivedPullbackUnitIso`.  The
binders are kept here so that this file depends on none of that, which is what makes it the
place the base case is proved abstractly.

Nothing else is assumed: in particular no quasi-compactness, no quasi-separatedness, no
quasi-coherence, and no hypothesis on `E`, which is more general in those respects than the
source.  What is *not* done is the dévissage itself, so the invertibility of the
projection-formula map at a general `K` in `D_QCoh(𝒪_Y)` is not proved here.

## Implementation notes

*Why the base case is formal once the coherence is known.*  The whole of it is already in
`DCAG.AlgebraicGeometry.ProjectionFormula.isIso_adjunctionTensorMap_unitObj`, an abstract
lemma about an adjunction `L ⊣ R`, two bifunctors and a morphism of bifunctors between them:
the projection-formula map at the unit object, composed with the unitors and the unit
comparison, is the unitor of the source, by the triangle identity.  That lemma was written for
the *ordinary* projection formula of [Stacks, Tag 0FZE]; it mentions no geometry and no derived
category, so it applies verbatim to the derived adjunction `Lf^* ⊣ Rf_*`, the two derived tensor
products and the comparison of [Stacks, Tag 079U].  Nothing connects the two: the map of
[Stacks, Tag 0B53] *is* that abstract morphism, by definition, which is what
`projectionFormulaMap_eq` records.

*The two restrictions of [Stacks, Tag 08I9].*
`DCAG.AlgebraicGeometry.DerivedAffinePushforward` proves [Stacks, Tag 08I9] with the ordinary
tensor product in place of `⊗^𝐋` and with `E` a module in degree zero.  Both restrictions are
lifted by one proposition, and `isIso_pullbackPushforwardTensorMap_iff` identifies it: the
invertibility of the projection-formula map at the *source* complex `𝒪_X[0]` and an arbitrary
`K`, which is [Stacks, Tag 08EU] at `E = 𝒪_X[0]`.  That is a statement about arbitrary `K`, not
about `K = 𝒪_Y[0]`, so the base case proved here does not discharge it and the two restrictions
are not lifted; `derivedPushforwardDerivedPullbackIsoOfIsIso` carries it as a hypothesis and
derives the unrestricted form of [Stacks, Tag 08I9] from it.

*The second leg is passed positionally.*  In `isIso_pullbackPushforwardTensorMap_iff` the
invertibility of `Rf_*` of the unit law is handed to `CategoryTheory.isIso_comp_right_iff` as an
explicit argument rather than left to instance search.  It has to be:
`DCAG.DerivedTensor.RingedSite.Modules Y.sheaf` and
`SheafOfModules (structureSheafRing Y)` are the same category carrying two
`Category` instances that are equal but not syntactically so, and instance search matches local
hypotheses only up to reducible unfolding, so it does not find the hypothesis even though it is
in context.

*The unit object is written out.*  `𝒪_Y[0]` appears as
`(DerivedCategory.singleFunctor _ 0).obj (SheafOfModules.unit _)` rather than as
`DCAG.DerivedTensor.RingedSite.unitObject`, which is the same object but indexed by a
`RingedSite`; writing it out keeps this file free of that indexing.

## References

* [Stacks Project, Tag 08EU](https://stacks.math.columbia.edu/tag/08EU)
* [Stacks Project, Tag 0B53](https://stacks.math.columbia.edu/tag/0B53)
* [Stacks Project, Tag 079U](https://stacks.math.columbia.edu/tag/079U)
* [Stacks Project, Tag 08I9](https://stacks.math.columbia.edu/tag/08I9)
* [Stacks Project, Tag 0FPT](https://stacks.math.columbia.edu/tag/0FPT)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.DerivedTensor.RingedSite

open scoped CategoryTheory.Prod

universe u

namespace DCAG.Cohomology.DerivedProjectionFormula

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

attribute [local instance] HasDerivedCategory.standard

variable [HasSheafify (Opens.grothendieckTopology X.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology X.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]
  [HasSheafify (Opens.grothendieckTopology Y.carrier) AddCommGrpCat.{u}]
  [(Opens.grothendieckTopology Y.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}]

/-! ### Invariance under isomorphism in each variable

Every step of the source's dévissage replaces `K` by an isomorphic object, so the first thing
its argument needs is that invertibility of the projection-formula map is a property of the
isomorphism class.  Both statements below are unconditional, and both are pure consequences of
the naturality of the map proved in
`Preliminaries.CohomologyOfSheaves.DerivedPushforward.ProjectionFormula`. -/

/-- If `a.hom ≫ g = f ≫ b.hom` for isomorphisms `a`, `b` and `f` is invertible, so is `g`. -/
private theorem isIso_of_square {C : Type*} [Category C] {A B A' B' : C} (a : A ≅ A')
    (b : B ≅ B') {g : A' ⟶ B'} {f : A ⟶ B} (h : a.hom ≫ g = f ≫ b.hom) [IsIso f] : IsIso g :=
  have : IsIso (f ≫ b.hom) := inferInstance
  IsIso.of_isIso_fac_left h

/-- **Invertibility of the projection-formula map transports along an isomorphism of the target
complex.**  Naturality in `K` exhibits the map at `K'` as the map at `K` conjugated by two
isomorphisms. -/
theorem isIso_projectionFormulaMap_of_iso_right
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    {K K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))}
    (i : K ≅ K') (h : IsIso (projectionFormulaMap f E K)) :
    IsIso (projectionFormulaMap f E K') := by
  exact isIso_of_square
    (((derivedTensorProductFunctor Y.sheaf).obj ((derivedPushforward f).obj E)).mapIso i)
    ((derivedPushforward f).mapIso (((derivedTensorProductFunctor X.sheaf).obj E).mapIso
      ((derivedPullback f).mapIso i))) (projectionFormulaMap_natural_right f E i.hom)

/-- Invertibility of the projection-formula map depends on the target complex only through its
isomorphism class. -/
theorem isIso_projectionFormulaMap_congr_right
    (E : DerivedCategory (SheafOfModules.{u} (structureSheafRing X)))
    {K K' : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))}
    (i : K ≅ K') :
    IsIso (projectionFormulaMap f E K) ↔ IsIso (projectionFormulaMap f E K') :=
  ⟨isIso_projectionFormulaMap_of_iso_right f E i,
    isIso_projectionFormulaMap_of_iso_right f E i.symm⟩

/-- **Invertibility of the projection-formula map transports along an isomorphism of the source
complex.** -/
theorem isIso_projectionFormulaMap_of_iso_left
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : E ≅ E')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y)))
    (h : IsIso (projectionFormulaMap f E K)) :
    IsIso (projectionFormulaMap f E' K) := by
  exact isIso_of_square (((derivedTensorProductFunctor Y.sheaf).mapIso
      ((derivedPushforward f).mapIso e)).app K)
    ((derivedPushforward f).mapIso (((derivedTensorProductFunctor X.sheaf).mapIso e).app
      ((derivedPullback f).obj K))) (projectionFormulaMap_natural_left f e.hom K)

/-- Invertibility of the projection-formula map depends on the source complex only through its
isomorphism class. -/
theorem isIso_projectionFormulaMap_congr_left
    {E E' : DerivedCategory (SheafOfModules.{u} (structureSheafRing X))}
    (e : E ≅ E')
    (K : DerivedCategory (SheafOfModules.{u} (structureSheafRing Y))) :
    IsIso (projectionFormulaMap f E K) ↔ IsIso (projectionFormulaMap f E' K) :=
  ⟨isIso_projectionFormulaMap_of_iso_left f e K,
    isIso_projectionFormulaMap_of_iso_left f e.symm K⟩

/-! ### The base case: the target complex is the structure sheaf -/

/-- The structure sheaf of a ringed space placed in degree zero, as an object of `D(𝒪)`.  This is
`DCAG.DerivedTensor.RingedSite.unitObject` written out, so that this file does not have to
index anything by an `AlgebraicGeometry.RingedSite`. -/
abbrev singleUnit (Z : RingedSpace.{u, u})
    [HasSheafify (Opens.grothendieckTopology Z.carrier) AddCommGrpCat.{u}]
    [(Opens.grothendieckTopology Z.carrier).WEqualsLocallyBijective AddCommGrpCat.{u}] :=
  (DerivedCategory.singleFunctor (Modules Z.sheaf) 0).obj
    (_root_.SheafOfModules.unit (DCAG.SheafOfModules.Tensor.ringSheaf Z.sheaf))

/-! ### What the two restrictions of [Stacks, Tag 08I9] cost

[Stacks, Tag 08I9] is the special case `E = 𝒪_X[0]` of [Stacks, Tag 08EU], as the comments on
its page observe.  The declarations below make that precise: they build the map of
[Stacks, Tag 08I9] out of the projection-formula map at `𝒪_X[0]`, and show that its
invertibility is equivalent to invertibility of the projection-formula map there.  Nothing in
this section is conditional except where a hypothesis is named. -/

end DCAG.Cohomology.DerivedProjectionFormula

end
