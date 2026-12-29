/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/KFlat/PullbackStalkComplexes.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.KFlat.PullbackOnRingedSpaces
public import Preliminaries.SheavesOnSpaces.RingedSpace.StalkModulePullback

/-!
# Discharging the Stacks 0098 hypothesis of Stacks 06YC

`DCAG.SheafOfModules.KFlatPullback.kFlat_pullback_of_pullbackStalkComplexes` — the pullback of a
K-flat complex of sheaves
  of modules along a
morphism of ringed spaces is K-flat — carries two hypotheses,
  `DCAG.SheafOfModules.KFlatPullback.StalkCriterion`
(Stacks 06YB) and `DCAG.SheafOfModules.KFlatPullback.PullbackStalkComplexes` (the complex-level
  form of
Stacks 0098). The second is proved: it is
`DCAG.RingedSpace.stalkModulePullbackComplexIso` at the complex shape `ComplexShape.up ℤ`,
evaluated at the complex.

This file is the join of the two developments, and nothing more. Its single theorem
`DCAG.SheafOfModules.KFlatPullback.pullbackStalkComplexes` has no hypotheses, and the two
  corollaries restate
Stacks 06YC with only Stacks 06YB left to supply.

## Main results

* `DCAG.SheafOfModules.KFlatPullback.pullbackStalkComplexes`: `PullbackStalkComplexes`,
  unconditionally.
* `DCAG.SheafOfModules.KFlatPullback.kFlat_pullback_of_stalkCriterion`: **Stacks 06YC** granted
  Stacks 06YB alone.
* `DCAG.SheafOfModules.KFlatPullback.kFlat_modulePullback_of_stalkCriterion`: the same at the
  retyped pullback
  functor `DCAG.KFlat.modulePullback`.

## Implementation notes

The ring map asked for existentially by `exists_extendStalk_iso` is supplied by the germ map
`DCAG.RingedSpace.stalkRingMap f x : 𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`, which is the one in the source;
because the hypothesis only asks that *some* ring map work, no compatibility clause arises.

The two sides reach the stalk ring and its commutativity by different routes, and the single
thing this discharge turns on is that the routes agree definitionally:

* the sheaf of rings. `StalkModulePullback` is stated over
  `structureSheafRing Y`, `PullbackKFlat` over
  `DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf`. The former is a `def` whose body is the latter,
    so the two
  are equal by `rfl` but the equality is invisible to `rw`, to `refine` and to instance search.
  Nothing here needs a bridge, because the whole proof is one term in `exact` position, where
  the elaborator checks the definitional equality at default transparency instead of searching
  for it. That is why the proof is a structure instance with term-mode fields and not a tactic
  block.
* commutativity of the stalk ring. `StalkModulePullback.structureStalkCommRing` and
  `DCAG.StalkTensor.commRing_stalk_ringSheaf` are two separate `CommRing` structures on
  the same carrier. They agree: each takes its `Ring` field from the one the `RingCat` object
  already carries, and the remaining field `mul_comm` is a `Prop`, hence proof-irrelevant. So
  `DCAG.RingedSpace.stalkBaseChange f x` and `ModuleCat.extendScalars (stalkRingMap f x).hom`
  at the instances `DCAG.SheafOfModules.KFlatPullback.extendStalk` resolves are the same functor,
    and the
  `Functor.Additive` arguments of the two `mapHomologicalComplex` applications — one
  `DCAG.RingedSpace.stalkBaseChange_additive`, one seated by `letI` inside
  `CochainComplex.extendScalarsLarge` — are likewise proof-irrelevant.

Both crossings are checked by the elaborator, and the theorem's axiom list is
`[propext, Classical.choice, Quot.sound]`.

## References

* [Stacks Project, Tag 0098](https://stacks.math.columbia.edu/tag/0098)
* [Stacks Project, Tag 06YB](https://stacks.math.columbia.edu/tag/06YB)
* [Stacks Project, Tag 06YC](https://stacks.math.columbia.edu/tag/06YC)
-/

@[expose] public section

open CategoryTheory AlgebraicGeometry TopologicalSpace

universe u

noncomputable section

namespace DCAG.SheafOfModules.KFlatPullback

/-- **The complex-level form of Stacks 0098, no longer a hypothesis.** For a morphism of ringed
spaces `f : X ⟶ Y`, a point `x` of `X` and a complex `M` of `𝒪_Y`-modules, the stalk complex of
the degreewise pullback `f^*M` at `x` is an extension of scalars of the stalk complex of `M` at
`f(x)`, along the germ map `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}`.

This is `DCAG.RingedSpace.stalkModulePullbackComplexIso` at `ComplexShape.up ℤ`, evaluated at
`M`, with `DCAG.RingedSpace.stalkRingMap f x` as the ring map the hypothesis asks to exist. -/
theorem pullbackStalkComplexes : PullbackStalkComplexes.{u} where
  exists_extendStalk_iso f x M :=
    ⟨(DCAG.RingedSpace.stalkRingMap f x).hom,
      ⟨(DCAG.RingedSpace.stalkModulePullbackComplexIso f x (ComplexShape.up ℤ)).app M⟩⟩

/-- **Stacks 06YC granted Stacks 06YB alone.** The degreewise pullback of a K-flat complex of
`𝒪_Y`-modules along a morphism of ringed spaces is a K-flat complex of `𝒪_X`-modules. This is
`kFlat_pullback_of_pullbackStalkComplexes` with its Stacks 0098 hypothesis discharged by
`pullbackStalkComplexes`. -/
theorem kFlat_pullback_of_stalkCriterion (hYB : StalkCriterion.{u})
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : CochainComplex (SheafOfModules.{u} (DCAG.SheafOfModules.Tensor.ringSheaf Y.sheaf)) ℤ)
    (hK : DCAG.SheafOfModules.IsKFlat Y.sheaf K) :
    DCAG.SheafOfModules.IsKFlat X.sheaf
      (((RingedSpaceModuleAdjunction.modulePullback f).mapHomologicalComplex
        (ComplexShape.up ℤ)).obj K) :=
  kFlat_pullback_of_pullbackStalkComplexes hYB pullbackStalkComplexes f K hK

/-- `kFlat_pullback_of_stalkCriterion` in the shape
`AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.PullbackPreservesKFlat.kFlat_pullback` consumes:
  the pullback functor is the retyping
`DCAG.KFlat.modulePullback` and K-flatness is
  `AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat`. -/
theorem kFlat_modulePullback_of_stalkCriterion (hYB : StalkCriterion.{u})
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) (hK :
      AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat Y K) :
    AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.KFlat X (((DCAG.KFlat.modulePullback
      f).mapHomologicalComplex
      (ComplexShape.up ℤ)).obj K) :=
  kFlat_modulePullback_of_pullbackStalkComplexes hYB pullbackStalkComplexes f K hK

end DCAG.SheafOfModules.KFlatPullback

end

end
