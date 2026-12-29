/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackMonoidalSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.PullbackMonoidal
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of sheaves of modules along a morphism of ringed spaces is monoidal

Let `f : X ⟶ Y` be a morphism of ringed spaces.
`Preliminaries.ModulesOnSites.Sheaf.PullbackMonoidal` proves that the
**presheaf**-level
module pullback is a strong monoidal functor, with full coherence, and that its tensorator is the
presheaf-level comparison of Tag 01CD. This file lifts that statement to **sheaves** of modules:
`DCAG.PullbackMonoidalSheaf.pullbackMonoidal` equips
`RingedSpaceModuleAdjunction.modulePullback f` with a `CategoryTheory.Functor.Monoidal` structure
for the monoidal structure `DCAG.SheafOfModules.monoidalCategory` on each side.

The lift is one application of `CategoryTheory.Localization.Monoidal.functorMonoidalOfComp`: the
monoidal structure on sheaves of modules *is* the localization of the objectwise monoidal
structure on presheaves of modules along sheafification, so a functor out of it is monoidal as
soon as its composite with sheafification is, and Mathlib's
`SheafOfModules.sheafificationCompPullback` is exactly the required lifting isomorphism
`sheafification ⋙ f^* ≅ f^*_pre ⋙ sheafification`.

As a consequence, **Stacks Tag 0B8L**: the pullback of an invertible sheaf of modules is
invertible. With `f^*` monoidal this is `CategoryTheory.MonoidalCategory.IsInvertible.map` together
with the agreement of the two notions of invertibility
(`DCAG.SheafOfModules.isInvertible_iff_monoidalIsInvertible`), and nothing else.

## Main definitions

* `DCAG.PullbackMonoidalSheaf.sheafifyFunctor`, `localIso`, `sheafifyUnitIso`,
  `monoidalCategory`, `sheafifyFunctorMonoidal` and `isLocalization`: the data of
  `Preliminaries.ModulesOnSites.Sheaf.Monoidal` at a ringed space. Each is a one-step
  instantiation of the corresponding declaration there, retyped over
  `DCAG.RingedSpace.structureRingSheaf`; see the implementation notes for why the retyping is
  forced.
* `DCAG.PullbackMonoidalSheaf.sheafifiedPresheafPullback` and
  `sheafifiedPresheafPullbackMonoidal`: the presheaf-level pullback followed by sheafification,
  monoidal as a composite of two monoidal functors.
* `DCAG.PullbackMonoidalSheaf.liftingIso` and `lifting`: Mathlib's
  `SheafOfModules.sheafificationCompPullback`, retyped, and the
  `CategoryTheory.Localization.Lifting` instance it provides.
* `DCAG.PullbackMonoidalSheaf.pullbackMonoidal`: **the pullback of sheaves of modules along a
  morphism of ringed spaces is a monoidal functor.**

## Main results

* `DCAG.PullbackMonoidalSheaf.isInvertible_pullbackFunctor_obj`: **Stacks Tag 0B8L**, the
  pullback of an invertible sheaf of modules is invertible.

## Implementation notes

**Where the canonicity claim lands, and where it does not.** The two results above pin the sheaf
tensorator to a composite whose only non-formal ingredient is
`DCAG.PullbackTensor.pullbackTensorIso`, the **presheaf**-level 01CD comparison. They do **not**
identify it with `DCAG.RingedSpace.comparison`, the sheaf-level comparison that carries
`@[stacks 01CD]`. That identification is a separate statement and is not proved here: it is the
sheaf-level analogue of `DCAG.PullbackTensor.pullbackTensorSheafObjIso_hom_eq_comparison`, and
proving it would need the action on local sections of
`CategoryTheory.Localization.Monoidal.μ` and of `DCAG.SheafOfModules.tensorObjIso`, neither of
which is available — the localized monoidal structure has no sectionwise formulas, as the
implementation notes of `Preliminaries.ModulesOnSites.Sheaf.Monoidal` record. So the
honest statement is: what is built here is *a* monoidal structure on `f^*` whose tensorator is
assembled from the canonical presheaf-level comparison, not one whose tensorator is provably
`DCAG.RingedSpace.comparison`. Tag 0B8L does not need the stronger statement, because
invertibility is a proposition and `IsInvertible.map` holds for any monoidal structure.

**No new tensor product and no new monoidal structure.** Every monoidal structure used already
existed: Mathlib's `PresheafOfModules.monoidalCategory` at the presheaf level, and
`DCAG.SheafOfModules.monoidalCategory` at the sheaf level. The declarations `monoidalCategory`,
`sheafifyFunctorMonoidal` and `isLocalization` below are *the same terms* under new names, not
parallel constructions: each is defined by `:=` from the corresponding declaration of
`Preliminaries.ModulesOnSites.Sheaf.Monoidal`, so they are definitionally equal to it
and nothing can diverge.

**Why the retyping is forced.** `DCAG.SheafOfModules.monoidalCategory` and its companions are
indexed by a presheaf of commutative rings `𝒪` together with a proof that
`𝒪 ⋙ forget₂ CommRingCat RingCat` is a sheaf, and their statements mention the sheaf of rings in
the spelling `DCAG.SheafOfModules.TensorSheafification.structureSheaf 𝒪 h𝒪`. The ringed-space
pullback `RingedSpaceModuleAdjunction.modulePullback` is indexed instead by
`DCAG.RingedSpace.structureRingSheaf X`, i.e. by `CategoryTheory.Sheaf.toRingCat` of the
structure sheaf. The two are equal by `rfl` (`structureSheaf_eq` below) but not syntactically
equal, and the discrimination-tree key of an instance built at one spelling does not match a goal
written in the other, so instance search finds nothing: with
`attribute [local instance] DCAG.SheafOfModules.monoidalCategory` the goal
`MonoidalCategory (SheafOfModules (DCAG.RingedSpace.structureRingSheaf Z))` fails. Naming each
instance once, at the `structureRingSheaf` spelling, and letting the defeq check of `:=` cross the
boundary, is what makes the chain elaborate. This is the "three instances are restated here to
short-circuit instance search" discipline of
`Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.PullbackAlgebraIso` and the
"ascribe the type, do not
rewrite" discipline of `...PullbackMonoidal`; no limit is raised anywhere.

For the same reason `sheafifyFunctor`, `sheafifiedPresheafPullback` and `liftingIso` carry an
**ascribed** type rather than inheriting the type of their right-hand side. Without the ascription
on `sheafifyFunctor` the goal `(sheafifyFunctor Z).IsLocalization (localIso Z)` is sought at the
other spelling and fails; with it, the tensor notation `⊗ₘ` in `pullbackMonoidal_mu` resolves
against `monoidalCategory`.

**Universes.** Everything is at a single universe `u`. That is forced by
`RingedSpaceModuleAdjunction.modulePullback`, which exists only for `RingedSpace.{u, u}` with
modules in `u`, and by Mathlib's monoidal structure on presheaves of modules, which is declared
only for `PresheafOfModules.{u}` over a ring presheaf `𝒪 ⋙ forget₂ CommRingCat.{u} RingCat.{u}`.
Nothing is narrowed relative to the imported files.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization AlgebraicGeometry TopologicalSpace
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.PullbackMonoidalSheaf

/-! ### The data of the localized monoidal structure, at a ringed space -/

/-- Sheafification of presheaves of `𝒪_Z`-modules, with its target spelled over
`DCAG.RingedSpace.structureRingSheaf`, which is the spelling the ringed-space pullback uses. -/
@[sga "4 IV 12.4" "A-module structure on aM"]
noncomputable abbrev sheafifyFunctor (Z : RingedSpace.{u, u}) :
    PresheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      Z.presheaf) ⥤
      SheafOfModules.{u} (structureRingSheaf Z) :=
  DCAG.SheafOfModules.sheafifyFunctor Z.presheaf (structureSheafRing Z).property

/-- The class of morphisms of presheaves of `𝒪_Z`-modules inverted by sheafification. -/
abbrev localIso (Z : RingedSpace.{u, u}) :
    MorphismProperty (PresheafOfModules.{u}
      (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf Z.presheaf)) :=
  DCAG.SheafOfModules.localIso (J := Opens.grothendieckTopology Z.carrier) Z.presheaf

/-- Sheafification is the localization functor at the local isomorphisms, as a one-step
instantiation at the spelling used here. -/
instance isLocalization (Z : RingedSpace.{u, u}) :
    (sheafifyFunctor Z).IsLocalization (localIso Z) :=
  DCAG.SheafOfModules.isLocalization_sheafify Z.presheaf (structureSheafRing Z).property

/-- The sheafification of the presheaf tensor unit is `SheafOfModules.unit`, as a one-step
instantiation at the spelling used here. This is the preferred unit object of the localized
monoidal structure. -/
noncomputable abbrev sheafifyUnitIso (Z : RingedSpace.{u, u}) :
    (sheafifyFunctor Z).obj
        (𝟙_ (PresheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
          Z.presheaf))) ≅
      SheafOfModules.unit (structureRingSheaf Z) :=
  DCAG.SheafOfModules.sheafifyUnitIso Z.presheaf (structureSheafRing Z).property

/-- The monoidal structure on sheaves of `𝒪_Z`-modules of
`Preliminaries.ModulesOnSites.Sheaf.Monoidal`, as a one-step instantiation at the
spelling used here. It is the same term, not a second monoidal structure. -/
@[instance_reducible]
noncomputable def monoidalCategory (Z : RingedSpace.{u, u}) :
    MonoidalCategory (SheafOfModules.{u} (structureRingSheaf Z)) :=
  DCAG.SheafOfModules.monoidalCategory Z.presheaf (structureSheafRing Z).property

attribute [local instance] monoidalCategory

/-- Sheafification of presheaves of modules is a monoidal functor, as a one-step instantiation at
the spelling used here. -/
@[instance_reducible]
noncomputable def sheafifyFunctorMonoidal (Z : RingedSpace.{u, u}) :
    (sheafifyFunctor Z).Monoidal :=
  DCAG.SheafOfModules.sheafifyFunctor_monoidal Z.presheaf (structureSheafRing Z).property

attribute [local instance] sheafifyFunctorMonoidal

/-! ### The presheaf-level pullback followed by sheafification -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The presheaf-level pullback of modules along `f`, followed by sheafification on the target
site. This is the functor that `sheafification ⋙ f^*` lifts. -/
noncomputable abbrev sheafifiedPresheafPullback :
    PresheafOfModules.{u} (DCAG.SheafOfModules.TensorSheafification.structureRingPresheaf
      Y.presheaf) ⥤
      SheafOfModules.{u} (structureRingSheaf X) :=
  PresheafOfModules.pullback.{u} (DCAG.PullbackMonoidal.structurePresheafHom f) ⋙
    sheafifyFunctor X

/-- The presheaf-level pullback followed by sheafification is monoidal, as a composite of the
monoidal functor `DCAG.PullbackMonoidal.presheafPullbackMonoidal` with the monoidal localization
functor on the target site. -/
@[instance_reducible]
noncomputable def sheafifiedPresheafPullbackMonoidal :
    (sheafifiedPresheafPullback f).Monoidal :=
  letI := DCAG.PullbackMonoidal.presheafPullbackMonoidal f
  inferInstance

attribute [local instance] sheafifiedPresheafPullbackMonoidal

/-- **Pullback of modules commutes with sheafification**, Mathlib's
`SheafOfModules.sheafificationCompPullback`, retyped so that both sides are spelled with the
functors named in this file. This is the lifting isomorphism of the localization. -/
noncomputable abbrev liftingIso :
    sheafifyFunctor Y ⋙ pullbackFunctor f ≅ sheafifiedPresheafPullback f :=
  SheafOfModules.sheafificationCompPullback.{u} (structureSheafHom f)

/-- The sheaf-level pullback lifts the presheaf-level pullback followed by sheafification, along
sheafification on the source site. -/
noncomputable instance lifting :
    Localization.Lifting (sheafifyFunctor Y) (localIso Y) (sheafifiedPresheafPullback f)
      (pullbackFunctor f) :=
  ⟨liftingIso f⟩

/-! ### The pullback of sheaves of modules is monoidal -/

/-- **The pullback of sheaves of modules along a morphism of ringed spaces is a monoidal
functor**, for the monoidal structure `DCAG.SheafOfModules.monoidalCategory` on each side.

The monoidal structure on sheaves of modules is the localization of the objectwise one on
presheaves of modules along sheafification, so this follows from monoidality of the
presheaf-level pullback by
`CategoryTheory.Localization.Monoidal.functorMonoidalOfComp`. -/
@[instance_reducible, ega "0 4.3.4" "partial"]
noncomputable def pullbackMonoidal : (pullbackFunctor f).Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp (sheafifyFunctor Y) (localIso Y)
    (pullbackFunctor f) (sheafifiedPresheafPullback f)

/-! ### Stacks 0B8L -/

/-- The pullback of an invertible sheaf of modules along a morphism of ringed spaces is
invertible, at the `(structureSheafRing _).property` spelling of the sheaf condition.

With `f^*` monoidal this is `CategoryTheory.MonoidalCategory.IsInvertible.map` — a monoidal functor
preserves invertible objects, the observation Stacks makes just after Tag 0FFN — read through the
agreement of the two notions of invertibility,
`DCAG.SheafOfModules.isInvertible_iff_monoidalIsInvertible` (Tags 0FFM and 0FFN).

This is `DCAG.RingedSpace.modulePullback_isInvertible` with `pullbackFunctor` and the sheaf
condition written out (`pullbackFunctor` is an `abbrev` for `modulePullback`, and
`structureRingSheaf X = structureSheafRing X` by `rfl`), registered as an `instance` at this
spelling of the sheaf condition. -/
@[instance]
theorem isInvertible_pullbackFunctor_obj (L : SheafOfModules.{u} (structureRingSheaf Y))
    [DCAG.SheafOfModules.IsInvertible Y.presheaf (structureSheafRing Y).property L] :
    DCAG.SheafOfModules.IsInvertible X.presheaf (structureSheafRing X).property
      ((pullbackFunctor f).obj L) :=
  let := pullbackMonoidal f
  DCAG.SheafOfModules.isInvertible_of_monoidalIsInvertible X.presheaf
    (structureSheafRing X).property
    (MonoidalCategory.IsInvertible.map (pullbackFunctor f)
      ((DCAG.SheafOfModules.isInvertible_iff_monoidalIsInvertible Y.presheaf
        (structureSheafRing Y).property L).mp inferInstance))

end DCAG.PullbackMonoidalSheaf

end
