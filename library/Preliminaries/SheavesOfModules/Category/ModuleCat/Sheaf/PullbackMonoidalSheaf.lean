/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/PullbackMonoidalSheaf.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SymmetricPowerSheafification
public import Mathlib.CategoryTheory.Localization.Monoidal.Functor
public import Mathlib.Algebra.Category.ModuleCat.Presheaf.PushforwardZeroMonoidal
public import Preliminaries.ModulesOnSites.Sheaf.InvertibleEquivalence
public import Preliminaries.ModulesOnSites.Sheaf.PullbackMonoidal
public import Preliminaries.Tags.StacksAttribute

/-!
# The pullback of sheaves of modules along a morphism of ringed spaces is monoidal

## Main definitions

* `DCAG.PullbackMonoidalSheaf.sheafifyFunctor`: sheafification of presheaves of `𝒪_Z`-modules.
* `DCAG.PullbackMonoidalSheaf.localIso`: the class of morphisms of presheaves of `𝒪_Z`-modules
  inverted by sheafification.
* `DCAG.PullbackMonoidalSheaf.sheafifyUnitIso`: the sheafification of the presheaf tensor unit is
  `SheafOfModules.unit`.
* `DCAG.PullbackMonoidalSheaf.monoidalCategory`: the monoidal structure on sheaves of `𝒪_Z`-modules.
* `DCAG.PullbackMonoidalSheaf.sheafifyFunctorMonoidal`: sheafification of presheaves of modules is a
  monoidal functor.
* `DCAG.PullbackMonoidalSheaf.sheafifiedPresheafPullback`: the presheaf-level pullback of modules
  along `f`, followed by sheafification on the target site.
* `DCAG.PullbackMonoidalSheaf.sheafifiedPresheafPullbackMonoidal`: the presheaf-level pullback
  followed by sheafification is monoidal, as a composite of the monoidal functor
  `DCAG.PullbackMonoidal.presheafPullbackMonoidal` with the monoidal localization functor on the
  target site.
* `DCAG.PullbackMonoidalSheaf.liftingIso`: Pullback of modules commutes with sheafification.
* `DCAG.PullbackMonoidalSheaf.pullbackMonoidal`: the pullback of sheaves of modules along a morphism
  of ringed spaces is a monoidal functor, for the monoidal structure
  `DCAG.SheafOfModules.monoidalCategory` on each side.

## Main results

* `DCAG.PullbackMonoidalSheaf.isLocalization`: sheafification is the localization functor at the
  local isomorphisms.
* `DCAG.PullbackMonoidalSheaf.lifting`: the sheaf-level pullback lifts the presheaf-level pullback
  followed by sheafification, along sheafification on the source site.
* `DCAG.PullbackMonoidalSheaf.isInvertible_pullbackFunctor_obj`: the pullback of an invertible sheaf
  of modules along a morphism of ringed spaces is invertible.

## References

* [Stacks Project, Tag 0B8L](https://stacks.math.columbia.edu/tag/0B8L)
* [Stacks Project, Tag 01CD](https://stacks.math.columbia.edu/tag/01CD)
* [Stacks Project, Tag 01CA](https://stacks.math.columbia.edu/tag/01CA)
* [Stacks Project, Tag 0FFN](https://stacks.math.columbia.edu/tag/0FFN)
-/

@[expose] public section

open CategoryTheory MonoidalCategory Localization AlgebraicGeometry TopologicalSpace
open DCAG (ringPresheaf)
open RingedSpaceModuleAdjunction DCAG.RingedSpace

universe u

namespace DCAG.PullbackMonoidalSheaf

/-! ### The data of the localized monoidal structure, at a ringed space -/

/-- Sheafification of presheaves of `𝒪_Z`-modules. -/
@[sga "4 IV 12.4" "A-module structure on aM"]
noncomputable abbrev sheafifyFunctor (Z : RingedSpace.{u, u}) :
    PresheafOfModules.{u} (ringPresheaf
      Z.presheaf) ⥤
      SheafOfModules.{u} (structureRingSheaf Z) :=
  DCAG.SheafOfModules.sheafifyFunctor Z.presheaf (structureSheafRing Z).property

/-- The class of morphisms of presheaves of `𝒪_Z`-modules inverted by sheafification. -/
abbrev localIso (Z : RingedSpace.{u, u}) :
    MorphismProperty (PresheafOfModules.{u}
      (ringPresheaf Z.presheaf)) :=
  DCAG.SheafOfModules.localIso (J := Opens.grothendieckTopology Z.carrier) Z.presheaf

/-- Sheafification is the localization functor at the local isomorphisms. -/
instance isLocalization (Z : RingedSpace.{u, u}) :
    (sheafifyFunctor Z).IsLocalization (localIso Z) :=
  DCAG.SheafOfModules.isLocalization_sheafify Z.presheaf (structureSheafRing Z).property

/-- The sheafification of the presheaf tensor unit is `SheafOfModules.unit`. -/
noncomputable abbrev sheafifyUnitIso (Z : RingedSpace.{u, u}) :
    (sheafifyFunctor Z).obj
        (𝟙_ (PresheafOfModules.{u} (ringPresheaf
          Z.presheaf))) ≅
      SheafOfModules.unit (structureRingSheaf Z) :=
  DCAG.SheafOfModules.sheafifyUnitIso Z.presheaf (structureSheafRing Z).property

/-- The monoidal structure on sheaves of `𝒪_Z`-modules. -/
@[instance_reducible]
noncomputable def monoidalCategory (Z : RingedSpace.{u, u}) :
    MonoidalCategory (SheafOfModules.{u} (structureRingSheaf Z)) :=
  DCAG.SheafOfModules.monoidalCategory Z.presheaf (structureSheafRing Z).property

attribute [local instance] monoidalCategory

/-- Sheafification of presheaves of modules is a monoidal functor. -/
@[instance_reducible]
noncomputable def sheafifyFunctorMonoidal (Z : RingedSpace.{u, u}) :
    (sheafifyFunctor Z).Monoidal :=
  DCAG.SheafOfModules.instMonoidalSheafifyFunctor Z.presheaf (structureSheafRing Z).property

attribute [local instance] sheafifyFunctorMonoidal

/-! ### The presheaf-level pullback followed by sheafification -/

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The presheaf-level pullback of modules along `f`, followed by sheafification on the target site.
-/
noncomputable abbrev sheafifiedPresheafPullback :
    PresheafOfModules.{u} (ringPresheaf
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

/-- Pullback of modules commutes with sheafification. -/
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

/-- The pullback of sheaves of modules along a morphism of ringed spaces is a monoidal functor, for
the monoidal structure `DCAG.SheafOfModules.monoidalCategory` on each side. -/
@[instance_reducible, ega "0 4.3.4" "partial"]
noncomputable def pullbackMonoidal : (pullbackFunctor f).Monoidal :=
  Localization.Monoidal.functorMonoidalOfComp (sheafifyFunctor Y) (localIso Y)
    (pullbackFunctor f) (sheafifiedPresheafPullback f)

/-! ### Pullbacks of invertible modules -/

/-- The pullback of an invertible sheaf of modules along a morphism of ringed spaces is invertible.
-/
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
