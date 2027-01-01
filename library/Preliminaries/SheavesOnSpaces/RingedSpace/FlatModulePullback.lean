/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/RingedSpace/FlatModulePullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.Composition
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.RestrictionToComplement
public import Preliminaries.DerivedCategories.DerivedCategory.SingleDegree
public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.SheavesOfModules.Sheaves.ClosedImmersion.SupportedSectionsOnClosed
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.AbelianPushforwardExact
public import Mathlib.Algebra.Category.ModuleCat.Descent
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.ClosedSubsetPullbackRightExact
public import Preliminaries.CohomologyOfSheaves.SupportedComplexes.InverseImageStalks
public import Preliminaries.SheavesOfModules.RingedSpace.Flat

/-!
# Pullback along a flat morphism of ringed spaces

Let `f : X ⟶ Y` be a flat morphism of ringed spaces.

## Main results

* `RingedSpaceModuleAdjunction.preservesHomology_modulePullback_of_isFlat`,
  `RingedSpaceModuleAdjunction.preservesFiniteLimits_modulePullback_of_isFlat`: the pullback `f^*`
  of sheaves of modules is exact.
* `DCAG.RingedSpace.preservesFiniteLimits_stalkBaseChange_of_isFlatAt`: if `f` is flat at `x`,
  then the base change along `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}` preserves finite limits.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry.SheafOfModules RingedSpaceModuleAdjunction

universe u

namespace DCAG.RingedSpace

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y) (x : X.carrier)

/-- The map on the stalks of the sheaves of rings is flat if and only if the map on the stalks of
the sheaves of commutative rings is. -/
theorem flat_stalkRingMap_iff :
    letI := structureStalkCommRing Y (f.hom.base x)
    letI := structureStalkCommRing X x
    (stalkRingMap f x).hom.Flat ↔ (f.hom.stalkMap x).hom.Flat := by
  let := structureStalkCommRing Y (f.hom.base x)
  let := structureStalkCommRing X x
  let : CommRing ((forget₂ CommRingCat.{u} RingCat.{u}).obj (X.presheaf.stalk x)) :=
    inferInstanceAs (CommRing (X.presheaf.stalk x))
  let : CommRing ((forget₂ CommRingCat.{u} RingCat.{u}).obj
      (Y.presheaf.stalk (f.hom.base x))) :=
    inferInstanceAs (CommRing (Y.presheaf.stalk (f.hom.base x)))
  have key : ((ringStalkCommIso X x).hom.hom).comp (stalkRingMap f x).hom =
      ((f.hom.stalkMap x).hom).comp (ringStalkCommIso Y (f.hom.base x)).hom.hom :=
    congrArg RingCat.Hom.hom (stalkRingMap_comp_ringStalkCommIso f x)
  exact (RingHom.Flat.comp_iff_of_bijective_left
      (ConcreteCategory.bijective_of_isIso (ringStalkCommIso X x).hom)).symm.trans
    ((Eq.to_iff (congrArg RingHom.Flat key)).trans
      (RingHom.Flat.comp_iff_of_bijective_right
        (ConcreteCategory.bijective_of_isIso (ringStalkCommIso Y (f.hom.base x)).hom)))

/-- If `f` is flat at `x`, then the base change along `𝒪_{Y,f(x)} ⟶ 𝒪_{X,x}` preserves finite
limits. -/
theorem preservesFiniteLimits_stalkBaseChange_of_isFlatAt
    (h : AlgebraicGeometry.IsFlatAt f x) :
    PreservesFiniteLimits (stalkBaseChange f x) := by
  let := structureStalkCommRing Y (f.hom.base x)
  let := structureStalkCommRing X x
  exact ModuleCat.preservesFiniteLimits_extendScalars_of_flat
    ((flat_stalkRingMap_iff f x).mpr h)

end DCAG.RingedSpace

namespace RingedSpaceModuleAdjunction

variable {X Y : AlgebraicGeometry.RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The pullback of sheaves of modules along a flat morphism preserves monomorphisms. -/
theorem preservesMonomorphisms_modulePullback_of_isFlat
    (h : AlgebraicGeometry.IsFlat f) :
    (modulePullback f).PreservesMonomorphisms := by
  refine ⟨fun {A B} g _ ↦ mono_of_stalk_mono _ _ fun x ↦ ?_⟩
  have := DCAG.RingedSpace.preservesFiniteLimits_stalkBaseChange_of_isFlatAt f x (h x)
  have : (AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing Y)
      (f.hom.base x)).PreservesMonomorphisms :=
    inferInstance
  have : (DCAG.RingedSpace.stalkBaseChange f x).PreservesMonomorphisms :=
    inferInstance
  have : (modulePullback f ⋙
      AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X)
        x).PreservesMonomorphisms :=
    Functor.PreservesMonomorphisms.of_iso
      (DCAG.RingedSpace.stalkModulePullbackFunctorIso f x).symm
  exact (modulePullback f ⋙
    AlgebraicGeometry.SheafOfModules.stalkFunctor (structureSheafRing X) x).map_mono g

/-- The pullback of sheaves of modules along a flat morphism preserves homology. -/
theorem preservesHomology_modulePullback_of_isFlat
    (h : AlgebraicGeometry.IsFlat f) :
    (modulePullback f).PreservesHomology := by
  have := preservesMonomorphisms_modulePullback_of_isFlat f h
  have : PreservesColimits (modulePullback f) := preservesColimits_modulePullback f
  have : ∀ {A B : _root_.SheafOfModules.{u} (structureSheafRing Y)} (u : A ⟶ B),
      PreservesColimit (parallelPair u 0) (modulePullback f) := fun _ ↦ inferInstance
  exact Functor.preservesHomology_of_preservesMonos_and_cokernels _

/-- The pullback of sheaves of modules along a flat morphism preserves finite limits. -/
@[stacks 02N4 "left exactness"]
theorem preservesFiniteLimits_modulePullback_of_isFlat
    (h : AlgebraicGeometry.IsFlat f) :
    PreservesFiniteLimits (modulePullback f) := by
  have := preservesHomology_modulePullback_of_isFlat f h
  exact Functor.preservesFiniteLimits_of_preservesHomology _

end RingedSpaceModuleAdjunction
