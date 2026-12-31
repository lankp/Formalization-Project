/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/RingedSpaceComorphism.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# The morphism of ringed spaces of a closed immersion of schemes

Let `i : Z ⟶ X` be a closed immersion of schemes.

## Main results

* `DCAG.ClosedImmersion.isClosedEmbedding_base_toShHom`: `i` is a closed embedding of spaces.
* `DCAG.ClosedImmersion.isLocallySurjective_c_toShHom`: `𝒪_X ⟶ i_* 𝒪_Z` is surjective.
* `DCAG.ClosedImmersion.epi_unitToPushforwardObjUnit_structureSheafHom`: it is an epimorphism of
  sheaves of modules.

## References

* [Stacks Project, Tag 0E2K](https://stacks.math.columbia.edu/tag/0E2K)
* [Stacks Project, Tag 00AE](https://stacks.math.columbia.edu/tag/00AE)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopCat

universe u

namespace DCAG.ClosedImmersion

/-- A closed immersion of schemes is a closed embedding of spaces, as a morphism of presheafed
spaces. -/
theorem isClosedEmbedding_base_toShHom {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    Topology.IsClosedEmbedding
      (((SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map
        i.toLRSHom.toShHom).base) :=
  AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i

/-- For a closed immersion of schemes `i : Z ⟶ X`, the morphism of sheaves of rings
`𝒪_X ⟶ i_* 𝒪_Z` is locally surjective. -/
theorem isLocallySurjective_c_toShHom {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    TopCat.Presheaf.IsLocallySurjective
      (((SheafedSpace.forgetToPresheafedSpace (C := CommRingCat)).map
        i.toLRSHom.toShHom).c) := by
  rw [TopCat.Presheaf.locally_surjective_iff_surjective_on_stalks]
  intro x
  by_cases hx : x ∈ Set.range (ConcreteCategory.hom i.base)
  · obtain ⟨z, rfl⟩ := hx
    have key : Function.Surjective
        (⇑(ConcreteCategory.hom
            (Z.presheaf.stalkPushforward CommRingCat i.toLRSHom.toShHom.hom.base z)) ∘
          ⇑(ConcreteCategory.hom
            ((TopCat.Presheaf.stalkFunctor CommRingCat (i.base z)).map
              i.toLRSHom.toShHom.hom.c))) :=
      i.stalkMap_surjective z
    have hiso : IsIso (Z.presheaf.stalkPushforward CommRingCat
        i.toLRSHom.toShHom.hom.base z) :=
      TopCat.Presheaf.stalkPushforward.stalkPushforward_iso_of_isInducing _
        (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i).isInducing _ _
    exact key.of_comp_left (ConcreteCategory.bijective_of_isIso _).1
  · have hterm := ClosedImmersionSheaves.isTerminalStalkPushforwardOfNotMemRange
      i.toLRSHom.toShHom.hom.base Z.toSheafedSpace.IsSheaf
      (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i) x hx
    have hss := CommRingCat.subsingleton_of_isTerminal hterm
    exact fun _ ↦ ⟨0, hss.elim _ _⟩

/-- For a closed immersion of schemes `i : Z ⟶ X`, the morphism `𝒪_X ⟶ i_* 𝒪_Z` is an epimorphism
of sheaves of `𝒪_X`-modules. -/
theorem epi_unitToPushforwardObjUnit_structureSheafHom {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    Epi (_root_.SheafOfModules.unitToPushforwardObjUnit
      (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)) := by
  set R := structureSheafRing X.toRingedSpace
  set h := _root_.SheafOfModules.unitToPushforwardObjUnit
    (RingedSpaceModuleAdjunction.structureSheafHom i.toLRSHom.toShHom)
  have hloc := isLocallySurjective_c_toShHom i
  have hlocAb : Presheaf.IsLocallySurjective
      (Opens.grothendieckTopology X.carrier)
      ((_root_.SheafOfModules.toSheaf R).map h).hom := by
    constructor
    intro U s x hx
    obtain ⟨V, f, ⟨a, ha⟩, hxV⟩ := hloc.imageSieve_mem s x hx
    refine ⟨V, f, ⟨a, ?_⟩, hxV⟩
    change h.val.app (Opposite.op V) a = _ at ha
    convert ha using 1
    rfl
  have : Sheaf.IsLocallySurjective ((_root_.SheafOfModules.toSheaf R).map h) := hlocAb
  exact (_root_.SheafOfModules.toSheaf R).epi_of_epi_map
    (show Epi ((_root_.SheafOfModules.toSheaf R).map h) by infer_instance)

end DCAG.ClosedImmersion
