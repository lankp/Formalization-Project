/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ClosedImmersion/TopoiBridge/ClosedImmersion.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.EpiLocallySurjective
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardFullyFaithful.PullbackModuleFunctor
public import Preliminaries.ModulesOnSites.Sheaf.RestrictScalarsFullyFaithful
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.RingedSpaceComorphism
import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.TopoiBridge.Basic

/-!
# The direct image of modules along a closed immersion is fully faithful

## Main definitions

* `DCAG.ToposBridge.fullyFaithfulPushforwardModules`: the direct image of modules along a morphism
  of topoi is fully faithful if that of sheaves of sets is and the map of sheaves of rings is
  locally surjective.
* `DCAG.ToposBridge.fullyFaithfulModulePushforward`: the same for a morphism of ringed spaces with
  inducing continuous map.
* `DCAG.ToposBridge.fullyFaithfulSchemeModulesPushforward`: the same for a closed immersion of
  schemes.

## References

* [Stacks Project, Tag 08M3](https://stacks.math.columbia.edu/tag/08M3)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
open DCAG.Sheaves.ToposPushforward DCAG.Sheaves.ToposPullback
open DCAG.Sheaves.PushforwardEssentialImage

universe ww vv uu vv' uu' u

namespace DCAG.ToposBridge

section General

variable {C : Type uu} [Category.{vv} C] {D : Type uu'} [Category.{vv'} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  [J.HasSheafCompose (forget RingCat.{ww})] [K.HasSheafCompose (forget RingCat.{ww})]
  [J.HasSheafCompose (forget AddCommGrpCat.{ww})]
  [K.HasSheafCompose (forget AddCommGrpCat.{ww})]

/-- Let `f` be a morphism of topoi whose direct image of sheaves of sets is fully faithful, and
`α : O' ⟶ f_* O` a locally surjective map of sheaves of rings.  The direct image
`Mod(O) ⥤ Mod(O')` is fully faithful. -/
def fullyFaithfulPushforwardModules
    (f : MorphismOfTopoi (Sheaf J (Type ww)) (Sheaf K (Type ww)))
    (O : Sheaf J RingCat.{ww}) {O' : Sheaf K RingCat.{ww}}
    (α : O' ⟶ pushforwardRingSheaf f O) (hf : f.pushforward.FullyFaithful)
    (hα : Sheaf.IsLocallySurjective α) :
    (pushforwardModules f O α).FullyFaithful :=
  letI := hf.full
  letI := hf.faithful
  letI := hα
  (fullyFaithfulPushforwardModuleFunctor f O).comp
    (DCAG.SheafOfModules.ChangeOfRings.fullyFaithfulOfIsLocallySurjective α)

end General

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- If `𝒪_X ⟶ i_* 𝒪_Z` is locally surjective as a morphism of presheaves of commutative rings, it is
so as a morphism of sheaves of rings. -/
theorem structureSheafHom_isLocallySurjective
    (hi : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    Sheaf.IsLocallySurjective (RingedSpaceModuleAdjunction.structureSheafHom i) := by
  have h : Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier) i.hom.c := hi
  rw [Presheaf.isLocallySurjective_iff_whisker_forget] at h
  change Presheaf.IsLocallySurjective _ _
  rw [Presheaf.isLocallySurjective_iff_whisker_forget]
  exact h

/-- If `𝒪_X ⟶ i_* 𝒪_Z` is locally surjective, so is the map to the direct image along the morphism
of topoi. -/
theorem toposStructureRingMap_isLocallySurjective
    (hi : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    Sheaf.IsLocallySurjective (toposStructureRingMap i) := by
  let _ := structureSheafHom_isLocallySurjective i hi
  let _ : Sheaf.IsLocallySurjective (restrictionRingIso
      (Opens.grothendieckTopology X.carrier) (Opens.grothendieckTopology Z.carrier)
      (Opens.map i.hom.base) (structureSheafRing Z)).inv :=
    Sheaf.isLocallySurjective_of_iso _
  exact Sheaf.isLocallySurjective_comp (RingedSpaceModuleAdjunction.structureSheafHom i)
    (restrictionRingIso (Opens.grothendieckTopology X.carrier)
      (Opens.grothendieckTopology Z.carrier) (Opens.map i.hom.base)
      (structureSheafRing Z)).inv

/-- The direct image of modules along a morphism of ringed spaces with inducing continuous map and
locally surjective `𝒪_X ⟶ i_* 𝒪_Z` is fully faithful. -/
def fullyFaithfulModulePushforward (hemb : Topology.IsInducing i.hom.base)
    (hsurj : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    (RingedSpaceModuleAdjunction.modulePushforward i).FullyFaithful := by
  refine Functor.FullyFaithful.ofIso ?_ (pushforwardModulesIso i)
  exact fullyFaithfulPushforwardModules (morphismOfTopoi i)
    (structureSheafRing Z) (toposStructureRingMap i)
    (fullyFaithfulPushforward i hemb) (toposStructureRingMap_isLocallySurjective i hsurj)

/-- The direct image of modules along a closed immersion of schemes is fully faithful. -/
def fullyFaithfulSchemeModulesPushforward {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] :
    (Scheme.Modules.pushforward i).FullyFaithful :=
  fullyFaithfulModulePushforward i.toLRSHom.toShHom
    (AlgebraicGeometry.IsClosedImmersion.isClosedEmbedding i).isInducing
    (DCAG.ClosedImmersion.isLocallySurjective_c_toShHom i)

/-- The direct image of modules along a closed immersion of schemes is full. -/
instance full_schemeModulesPushforward {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] : (Scheme.Modules.pushforward i).Full :=
  (fullyFaithfulSchemeModulesPushforward i).full

/-- The direct image of modules along a closed immersion of schemes is faithful. -/
instance faithful_schemeModulesPushforward {Z X : Scheme.{u}} (i : Z ⟶ X)
    [AlgebraicGeometry.IsClosedImmersion i] : (Scheme.Modules.pushforward i).Faithful :=
  (fullyFaithfulSchemeModulesPushforward i).faithful

end DCAG.ToposBridge
