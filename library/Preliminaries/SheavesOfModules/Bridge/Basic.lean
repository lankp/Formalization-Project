/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Bridge/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.SheavesOnSpaces.ClosedImmersion.Pushforward
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace

/-!
# Direct images of modules along closed immersions of ringed spaces

A closed immersion of ringed spaces is a closed embedding whose homomorphism `𝒪_X ⟶ i_* 𝒪_Z` is
locally surjective.

## Main results

* `DCAG.ClosedImmersionPushforward.modulePushforward_fullyFaithful`: the direct image of modules
  along a closed immersion of ringed spaces is fully faithful.
* `DCAG.ClosedImmersionPushforward.modulePushforward_full`: the direct image of modules along a
  closed immersion of ringed spaces is full.
* `DCAG.ClosedImmersionPushforward.modulePushforward_faithful`: the direct image of modules along a
  closed immersion of ringed spaces is faithful.

## References

* [Stacks Project, Tag 08KS](https://stacks.math.columbia.edu/tag/08KS)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Functor Opposite TopologicalSpace
open RingedSpaceModuleAdjunction

universe u

namespace DCAG.ClosedImmersionPushforward

/-- If `i` induces the topology of `Z`, then the direct image of presheaves of modules, over the
direct image of the rings, is full. -/
private lemma pushforward₀_full_of_isInducing
    {X Z : TopCat.{u}} (i : Z ⟶ X)
    (hi : Topology.IsInducing (ConcreteCategory.hom i))
    (R : (Opens Z)ᵒᵖ ⥤ RingCat.{u})
    (M N : PresheafOfModules.{u} R)
    (g : (PresheafOfModules.pushforward₀ (Opens.map i) R).obj M ⟶
      (PresheafOfModules.pushforward₀ (Opens.map i) R).obj N) :
    ∃ h : M ⟶ N, (PresheafOfModules.pushforward₀ (Opens.map i) R).map h = g := by
  let ff := ClosedImmersionSheaves.presheafPushforwardFullyFaithful
    (C := AddCommGrpCat.{u}) hi
  let gAb : (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).obj M.presheaf ⟶
      (TopCat.Presheaf.pushforward AddCommGrpCat.{u} i).obj N.presheaf :=
    (PresheafOfModules.toPresheaf _).map g
  let hAb := ff.preimage gAb
  have hh := ff.map_preimage gAb
  have hlin_all (U : Opens X) (r : R.obj (op ((Opens.map i).obj U)))
      (m : M.obj (op ((Opens.map i).obj U))) :
      hAb.app _ (r • m) = r • hAb.app _ m := by
    have hraw : hAb.app (op ((Opens.map i).obj U)) = gAb.app (op U) :=
      congrArg (fun t ↦ t.app (op U)) hh
    rw [hraw]
    exact (g.app (op U)).hom.map_smul r m
  let h : M ⟶ N := PresheafOfModules.homMk hAb (by
    intro W r m
    have hW := hlin_all (hi.functor.obj W.unop)
    have heq : (Opens.map i).obj (hi.functor.obj W.unop) = W.unop :=
      hi.map_functorObj W.unop
    rw [heq] at hW
    simpa only [op_unop] using hW r m)
  exact ⟨h, (PresheafOfModules.toPresheaf _).map_injective hh⟩

variable {Z X : RingedSpace.{u, u}} (i : Z ⟶ X)

/-- If the homomorphism of structure sheaves is locally surjective, then so is the one of the
sheaves of rings. -/
private lemma isLocallySurjective_structureSheafHom
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    Presheaf.IsLocallySurjective (Opens.grothendieckTopology X.carrier)
      (structureSheafHom i).hom := by
  change Presheaf.IsLocallySurjective _
    (whiskerRight i.hom.c (forget₂ CommRingCat RingCat))
  exact ⟨fun s ↦ hs.imageSieve_mem s⟩

/-- The direct image of modules along a closed immersion of ringed spaces is fully faithful. -/
@[stacks 08KS "full_faithfulness"]
theorem modulePushforward_fullyFaithful
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    Nonempty (modulePushforward i).FullyFaithful := by
  let F := modulePushforward i
  have hsurj := isLocallySurjective_structureSheafHom i hs
  have : F.Full := ⟨by
    intro M N g
    let e := PresheafOfModules.restrictHomEquivOfIsLocallySurjective
      (α := (structureSheafHom i).hom)
      (M₁ := (PresheafOfModules.pushforward₀ (Opens.map i.hom.base)
        (structureSheafRing Z).obj).obj M.val)
      (M₂ := (PresheafOfModules.pushforward₀ (Opens.map i.hom.base)
        (structureSheafRing Z).obj).obj N.val)
      (hM₂ := (F.obj N).isSheaf)
    obtain ⟨h₀, hh₀⟩ := pushforward₀_full_of_isInducing i.hom.base hi.isInducing
      (structureSheafRing Z).obj M.val N.val (e.symm g.val)
    refine ⟨⟨h₀⟩, ?_⟩
    apply SheafOfModules.hom_ext
    change e ((PresheafOfModules.pushforward₀ (Opens.map i.hom.base)
      (structureSheafRing Z).obj).map h₀) = g.val
    rw [hh₀]
    exact e.apply_symm_apply g.val⟩
  have : F.Faithful := ⟨by
    intro M N f g h
    apply SheafOfModules.hom_ext
    apply (PresheafOfModules.toPresheaf _).map_injective
    apply (ClosedImmersionSheaves.presheafPushforwardFullyFaithful
      (C := AddCommGrpCat.{u}) hi.isInducing).map_injective
    exact congrArg (fun k : F.obj M ⟶ F.obj N ↦
      (PresheafOfModules.toPresheaf _).map k.val) h⟩
  exact ⟨Functor.FullyFaithful.ofFullyFaithful F⟩

/-- The direct image of modules along a closed immersion of ringed spaces is full. -/
@[stacks 08KS "full_faithfulness"]
theorem modulePushforward_full
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    (modulePushforward i).Full :=
  (Classical.choice (modulePushforward_fullyFaithful i hi hs)).full

/-- The direct image of modules along a closed immersion of ringed spaces is faithful. -/
@[stacks 08KS "full_faithfulness"]
theorem modulePushforward_faithful
    (hi : Topology.IsClosedEmbedding i.hom.base)
    (hs : TopCat.Presheaf.IsLocallySurjective i.hom.c) :
    (modulePushforward i).Faithful :=
  (Classical.choice (modulePushforward_fullyFaithful i hi hs)).faithful

end DCAG.ClosedImmersionPushforward
