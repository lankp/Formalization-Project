/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/Immersion/BaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Immersion
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Schemes.Immersion.ClosedSubspaceScheme

/-!
# Base change of immersions of schemes

Mathlib has that closed, open and locally closed immersions are stable under base change.  Here is
the ideal sheaf: if `f : X ⟶ S` is a closed immersion with ideal sheaf `I`, then the ideal sheaf of
`X ×_S Y ⟶ Y` is the inverse image ideal of `I`.

## Main results

* `DCAG.ClosedImmersion.existsUnique_idealSheaf_pullbackSnd_iso_pullbackIdeal`: the statement above.

## References

* [Stacks Project, Tag 01JU](https://stacks.math.columbia.edu/tag/01JU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

universe u

add_to_stacks 01JU "part (1): closed immersion"
  AlgebraicGeometry.IsClosedImmersion.isStableUnderBaseChange
add_to_stacks 01JU "part (2): open immersion"
  AlgebraicGeometry.isOpenImmersion_stableUnderBaseChange
add_to_stacks 01JU "part (3): immersion"
  AlgebraicGeometry.IsImmersion.isStableUnderBaseChange

namespace DCAG.ClosedImmersion

/-- If `X` is the closed subspace of `i : I ⟶ 𝒪_S`, then `X ×_S Y` and the closed subspace of the
inverse image ideal factor through each other over `Y`. -/
private theorem exists_factorizations_pullbackSnd {X Y S : Scheme.{u}} (f : X ⟶ S) (g : Y ⟶ S)
    (I : SheafOfModules.{u} (structureSheafRing S.toLocallyRingedSpace.toRingedSpace))
    (i : I ⟶ SheafOfModules.unit (structureSheafRing S.toLocallyRingedSpace.toRingedSpace)) [Mono i]
    (hI : Nonempty (SheafOfModules.LocalGeneratorsData.{u} I))
    (z : X.toLocallyRingedSpace ≅ (closedSubspace S.toLocallyRingedSpace I i hI).space)
    (hz : z.hom ≫ (closedSubspace S.toLocallyRingedSpace I i hI).inclusion = f.toLRSHom) :
    (∃ a, a ≫ (pullbackClosedSubspace g.toLRSHom I i hI).inclusion = (pullback.snd f g).toLRSHom) ∧
      ∃ b, b ≫ (pullback.snd f g).toLRSHom =
        (pullbackClosedSubspace g.toLRSHom I i hI).inclusion := by
  refine ⟨(factorsThrough_pullbackClosedSubspace_iff g.toLRSHom I i hI _).2
    ⟨(pullback.fst f g).toLRSHom ≫ z.hom, ?_⟩, ?_⟩
  · rw [Category.assoc, hz]
    exact congrArg Scheme.Hom.toLRSHom (pullback.condition (f := f) (g := g))
  · let A : Scheme.{u} := closedSubscheme Y _ (pullbackIdealInclusion g.toLRSHom I i)
      (pullbackIdeal_locallyGenerated g.toLRSHom I i hI)
    let p : A ⟶ X := ⟨restrictedMap g.toLRSHom I i hI ≫ z.inv⟩
    let q : A ⟶ Y := ⟨(pullbackClosedSubspace g.toLRSHom I i hI).inclusion⟩
    have h : p ≫ f = q ≫ g := Scheme.Hom.ext' (by
      refine (Category.assoc _ _ _).trans (Eq.trans ?_ (restrictedMap_commutes g.toLRSHom I i hI))
      exact congrArg (_ ≫ ·) ((Iso.inv_comp_eq z).2 hz.symm))
    exact ⟨(pullback.lift p q h).toLRSHom, congrArg Scheme.Hom.toLRSHom (pullback.lift_snd p q h)⟩

/-- Let `f : X ⟶ S` be a closed immersion of schemes with ideal sheaf `i : I ⟶ 𝒪_S`, and let
`g : Y ⟶ S` be a morphism.  Then the ideal sheaf of `X ×_S Y ⟶ Y` is the inverse image ideal of `I`,
by a unique isomorphism over `𝒪_Y`. -/
@[stacks 01JU "part (1): inverse-image ideal"]
theorem existsUnique_idealSheaf_pullbackSnd_iso_pullbackIdeal {X Y S : Scheme.{u}} (f : X ⟶ S)
    (g : Y ⟶ S) [hcl : AlgebraicGeometry.IsClosedImmersion f]
    (I : SheafOfModules.{u} (structureSheafRing S.toLocallyRingedSpace.toRingedSpace))
    (i : I ⟶ SheafOfModules.unit (structureSheafRing S.toLocallyRingedSpace.toRingedSpace))
    (e : I ≅ idealSheaf f.toLRSHom.toShHom)
    (he : e.hom ≫ kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom f.toLRSHom.toShHom)) = i) :
    ∃! e' : idealSheaf (pullback.snd f g).toLRSHom.toShHom ≅ pullbackIdeal g.toLRSHom I i,
      e'.hom ≫ pullbackIdealInclusion g.toLRSHom I i =
        kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (pullback.snd f g).toLRSHom.toShHom)) := by
  have hf : IsClosedImmersion f.toLRSHom.toShHom :=
    ((DCAG.AlgebraicGeometry.ClosedImmersionTFAE.closedImmersion_tfae f).out 1 6).1 hcl
  have hk : Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
    (structureSheafHom f.toLRSHom.toShHom))) := equalizer.ι_mono
  have hi : Mono i := he ▸ mono_comp _ _
  have hI : Nonempty (SheafOfModules.LocalGeneratorsData.{u} I) :=
    hf.kernel_locallyGenerated.map fun G ↦
      DCAG.SheafOfModules.localGeneratorsDataOfEpi
        (R := structureSheafRing S.toLocallyRingedSpace.toRingedSpace) (N := I) G e.inv
  let D := closedSubspace S.toLocallyRingedSpace I i hI
  obtain ⟨z, hz, -⟩ := existsUnique_iso_of_idealSheaf_iso f.toLRSHom D.inclusion
    (e.symm ≪≫ D.idealIso)
    ((Category.assoc _ _ _).trans ((Iso.inv_comp_eq e).2 (D.idealIso_compat.trans he.symm)))
  obtain ⟨⟨a, ha⟩, b, hb⟩ := exists_factorizations_pullbackSnd f g I i hI z hz
  let A := pullbackClosedSubspace g.toLRSHom I i hI
  have h := (Category.assoc _ _ _).trans
    ((congrArg ((idealSheafIso a ha b hb).hom ≫ ·)
      ((Iso.inv_comp_eq A.idealIso).2 A.idealIso_compat.symm)).trans
      (idealSheafIso_hom_kernel_ι a ha b hb))
  exact ⟨idealSheafIso a ha b hb ≪≫ A.idealIso.symm, h, fun q hq ↦ Iso.ext
    ((cancel_mono (pullbackIdealInclusion g.toLRSHom I i)).1 (hq.trans h.symm))⟩

end DCAG.ClosedImmersion
