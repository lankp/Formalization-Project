/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Generators/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.CotangentAppIsoGenerator.Engine
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections

/-!
# Restricting a section of the ideal sheaf to the open it lives on

For a morphism of schemes `f : A ⟶ B` and an open `V` of `B`, a section of the ideal sheaf of `f`
over `V` gives a global section of the ideal sheaf of `f ∣_ V`.

## Main definitions

* `DCAG.Conormal.Generators.restrictIdealSectionTop`: this global section.

## Main results

* `DCAG.Conormal.Generators.image_restrictIdealSectionTop`: its image in the structure sheaf.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.AffinePushforward

universe u

namespace DCAG.Conormal.Generators

open DCAG.Conormal.AffineCotangent

section Res

variable {Y : Scheme.{u}} (P : Y.Modules)

/-- Two restriction maps of a module between the same two opens agree. -/
theorem res_eq {W₁ W₂ : Y.Opens} (g g' : W₂ ⟶ W₁) (t : P.val.obj (.op W₁)) :
    P.val.map g.op t = P.val.map g'.op t :=
  P.val.congr_map_apply (by rw [Subsingleton.elim g g']) t

end Res

/-- Two restrictions of a function are one restriction. -/
theorem sres_comp {Y : Scheme.{u}} {W₁ W₂ W₃ : Y.Opens} (g : W₂ ⟶ W₁) (g' : W₃ ⟶ W₂)
    (g'' : W₃ ⟶ W₁) (t : Γ(Y, W₁)) :
    (Y.presheaf.map g'.op).hom ((Y.presheaf.map g.op).hom t) =
      (Y.presheaf.map g''.op).hom t := by
  have h : Y.presheaf.map g.op ≫ Y.presheaf.map g'.op = Y.presheaf.map g''.op := by
    rw [← Y.presheaf.map_comp, Subsingleton.elim (g.op ≫ g'.op) g''.op]
  exact congr($(h).hom t)

/-- For a section `x` of the ideal sheaf of `f` over `V`, the corresponding section of the ideal
sheaf of `f ∣_ V` over `V.ι ⁻¹ᵁ V`. -/
noncomputable abbrev zSec {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op V)) :
    (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom).val.obj
      (.op (V.ι ⁻¹ᵁ V)) :=
  (Restriction.restrictIdealSheafIso' f V).hom.val.app (.op (V.ι ⁻¹ᵁ V))
    ((DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.map
      (homOfLE (V.ι.image_preimage_le V)).op x)

/-- For a section `x` of the ideal sheaf of `f` over `V`, the corresponding global section of the
ideal sheaf of `f ∣_ V`. -/
noncomputable def restrictIdealSectionTop {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op V)) :
    (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom).val.obj
      (.op (⊤ : V.toScheme.Opens)) :=
  (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom).val.map
      (eqToHom V.ι_preimage_self.symm).op (zSec f V x)

/-- The image in the structure sheaf of `restrictIdealSectionTop f V x` is the image of `x`. -/
theorem image_restrictIdealSectionTop {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op V)) :
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (f ∣_ V).toLRSHom.toShHom))).val.app (.op ⊤)
        (restrictIdealSectionTop f V x) =
      V.topIso.inv.hom ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom f.toLRSHom.toShHom))).val.app (.op V) x) := by
  refine Eq.trans (PresheafOfModules.naturality_apply
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom (f ∣_ V).toLRSHom.toShHom))).val
    (eqToHom V.ι_preimage_self.symm).op (zSec f V x)) ?_
  refine Eq.trans (res_eq (SheafOfModules.unit
      (structureSheafRing V.toScheme.toLocallyRingedSpace.toRingedSpace))
    (eqToHom V.ι_preimage_self.symm) (homOfLE (le_of_eq V.ι_preimage_self.symm)) _) ?_
  refine Eq.trans (Locality.unitModule_val_map (le_of_eq V.ι_preimage_self.symm) _) ?_
  refine Eq.trans (congrArg (V.toScheme.presheaf.map
      (homOfLE (le_of_eq V.ι_preimage_self.symm)).op).hom
    (Locality.restrictIdealSheafIso'_app_ι f V (V.ι ⁻¹ᵁ V) _)) ?_
  refine Eq.trans (congrArg (V.toScheme.presheaf.map
      (homOfLE (le_of_eq V.ι_preimage_self.symm)).op).hom
    (congrArg (V.ι.appIso (V.ι ⁻¹ᵁ V)).hom
      (PresheafOfModules.naturality_apply
        (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom))).val
        (homOfLE (V.ι.image_preimage_le V)).op x))) ?_
  rw [Scheme.Opens.ι_appIso]
  refine Eq.trans (congrArg (V.toScheme.presheaf.map
      (homOfLE (le_of_eq V.ι_preimage_self.symm)).op).hom
    (Locality.unitModule_val_map (V.ι.image_preimage_le V) _)) ?_
  rw [Scheme.Opens.topIso_inv]
  exact sres_comp (Y := B) _ _ _ _

end DCAG.Conormal.Generators
