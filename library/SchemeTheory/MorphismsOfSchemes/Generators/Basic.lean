/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Generators/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.CotangentAppIsoGenerator.Engine
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections

/-!
# The part (1) shape of the generator engine of [Stacks, Tag 01R3]

On an affine open `V` of a closed-immersion factorization `i' : Z ⟶ U` of an immersion
`i : Z ⟶ X`, the identification of `Γ(i'_* C_{Z/X}, V)` with `I.Cotangent` carries the quotient
generator attached to a section `x` of the ideal sheaf of `i'` to the class of `x`'s image in the
structure sheaf; that is the part (1) label "canonical affine quotient formula" of
[Stacks, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3), proved as
`DCAG.Conormal.pushforwardConormalIsoCotangent_apply`.

This file carries what the generator machinery needs at that shape: the hypothesis `hc` of the
engine, and the sections and restriction maps the formula is read through.

## The transports

`SchemeTheory.MorphismsOfSchemes.CotangentAppIsoGenerator.Engine` proves the generator formula
for the engine — `affineSectionsIsoCotangent_apply` — *taking as a hypothesis* `hc`, a
characterization of the locality comparison fed into it, and leaves `hc` open at both shapes of
[Stacks, Tag 01R3]. At the shape used by
`DCAG.Conormal.CotangentAppIso.pushforwardConormalSectionsIsoCotangent` the comparison is
`DCAG.Conormal.Locality.conormalSheafRestrictIso`, whose generator formula
`DCAG.Conormal.Locality.conormalSheafRestrictIso_unit_app` has exactly the right
content but stated over the two opens `(i' ⁻¹ᵁ V).ι ⁻¹ᵁ (i' ⁻¹ᵁ V)` and `V.ι ⁻¹ᵁ V`, each of
which is `⊤` but **not definitionally** — whereas `hc` is stated over `⊤`, because the engine
reads a direct image on sections there (see the first of the four tooling facts in that file's
module docstring). Two transports are therefore needed, plus an identification of
`DCAG.AlgebraicGeometry.AffinePushforward.restrictPushforwardIso`'s restriction map with the
restriction map appearing in that formula.

**The transports are free because `X.Opens` is a poset, so its hom-sets are subsingletons.**
Every map in sight between sections over two opens is a presheaf restriction map along *the*
morphism of opens, so any two such maps with the same source and target agree, and composites
collapse by functoriality. The `res_*` lemmas below are that
observation; `inner_eq` and `hc_part_one` are then bookkeeping, and no new mathematics about the
conormal sheaf is used.

## Main results

* `DCAG.Conormal.Generators.image_restrictIdealSectionTop`: the image in the structure
  sheaf of the transported section is the image of `x`, carried by
  `AlgebraicGeometry.Scheme.Opens.topIso`. This is what matches the naming of a generator
  by a ring element in [Stacks, Tag 01R3] with the affine model's.
* `res_eq`, `res_self`, `res_comp`, `res_injective`, `restrict_res`, `pushforward_res`,
  `sres_eq`, `sres_comp`: the restriction-map calculus described above.

## Universe situation

A single universe `u`.

## What is not done

* **No labelled assertion is discharged here.** [Stacks, Tag 01R3] has twelve labels; the part (1)
  "canonical affine quotient formula" they serve is proved in
  `SchemeTheory.MorphismsOfSchemes.ConormalAlgebra.Factorization`.
* **Nothing about part (2).** The part (2) identification is the projection of a
  generator-carrying subtype, and its comparison is
  `DCAG.Conormal.AffineShape.conormalSheafRestrictIsoOfLe` rather than
  `DCAG.Conormal.Locality.conormalSheafRestrictIso`; the extra factor
  `DCAG.Conormal.AffineCotangent.Transport.idealSheafPullbackIsoOfIsoTarget` still has no
  elementwise description, so `hc` is not discharged at that shape. What `hc_part_one` *does*
  settle is the harder half: the transport pattern that the part (2) shape needs as well.
* **Nothing about the square of the ideal or epimorphy of the quotient map.** The part (1) labels
  "sheaf quotient map is epimorphic" and "quotient by the ideal square" are untouched; the latter
  would follow from this file's formula together with `Ideal.toCotangent_eq_zero` as soon as a
  presentation `(I, e, he)` is *produced* at `I = i'.ker.ideal ⟨V, hV⟩`, which nothing here does.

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

/-! ### The restriction-map calculus

`X.Opens` is a poset, so there is at most one morphism between two opens and any two presheaf
restriction maps with the same source and target agree. These four lemmas are that observation
for a sheaf of modules; everything in this file that moves a section between two opens that are
*equal but not definitionally equal* is one of them. -/

section Res

variable {Y : Scheme.{u}} (P : Y.Modules)

/-- Two restriction maps of a sheaf of modules between the same two opens agree: the hom-sets of
`Y.Opens` are subsingletons. -/
theorem res_eq {W₁ W₂ : Y.Opens} (g g' : W₂ ⟶ W₁) (t : P.val.obj (.op W₁)) :
    P.val.map g.op t = P.val.map g'.op t :=
  P.val.congr_map_apply (by rw [Subsingleton.elim g g']) t

end Res

/-- Two restriction maps of the structure sheaf in succession are one restriction map. -/
theorem sres_comp {Y : Scheme.{u}} {W₁ W₂ W₃ : Y.Opens} (g : W₂ ⟶ W₁) (g' : W₃ ⟶ W₂)
    (g'' : W₃ ⟶ W₁) (t : Γ(Y, W₁)) :
    (Y.presheaf.map g'.op).hom ((Y.presheaf.map g.op).hom t) =
      (Y.presheaf.map g''.op).hom t := by
  have h : Y.presheaf.map g.op ≫ Y.presheaf.map g'.op = Y.presheaf.map g''.op := by
    rw [← Y.presheaf.map_comp, Subsingleton.elim (g.op ≫ g'.op) g''.op]
  exact congr($(h).hom t)

/-! ### The section of the restricted ideal sheaf named by a section of the ideal sheaf -/

/-- The section of the restriction to `V` of the ideal sheaf of `f` that a section `x` of the
ideal sheaf over `V` becomes, read as a section of the ideal sheaf of `f ∣_ V` over `V.ι ⁻¹ᵁ V`.
This is the section appearing on the right of
`DCAG.Conormal.Locality.conormalSheafRestrictIso_unit_app`. -/
noncomputable abbrev zSec {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op V)) :
    (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom).val.obj
      (.op (V.ι ⁻¹ᵁ V)) :=
  (Restriction.restrictIdealSheafIso' f V).hom.val.app (.op (V.ι ⁻¹ᵁ V))
    ((DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.map
      (homOfLE (V.ι.image_preimage_le V)).op x)

/-- `zSec` moved to the top open along `AlgebraicGeometry.Scheme.Opens.ι_preimage_self`. This is
the section of the ideal sheaf of `f ∣_ V` that the engine's hypothesis `hc` is stated at. -/
noncomputable def restrictIdealSectionTop {A B : Scheme.{u}} (f : A ⟶ B) (V : B.Opens)
    (x : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op V)) :
    (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom).val.obj
      (.op (⊤ : V.toScheme.Opens)) :=
  (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom).val.map
      (eqToHom V.ι_preimage_self.symm).op (zSec f V x)

/-- **The image in the structure sheaf of `restrictIdealSectionTop`.** It is the image of `x`,
carried by `AlgebraicGeometry.Scheme.Opens.topIso`.

Four steps, each one of the restriction-map lemmas or an existing characterization: naturality of
`CategoryTheory.Limits.kernel.ι`, then
`DCAG.Conormal.Locality.restrictIdealSheafIso'_app_ι` for the comparison of the two ideal
sheaves, then naturality of `kernel.ι` again, and finally the collapse of the three remaining
restriction maps of the structure sheaf into the one that `topIso` is.
`AlgebraicGeometry.Scheme.Opens.ι_appIso` being `Iso.refl` is what makes the middle step a
restriction map rather than a transport. -/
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

end
