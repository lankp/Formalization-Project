/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Restriction

/-!
# Locality of the conormal sheaf, and the restriction behaviour of its quotient generators

For a morphism of schemes `f : Z ⟶ X` and an open `V` of `X`, the restriction to `f ⁻¹ᵁ V` of
the inverse image along `f` of the ideal sheaf of `f` is the inverse image along `f ∣_ V` of the
ideal sheaf of `f ∣_ V`. This file constructs that isomorphism, characterizes it through the
adjunction units, and specializes it to the conormal sheaf of an immersion. It also shows that a
section of the ideal sheaf is determined by its image in the structure sheaf, and that the
generator identity `conormalSheaf i .val.map _ c = conormalQuotientMap i U i' hfac .val.app _ x`
of [Stacks, Tag 01R3] passes from an open to every smaller open.

Nothing here is affine, Noetherian, finite or quasi-compact; the morphism `f` of the first
section is arbitrary.

## Main definitions

* `DCAG.Conormal.Locality.pullbackRestrictIsoOf`: for a morphism `f : Z ⟶ X`, an open
  `V ≤ X`, a module `M` on `X` and an identification `ρ` of its restriction to `V` with a
  module `N` on `V`, the restriction to `f ⁻¹ᵁ V` of `f^* M` is the inverse image along
  `f ∣_ V` of `N`.
* `DCAG.Conormal.Locality.conormalRestrictIso`: the restriction to `f ⁻¹ᵁ V` of
  `f^* I(f)` is `(f ∣_ V)^* I(f ∣_ V)`; this is `pullbackRestrictIsoOf` at the ideal sheaf, with
  `ρ` the comparison `DCAG.Conormal.Restriction.restrictIdealSheafIso'`.
* `DCAG.Conormal.Locality.conormalSheafRestrictIso`: for a closed-immersion factorization
  `i' : Z ⟶ U` of an immersion `i` and an open `V' ≤ U`, the restriction of
  `DCAG.Conormal.conormalSheaf i` to `i' ⁻¹ᵁ V'` is `(i' ∣_ V')^* I(i' ∣_ V')`.

## Main results

* `DCAG.Conormal.Locality.unit_comp_map_pullbackRestrictIsoOf` and
  `DCAG.Conormal.Locality.unit_comp_map_conormalRestrictIso`: the adjoint characterization of
  the two locality isomorphisms. Adjoint transposition is a bijection, so this determines them.
* `DCAG.Conormal.Locality.idealSheaf_section_injective`: the inclusion of the ideal sheaf into
  the structure sheaf is injective on sections, so a section of the ideal sheaf is determined by
  its image in the structure sheaf.
* `DCAG.Conormal.Locality.conormalQuotientMap_restrict`: `DCAG.Conormal.conormalQuotientMap`
  commutes with restriction.

## Implementation notes

`DCAG.AlgebraicGeometry.AffinePushforward.pullbackRestrictIso` compares `f^*` followed by
restriction to `f ⁻¹ᵁ V` with restriction to `V` followed by `(f ∣_ V)^*`, and
`DCAG.Conormal.Restriction.restrictIdealSheafIso'` identifies the restriction to `V` of the
ideal sheaf of `f` with the ideal sheaf of `f ∣_ V`; the composite is the locality isomorphism.

Two spellings of one category are in play, `AlgebraicGeometry.Scheme.Modules X` and
`SheafOfModules (structureSheafRing X.toSheafedSpace)`; they agree definitionally but not at the
elaborator's implicit transparency. So `pullbackRestrictIsoOf` and
`unit_comp_map_pullbackRestrictIsoOf` are stated for an arbitrary `M : X.Modules`, and the
ideal-sheaf cases are obtained by application, whose argument types are checked at default
transparency.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.IdealSheafRestrict
open DCAG.AlgebraicGeometry.AffinePushforward

universe u

namespace DCAG.Conormal.Locality

/-! ### Locality of the inverse image -/

variable {Z X : Scheme.{u}} (f : Z ⟶ X) (V : X.Opens)

/-- The restriction to `f ⁻¹ᵁ V` of the inverse image `f^* M`, computed from an
identification `ρ` of the restriction of `M` to `V` with a module `N` on `V`.

This is `DCAG.AlgebraicGeometry.AffinePushforward.pullbackRestrictIso` followed by the
inverse image along `f ∣_ V` of `ρ`. -/
noncomputable def pullbackRestrictIsoOf (M : X.Modules) (N : V.toScheme.Modules)
    (ρ : (Scheme.Modules.restrictFunctor V.ι).obj M ≅ N) :
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback (f ∣_ V)).obj N :=
  (pullbackRestrictIso f V).app M ≪≫ (Scheme.Modules.pullback (f ∣_ V)).mapIso ρ

/-- **The adjoint characterization of `pullbackRestrictIsoOf`.** Both locality comparisons go
to the same place after transposition: the unit of the adjunction for
`pullback f ⋙ restrictFunctor (f ⁻¹ᵁ V).ι`, followed by the direct image of the comparison, is
the unit of the adjunction for `restrictFunctor V.ι ⋙ pullback (f ∣_ V)` followed by the
direct image of the inverse image of `ρ`.

Adjoint transposition is a bijection, so this determines `pullbackRestrictIsoOf`, and a formula
on generators can be pushed through it. The first factor is
`DCAG.Conormal.Restriction.unit_comp_map_pullbackRestrictIso_hom_app`; the second is carried
along by functoriality of the direct image. -/
theorem unit_comp_map_pullbackRestrictIsoOf (M : X.Modules) (N : V.toScheme.Modules)
    (ρ : (Scheme.Modules.restrictFunctor V.ι).obj M ≅ N) :
    (pullbackRestrictAdjunction f V).unit.app M ≫
        (Scheme.Modules.pushforward ((f ⁻¹ᵁ V).ι ≫ f)).map
          (pullbackRestrictIsoOf f V M N ρ).hom =
      ((restrictPullbackAdjunction f V).ofNatIsoRight
          (Scheme.Modules.pushforwardCongr (morphismRestrict_ι f V))).unit.app M ≫
        (Scheme.Modules.pushforward ((f ⁻¹ᵁ V).ι ≫ f)).map
          ((Scheme.Modules.pullback (f ∣_ V)).map ρ.hom) := by
  simp only [pullbackRestrictIsoOf, Iso.trans_hom, Functor.mapIso_hom, Functor.map_comp,
    ← Category.assoc, Iso.app_hom]
  exact congrArg (fun t => t ≫ (Scheme.Modules.pushforward ((f ⁻¹ᵁ V).ι ≫ f)).map
    ((Scheme.Modules.pullback (f ∣_ V)).map ρ.hom))
    (Restriction.unit_comp_map_pullbackRestrictIso_hom_app f V M)

/-- **Locality of the conormal sheaf of a morphism.** The restriction to `f ⁻¹ᵁ V` of the
inverse image along `f` of the ideal sheaf of `f` is the inverse image along `f ∣_ V` of the
ideal sheaf of `f ∣_ V`.

This is `pullbackRestrictIsoOf` with `ρ` the comparison
`DCAG.Conormal.Restriction.restrictIdealSheafIso'`. -/
noncomputable def conormalRestrictIso :
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj
        ((Scheme.Modules.pullback f).obj
          (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom)) ≅
      (Scheme.Modules.pullback (f ∣_ V)).obj
        (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom) :=
  pullbackRestrictIsoOf f V (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom)
    (DCAG.ClosedImmersion.idealSheaf (f ∣_ V).toLRSHom.toShHom)
    (Restriction.restrictIdealSheafIso' f V)

/-! ### Sections of the ideal sheaf -/

/-- **A section of the ideal sheaf is determined by its image in the structure sheaf.** The
inclusion of the ideal sheaf is `CategoryTheory.Limits.kernel.ι`, hence a monomorphism, hence
injective on sections over every open. -/
theorem idealSheaf_section_injective {U : Scheme.{u}} (k : Z ⟶ U) (W : U.Opens) :
    Function.Injective
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom))).val.app (.op W)).hom := by
  have : Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom k.toLRSHom.toShHom))).val := (SheafOfModules.forget _).map_mono _
  exact PresheafOfModules.injective_of_mono _ (.op W)

/-! ### Locality of the conormal sheaf of an immersion -/

/-- **Locality of the conormal sheaf of an immersion.** For a factorization of an immersion
`i : Z ⟶ X` as a closed immersion `i' : Z ⟶ U` followed by the inclusion of the open `U`, and
an open `V' ≤ U`, the restriction of `DCAG.Conormal.conormalSheaf i` to `i' ⁻¹ᵁ V'` is the
inverse image along `i' ∣_ V'` of the ideal sheaf of `i' ∣_ V'`.

`DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf` replaces the conormal sheaf by the
inverse image of the ideal sheaf of the given factorization, and `conormalRestrictIso`
restricts. -/
noncomputable def conormalSheafRestrictIso {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    (V' : U.toScheme.Opens) :
    (Scheme.Modules.restrictFunctor (i' ⁻¹ᵁ V').ι).obj (DCAG.Conormal.conormalSheaf i) ≅
      (Scheme.Modules.pullback (i' ∣_ V')).obj
        (DCAG.ClosedImmersion.idealSheaf (i' ∣_ V').toLRSHom.toShHom) :=
  (Scheme.Modules.restrictFunctor (i' ⁻¹ᵁ V').ι).mapIso
      (DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac) ≪≫
    conormalRestrictIso i' V'

/-! ### Restriction of the quotient generators -/

/-- The restriction maps of a module pushforward are the restriction maps of the source
module, on the nose. -/
theorem modulePushforward_val_map {Z X : Scheme.{u}} (k : Z ⟶ X)
    (M : SheafOfModules.{u} (structureSheafRing Z.toLocallyRingedSpace.toRingedSpace))
    {W W' : X.Opens} (h : W ≤ W')
    (y : ((modulePushforward k.toLRSHom.toShHom).obj M).val.obj (.op W')) :
    ((modulePushforward k.toLRSHom.toShHom).obj M).val.map (homOfLE h).op y =
      M.val.map (homOfLE (k.preimage_mono h)).op y :=
  rfl

/-- **`DCAG.Conormal.conormalQuotientMap` commutes with restriction.** This is naturality of
a morphism of sheaves of modules, read through `modulePushforward_val_map`. -/
theorem conormalQuotientMap_restrict {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    {W W' : U.toScheme.Opens} (hWW' : W ≤ W')
    (x : (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.obj (.op W')) :
    (DCAG.Conormal.conormalSheaf i).val.map (homOfLE (i'.preimage_mono hWW')).op
        ((DCAG.Conormal.conormalQuotientMap i U i' hfac).val.app (.op W') x) =
      (DCAG.Conormal.conormalQuotientMap i U i' hfac).val.app (.op W)
        ((DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.map
          (homOfLE hWW').op x) :=
  (modulePushforward_val_map i' (DCAG.Conormal.conormalSheaf i) hWW' _).symm.trans
    (PresheafOfModules.naturality_apply
      (DCAG.Conormal.conormalQuotientMap i U i' hfac).val (homOfLE hWW').op x).symm

/-- The structure sheaf as a module over itself restricts like the structure sheaf. -/
theorem unitModule_val_map {U : Scheme.{u}} {W W' : U.Opens} (h : W ≤ W')
    (y : (SheafOfModules.unit (structureSheafRing U.toLocallyRingedSpace.toRingedSpace)).val.obj
      (.op W')) :
    (SheafOfModules.unit (structureSheafRing U.toLocallyRingedSpace.toRingedSpace)).val.map
        (homOfLE h).op y =
      (U.presheaf.map (homOfLE h).op).hom y :=
  rfl

end DCAG.Conormal.Locality

end
