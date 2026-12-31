/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/Locality.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Restriction

/-!
# The conormal sheaf and restriction to an open

Let `f : Z ⟶ X` be a morphism of schemes with ideal sheaf `ℐ(f)` and `V` an open of `X`. The
restriction of `f^* ℐ(f)` to `f⁻¹V` is `g^* ℐ(g)` for the restriction `g : f⁻¹V ⟶ V` of `f`.

## Main definitions

* `DCAG.Conormal.Locality.pullbackRestrictIsoOf`: the restriction of `f^* ℳ` to `f⁻¹V` is the
  pullback of the restriction of `ℳ`.
* `DCAG.Conormal.Locality.conormalRestrictIso`: the isomorphism for `f^* ℐ(f)`.
* `DCAG.Conormal.Locality.conormalSheafRestrictIso`: the isomorphism for the conormal sheaf of an
  immersion.

## Main results

* `DCAG.Conormal.Locality.unit_comp_map_pullbackRestrictIsoOf`: the isomorphism commutes with the
  units of the adjunctions.
* `DCAG.Conormal.Locality.conormalQuotientMap_restrict`: the map from the ideal sheaf to the
  conormal sheaf commutes with restriction.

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

/-- The restriction of `f^* ℳ` to `f⁻¹V` is the pullback of `𝒩` along `f ∣_ V`, for an isomorphism
of the restriction of `ℳ` to `V` with `𝒩`. -/
noncomputable def pullbackRestrictIsoOf (M : X.Modules) (N : V.toScheme.Modules)
    (ρ : (Scheme.Modules.restrictFunctor V.ι).obj M ≅ N) :
    (Scheme.Modules.restrictFunctor (f ⁻¹ᵁ V).ι).obj ((Scheme.Modules.pullback f).obj M) ≅
      (Scheme.Modules.pullback (f ∣_ V)).obj N :=
  (pullbackRestrictIso f V).app M ≪≫ (Scheme.Modules.pullback (f ∣_ V)).mapIso ρ

/-- The isomorphism `pullbackRestrictIsoOf` commutes with the units of the adjunctions between
modules on `X` and on `f⁻¹V`. -/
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
  exact congrArg (fun t ↦ t ≫ (Scheme.Modules.pushforward ((f ⁻¹ᵁ V).ι ≫ f)).map
    ((Scheme.Modules.pullback (f ∣_ V)).map ρ.hom))
    (Restriction.unit_comp_map_pullbackRestrictIso_hom_app f V M)

/-- The restriction of `f^* ℐ(f)` to `f⁻¹V` is `(f ∣_ V)^* ℐ(f ∣_ V)`. -/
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

/-- The inclusion of the ideal sheaf in the structure sheaf is injective on sections. -/
theorem idealSheaf_section_injective {U : Scheme.{u}} (k : Z ⟶ U) (W : U.Opens) :
    Function.Injective
      ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom k.toLRSHom.toShHom))).val.app (.op W)).hom := by
  have : Mono (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
      (structureSheafHom k.toLRSHom.toShHom))).val := (SheafOfModules.forget _).map_mono _
  exact PresheafOfModules.injective_of_mono _ (.op W)

/-! ### Locality of the conormal sheaf of an immersion -/

/-- Let an immersion `i : Z ⟶ X` factor through a closed immersion `i' : Z ⟶ U` into an open. The
restriction of the conormal sheaf of `i` to the preimage of an open `V'` of `U` is `(i' ∣_ V')^*
ℐ(i' ∣_ V')`. -/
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

/-- The restrictions of a direct image are those of the module. -/
theorem modulePushforward_val_map {Z X : Scheme.{u}} (k : Z ⟶ X)
    (M : SheafOfModules.{u} (structureSheafRing Z.toLocallyRingedSpace.toRingedSpace))
    {W W' : X.Opens} (h : W ≤ W')
    (y : ((modulePushforward k.toLRSHom.toShHom).obj M).val.obj (.op W')) :
    ((modulePushforward k.toLRSHom.toShHom).obj M).val.map (homOfLE h).op y =
      M.val.map (homOfLE (k.preimage_mono h)).op y :=
  rfl

/-- The map from the ideal sheaf of `i'` to the conormal sheaf of `i` commutes with restriction. -/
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

/-- The restrictions of the structure sheaf as a module are those of the structure sheaf. -/
theorem unitModule_val_map {U : Scheme.{u}} {W W' : U.Opens} (h : W ≤ W')
    (y : (SheafOfModules.unit (structureSheafRing U.toLocallyRingedSpace.toRingedSpace)).val.obj
      (.op W')) :
    (SheafOfModules.unit (structureSheafRing U.toLocallyRingedSpace.toRingedSpace)).val.map
        (homOfLE h).op y =
      (U.presheaf.map (homOfLE h).op).hom y :=
  rfl

end DCAG.Conormal.Locality
