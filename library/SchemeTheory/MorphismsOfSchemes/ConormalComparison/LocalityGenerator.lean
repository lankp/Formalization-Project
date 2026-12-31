/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalComparison/LocalityGenerator.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalComparison.Locality

/-!
# Sections of the conormal sheaf under restriction to an open

Let `f : A ⟶ B` be a morphism of schemes and `O` an open of `B`. The isomorphism between the
restriction of `f^* ℳ` to `f⁻¹O` and the pullback of `ℳ|_O` sends the pullback of a section to the
pullback of its restriction. The same holds for the conormal sheaf of an immersion.

## Main results

* `DCAG.Conormal.Locality.pullbackRestrictIsoOf_unit_app`: the formula for `f^* ℳ`.
* `DCAG.Conormal.Locality.conormalRestrictIso_unit_app`: the formula for `f^* ℐ(f)`.
* `DCAG.Conormal.Locality.conormalSheafRestrictIso_unit_app`: the formula for the conormal sheaf.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction
open DCAG.AlgebraicGeometry.AffinePushforward

universe u

namespace DCAG.Conormal.Locality

/-- The preimages of `O` in `f⁻¹O` along the two composites `f⁻¹O ⟶ A ⟶ B` and `f⁻¹O ⟶ O ⟶ B` are
equal. -/
theorem preimage_ι_preimage_eq {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens) :
    (f ⁻¹ᵁ O).ι ⁻¹ᵁ (f ⁻¹ᵁ O) = (f ∣_ O) ⁻¹ᵁ (O.ι ⁻¹ᵁ O) := by
  simp

/-- Equal morphisms of modules have equal values at every section. -/
private theorem val_app_apply_congr {X : Scheme.{u}} {P Q : X.Modules} {φ ψ : P ⟶ Q} (h : φ = ψ)
    (W : X.Opensᵒᵖ) (t : P.val.obj W) : φ.val.app W t = ψ.val.app W t := by
  subst h; rfl

/-- The isomorphism between the restriction of `f^* ℳ` to `f⁻¹O` and the pullback of `𝒩 ≅ ℳ|_O`
sends the pullback of a section of `ℳ` over `O` to the pullback of its restriction. -/
theorem pullbackRestrictIsoOf_unit_app {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens)
    (M : B.Modules) (N : O.toScheme.Modules)
    (ρ : (Scheme.Modules.restrictFunctor O.ι).obj M ≅ N) (x : M.val.obj (.op O)) :
    (pullbackRestrictIsoOf f O M N ρ).hom.val.app (.op ((f ⁻¹ᵁ O).ι ⁻¹ᵁ (f ⁻¹ᵁ O)))
        (((Scheme.Modules.pullback f).obj M).val.map
          (homOfLE ((f ⁻¹ᵁ O).ι.image_preimage_le (f ⁻¹ᵁ O))).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app M).val.app (.op O) x)) =
      ((Scheme.Modules.pullback (f ∣_ O)).map ρ.hom).val.app
        (.op ((f ⁻¹ᵁ O).ι ⁻¹ᵁ (f ⁻¹ᵁ O)))
        (((Scheme.Modules.pullback (f ∣_ O)).obj
            ((Scheme.Modules.restrictFunctor O.ι).obj M)).val.map
              (eqToHom (preimage_ι_preimage_eq f O)).op
          (((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ O)).unit.app
              ((Scheme.Modules.restrictFunctor O.ι).obj M)).val.app (.op (O.ι ⁻¹ᵁ O))
            (M.val.map (homOfLE (O.ι.image_preimage_le O)).op x))) :=
  val_app_apply_congr (unit_comp_map_pullbackRestrictIsoOf f O M N ρ) (.op O) x

/-- The pullback of a morphism of modules sends the pullback of a section to the pullback of its
image. -/
theorem unit_naturality_app {A B : Scheme.{u}} (g : A ⟶ B) {M N : B.Modules} (ψ : M ⟶ N)
    (W : B.Opens) (t : M.val.obj (.op W)) :
    ((Scheme.Modules.pullback g).map ψ).val.app (.op (g ⁻¹ᵁ W))
        (((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app M).val.app (.op W) t) =
      ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.app N).val.app (.op W)
        (ψ.val.app (.op W) t) :=
  val_app_apply_congr ((Scheme.Modules.pullbackPushforwardAdjunction g).unit.naturality ψ).symm
    (.op W) t

/-- The isomorphism between the restriction of `ℐ(f)` to `O` and `ℐ(f ∣_ O)` commutes with the
inclusions in the structure sheaves. -/
theorem restrictIdealSheafIso'_app_ι {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens)
    (W : O.toScheme.Opens)
    (x : ((Scheme.Modules.restrictFunctor O.ι).obj
      (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom)).val.obj (.op W)) :
    (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (f ∣_ O).toLRSHom.toShHom))).val.app (.op W)
        ((Restriction.restrictIdealSheafIso' f O).hom.val.app (.op W) x) =
      (O.ι.appIso W).hom
        ((kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom f.toLRSHom.toShHom))).val.app (.op (O.ι ''ᵁ W)) x) :=
  val_app_apply_congr (Restriction.restrictIdealSheafIso_hom_comp_ι f O) (.op W) x

/-- The isomorphism between the restriction of `f^* ℐ(f)` to `f⁻¹O` and `(f ∣_ O)^* ℐ(f ∣_ O)` sends
the pullback of a section of `ℐ(f)` over `O` to the pullback of its restriction. -/
theorem conormalRestrictIso_unit_app {A B : Scheme.{u}} (f : A ⟶ B) (O : B.Opens)
    (y : (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.obj (.op O)) :
    (conormalRestrictIso f O).hom.val.app (.op ((f ⁻¹ᵁ O).ι ⁻¹ᵁ (f ⁻¹ᵁ O)))
        (((Scheme.Modules.pullback f).obj
            (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom)).val.map
          (homOfLE ((f ⁻¹ᵁ O).ι.image_preimage_le (f ⁻¹ᵁ O))).op
            (((Scheme.Modules.pullbackPushforwardAdjunction f).unit.app
              (DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom)).val.app (.op O) y)) =
      ((Scheme.Modules.pullback (f ∣_ O)).obj
          (DCAG.ClosedImmersion.idealSheaf (f ∣_ O).toLRSHom.toShHom)).val.map
            (eqToHom (preimage_ι_preimage_eq f O)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (f ∣_ O)).unit.app
            (DCAG.ClosedImmersion.idealSheaf (f ∣_ O).toLRSHom.toShHom)).val.app
              (.op (O.ι ⁻¹ᵁ O))
          ((Restriction.restrictIdealSheafIso' f O).hom.val.app (.op (O.ι ⁻¹ᵁ O))
            ((DCAG.ClosedImmersion.idealSheaf f.toLRSHom.toShHom).val.map
              (homOfLE (O.ι.image_preimage_le O)).op y))) := by
  refine (pullbackRestrictIsoOf_unit_app f O _ _
    (Restriction.restrictIdealSheafIso' f O) y).trans ?_
  refine (PresheafOfModules.naturality_apply
    ((Scheme.Modules.pullback (f ∣_ O)).map
      (Restriction.restrictIdealSheafIso' f O).hom).val
        (eqToHom (preimage_ι_preimage_eq f O)).op _).trans ?_
  exact congrArg (fun z ↦ (((Scheme.Modules.pullback (f ∣_ O)).obj
      (DCAG.ClosedImmersion.idealSheaf (f ∣_ O).toLRSHom.toShHom)).val.map
        (eqToHom (preimage_ι_preimage_eq f O)).op) z)
    (unit_naturality_app (f ∣_ O) (Restriction.restrictIdealSheafIso' f O).hom (O.ι ⁻¹ᵁ O) _)

/-! ### The conormal sheaf of an immersion -/

/-- The map from the ideal sheaf of `i'` to the conormal sheaf of `i` is the pullback of sections,
followed by the isomorphism of `i'^* ℐ(i')` with the conormal sheaf. -/
theorem conormalQuotientMap_val_app {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    (O : U.toScheme.Opens)
    (y : (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.obj (.op O)) :
    (DCAG.Conormal.conormalQuotientMap i U i' hfac).val.app (.op O) y =
      (DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac).inv.val.app
        (.op (i' ⁻¹ᵁ O))
        (((Scheme.Modules.pullbackPushforwardAdjunction i').unit.app
          (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom)).val.app (.op O) y) :=
  rfl

/-- On sections, the isomorphism `conormalSheafRestrictIso` is the isomorphism with `i'^* ℐ(i')`
followed by `conormalRestrictIso`. -/
theorem conormalSheafRestrictIso_val_app {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    (O : U.toScheme.Opens) (W : (i' ⁻¹ᵁ O).toScheme.Opens)
    (t : ((Scheme.Modules.restrictFunctor (i' ⁻¹ᵁ O).ι).obj
      (DCAG.Conormal.conormalSheaf i)).val.obj (.op W)) :
    (conormalSheafRestrictIso i U i' hfac O).hom.val.app (.op W) t =
      (conormalRestrictIso i' O).hom.val.app (.op W)
        ((DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac).hom.val.app
          (.op ((i' ⁻¹ᵁ O).ι ''ᵁ W)) t) :=
  rfl

/-- Let an immersion `i : Z ⟶ X` factor through a closed immersion `i' : Z ⟶ U` into an open. The
isomorphism between the restriction of the conormal sheaf to the preimage of `O` and `(i' ∣_ O)^*
ℐ(i' ∣_ O)` sends the class of a section of `ℐ(i')` over `O` to the pullback of its restriction. -/
theorem conormalSheafRestrictIso_unit_app {Z X : Scheme.{u}} (i : Z ⟶ X) [IsImmersion i]
    (U : X.Opens) (i' : Z ⟶ U.toScheme) [IsClosedImmersion i'] (hfac : i' ≫ U.ι = i)
    (O : U.toScheme.Opens)
    (y : (DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.obj (.op O)) :
    (conormalSheafRestrictIso i U i' hfac O).hom.val.app
        (.op ((i' ⁻¹ᵁ O).ι ⁻¹ᵁ (i' ⁻¹ᵁ O)))
        ((DCAG.Conormal.conormalSheaf i).val.map
          (homOfLE ((i' ⁻¹ᵁ O).ι.image_preimage_le (i' ⁻¹ᵁ O))).op
            ((DCAG.Conormal.conormalQuotientMap i U i' hfac).val.app (.op O) y)) =
      ((Scheme.Modules.pullback (i' ∣_ O)).obj
          (DCAG.ClosedImmersion.idealSheaf (i' ∣_ O).toLRSHom.toShHom)).val.map
            (eqToHom (preimage_ι_preimage_eq i' O)).op
        (((Scheme.Modules.pullbackPushforwardAdjunction (i' ∣_ O)).unit.app
            (DCAG.ClosedImmersion.idealSheaf (i' ∣_ O).toLRSHom.toShHom)).val.app
              (.op (O.ι ⁻¹ᵁ O))
          ((Restriction.restrictIdealSheafIso' i' O).hom.val.app (.op (O.ι ⁻¹ᵁ O))
            ((DCAG.ClosedImmersion.idealSheaf i'.toLRSHom.toShHom).val.map
              (homOfLE (O.ι.image_preimage_le O)).op y))) := by
  refine Eq.trans (conormalSheafRestrictIso_val_app i U i' hfac O _ _) ?_
  refine Eq.trans ?_ (conormalRestrictIso_unit_app i' O y)
  refine congrArg ((conormalRestrictIso i' O).hom.val.app
    (.op ((i' ⁻¹ᵁ O).ι ⁻¹ᵁ (i' ⁻¹ᵁ O)))) ?_
  refine Eq.trans (congrArg (fun w ↦
      (DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac).hom.val.app
        (.op ((i' ⁻¹ᵁ O).ι ''ᵁ ((i' ⁻¹ᵁ O).ι ⁻¹ᵁ (i' ⁻¹ᵁ O))))
          ((DCAG.Conormal.conormalSheaf i).val.map
            (homOfLE ((i' ⁻¹ᵁ O).ι.image_preimage_le (i' ⁻¹ᵁ O))).op w))
      (conormalQuotientMap_val_app i U i' hfac O y)) ?_
  refine Eq.trans (congrArg
      ((DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac).hom.val.app
        (.op ((i' ⁻¹ᵁ O).ι ''ᵁ ((i' ⁻¹ᵁ O).ι ⁻¹ᵁ (i' ⁻¹ᵁ O)))))
      (PresheafOfModules.naturality_apply
        (DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac).inv.val
        (homOfLE ((i' ⁻¹ᵁ O).ι.image_preimage_le (i' ⁻¹ᵁ O))).op _).symm) ?_
  exact val_app_apply_congr
    (DCAG.Conormal.conormalSheafIsoPullbackIdealSheaf i U i' hfac).inv_hom_id _ _

end DCAG.Conormal.Locality
