/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalOpenFactorizations/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.ConormalUnitTransport.Basic
public import SchemeTheory.MorphismsOfSchemes.ConormalAffineCotangent.Sections

/-!
# The conormal quotient maps of two factorizations

Let `k : Z ⟶ U` be a morphism of schemes and `j : U ⟶ V` an open immersion. The unit of the pullback
along `k ≫ j` at the ideal sheaf of `k ≫ j` is a map `ℐ(k ≫ j) ⟶ j_* ℐ(k)` followed by the direct
image of the quotient map of `k`.

## Main definitions

* `DCAG.Conormal.OpenFactorizations.idealRestrictHom`: the map `ℐ(k ≫ j) ⟶ j_* ℐ(k)`.

## Main results

* `DCAG.Conormal.OpenFactorizations.idealRestrictHom_comp_ι`: it commutes with the inclusions in the
  structure sheaves.
* `DCAG.Conormal.OpenFactorizations.unit_eq_idealRestrictHom_comp`: the factorization of the unit.
* `DCAG.Conormal.OpenFactorizations.generator_eq_of_compEq`: the same on sections.

## References

* [Stacks Project, Tag 01R3](https://stacks.math.columbia.edu/tag/01R3)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits RingedSpaceModuleAdjunction
open DCAG.PullbackPseudofunctor

universe v₁ u₁ v₂ u₂ u

namespace DCAG.Conormal.OpenFactorizations

/-- For a functor `F` and composable morphisms `x`, `y`, `z`, the composites of `a ≫ F(x ≫ y)` with
`F z` and of `a ≫ F x` with `F(y ≫ z)` agree. -/
theorem comp_map_reassoc {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
    (F : C ⥤ D) {W : D} {A B B' E : C} (a : W ⟶ F.obj A) (x : A ⟶ B) (y : B ⟶ B')
    (z : B' ⟶ E) :
    (a ≫ F.map (x ≫ y)) ≫ F.map z = (a ≫ F.map x) ≫ F.map (y ≫ z) := by
  rw [Category.assoc, Category.assoc, ← Functor.map_comp, ← Functor.map_comp, Category.assoc]

/-- For morphisms `f`, `f'` and a map `φ : f^* ℳ ⟶ 𝒫`, the map `(f' ≫ f)^* ℳ ≅ f'^* f^* ℳ ⟶ f'^* 𝒫`
is adjoint to the composite of `ℳ ⟶ f_* f^* ℳ ⟶ f_* 𝒫` and the direct image of the unit at `𝒫`. -/
theorem unit_comp_map_compIso_comp_map {X X' X'' : RingedSpace.{u, u}}
    (f : X' ⟶ X) (f' : X'' ⟶ X')
    (M : SheafOfModules.{u} (structureSheafRing X)) (P : SheafOfModules.{u} (structureSheafRing X'))
    (φ : (modulePullback f).obj M ⟶ P) :
    (modulePullbackPushforwardAdjunction (f' ≫ f)).unit.app M ≫
        (modulePushforward (f' ≫ f)).map
          ((modulePullbackCompIso f f').hom.app M ≫ (modulePullback f').map φ) =
      (modulePullbackPushforwardAdjunction f).unit.app M ≫
        (modulePushforward f).map
          (φ ≫ (modulePullbackPushforwardAdjunction f').unit.app P) := by
  have nat : φ ≫ (modulePullbackPushforwardAdjunction f').unit.app P =
      (modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M) ≫
        (modulePushforward f').map ((modulePullback f').map φ) :=
    (modulePullbackPushforwardAdjunction f').unit.naturality φ
  have h1 : (modulePullbackPushforwardAdjunction (f' ≫ f)).unit.app M ≫
      (modulePushforward (f' ≫ f)).map
        ((modulePullbackCompIso f f').hom.app M ≫ (modulePullback f').map φ) =
      (compAdjunction f f').unit.app M ≫
        (modulePushforward (f' ≫ f)).map ((modulePullback f').map φ) := by
    rw [Functor.map_comp, ← Category.assoc, unit_comp_map_modulePullbackCompIso_hom_app,
      ← compAdjunction_unit_app]
  have h2 : (modulePullbackPushforwardAdjunction f).unit.app M ≫
      (modulePushforward f).map
        (φ ≫ (modulePullbackPushforwardAdjunction f').unit.app P) =
      ((modulePullbackPushforwardAdjunction f).unit.app M ≫ (modulePushforward f).map
        ((modulePullbackPushforwardAdjunction f').unit.app ((modulePullback f).obj M))) ≫
          (modulePushforward f).map ((modulePushforward f').map ((modulePullback f').map φ)) := by
    rw [nat, Functor.map_comp, ← Category.assoc]
  exact h1.trans ((congrArg (· ≫ _) (compAdjunction_unit_app f f' M)).trans h2.symm)

/-! ### Restriction of the ideal sheaf along an open immersion, as a morphism -/

variable {Z U V : Scheme.{u}} (k : Z ⟶ U) (j : U ⟶ V) [IsOpenImmersion j]

/-- For an open immersion `j`, the map `ℐ(k ≫ j) ⟶ j_* ℐ(k)` adjoint to the isomorphism `j^* ℐ(k ≫
j) ≅ ℐ(k)`. -/
noncomputable def idealRestrictHom :
    DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom ⟶
      (modulePushforward j.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) :=
  (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
      (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≫
    (modulePushforward j.toLRSHom.toShHom).map
      (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k).hom

/-- For an open immersion `j : U ⟶ V`, the isomorphism `j^* 𝒪_V ≅ 𝒪_U` is adjoint to `𝒪_V ⟶ j_*
𝒪_U`. -/
theorem unit_comp_map_pullbackUnitIso :
    (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (SheafOfModules.unit (structureSheafRing V.toSheafedSpace)) ≫
      (modulePushforward j.toLRSHom.toShHom).map
        (DCAG.IdealSheafRestrict.pullbackUnitIso j).hom =
      SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom) :=
  DCAG.Conormal.unit_comp_map_pullbackUnitModuleIso j

/-- The map `ℐ(k ≫ j) ⟶ j_* ℐ(k)` commutes with the inclusions in the structure sheaves. -/
theorem idealRestrictHom_comp_ι :
    idealRestrictHom k j ≫
        (modulePushforward j.toLRSHom.toShHom).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom k.toLRSHom.toShHom))) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom (k ≫ j).toLRSHom.toShHom)) ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom) := by
  have nat : kernel.ι (SheafOfModules.unitToPushforwardObjUnit
        (structureSheafHom (k ≫ j).toLRSHom.toShHom)) ≫
      (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
        (SheafOfModules.unit (structureSheafRing V.toSheafedSpace)) =
      (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.app
          (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≫
        (modulePushforward j.toLRSHom.toShHom).map
          ((modulePullback j.toLRSHom.toShHom).map
            (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
              (structureSheafHom (k ≫ j).toLRSHom.toShHom)))) :=
    (modulePullbackPushforwardAdjunction j.toLRSHom.toShHom).unit.naturality _
  rw [idealRestrictHom, Category.assoc, ← Functor.map_comp,
    DCAG.IdealSheafRestrict.pullbackIdealSheafIso_hom_comp_ι, Functor.map_comp,
    ← Category.assoc, ← nat, Category.assoc]
  exact congrArg (kernel.ι _ ≫ ·) (unit_comp_map_pullbackUnitIso j)

/-! ### The sheaf-level factorization identity -/

/-- The isomorphism `(k ≫ j)^* ℐ(k ≫ j) ≅ k^* ℐ(k)` is `(k ≫ j)^* ≅ k^* j^*` followed by the
pullback of `j^* ℐ(k ≫ j) ≅ ℐ(k)`. -/
theorem pullbackIdealSheafCompIso_hom :
    (DCAG.Conormal.pullbackIdealSheafCompIso k j).hom =
      (modulePullbackCompIso j.toLRSHom.toShHom k.toLRSHom.toShHom).hom.app
          (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) ≫
        (modulePullback k.toLRSHom.toShHom).map
          (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k).hom :=
  rfl

/-- The direct image along `k ≫ j` of the inverse of `pullbackIdealSheafCompIso k j` is the direct
image along `j` of that along `k`. -/
theorem pushforward_comp_map_compIso_inv :
    (modulePushforward (k.toLRSHom.toShHom ≫ j.toLRSHom.toShHom)).map
        (DCAG.Conormal.pullbackIdealSheafCompIso k j).inv =
      (modulePushforward j.toLRSHom.toShHom).map
        ((modulePushforward k.toLRSHom.toShHom).map
          (DCAG.Conormal.pullbackIdealSheafCompIso k j).inv) :=
  rfl

/-- For a morphism `k` and an open immersion `j`, the unit of the pullback along `k ≫ j` at `ℐ(k ≫
j)` is the map `ℐ(k ≫ j) ⟶ j_* ℐ(k)` followed by the direct image along `j` of the unit at `ℐ(k)`.
-/
theorem unit_eq_idealRestrictHom_comp :
    (modulePullbackPushforwardAdjunction (k ≫ j).toLRSHom.toShHom).unit.app
        (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom) =
      idealRestrictHom k j ≫
        (modulePushforward j.toLRSHom.toShHom).map
          ((modulePullbackPushforwardAdjunction k.toLRSHom.toShHom).unit.app
              (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) ≫
            (modulePushforward k.toLRSHom.toShHom).map
              (DCAG.Conormal.pullbackIdealSheafCompIso k j).inv) := by
  have hU := unit_comp_map_compIso_comp_map j.toLRSHom.toShHom k.toLRSHom.toShHom
    (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom)
    (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom)
    (DCAG.IdealSheafRestrict.pullbackIdealSheafIso j k).hom
  rw [← pullbackIdealSheafCompIso_hom] at hU
  have h := (Iso.eq_comp_inv ((modulePushforward
      (k.toLRSHom.toShHom ≫ j.toLRSHom.toShHom)).mapIso
      (DCAG.Conormal.pullbackIdealSheafCompIso k j))).mpr hU
  rw [Functor.mapIso_inv] at h
  refine h.trans ?_
  rw [pushforward_comp_map_compIso_inv, idealRestrictHom]
  exact comp_map_reassoc (modulePushforward j.toLRSHom.toShHom) _ _ _ _

/-! ### The factorization presented by an equation -/

/-- For an open immersion `j` and `L = k ≫ j`, the map `ℐ(L) ⟶ j_* ℐ(k)`. -/
noncomputable def idealRestrictHomOfCompEq (L : Z ⟶ V) (hL : k ≫ j = L) :
    DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom ⟶
      (modulePushforward j.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) := by
  subst hL
  exact idealRestrictHom k j

/-- For `L = k ≫ j`, the map `ℐ(L) ⟶ j_* ℐ(k)` commutes with the inclusions in the structure
sheaves. -/
theorem idealRestrictHomOfCompEq_comp_ι (L : Z ⟶ V) (hL : k ≫ j = L) :
    idealRestrictHomOfCompEq k j L hL ≫
        (modulePushforward j.toLRSHom.toShHom).map
          (kernel.ι (SheafOfModules.unitToPushforwardObjUnit
            (structureSheafHom k.toLRSHom.toShHom))) =
      kernel.ι (SheafOfModules.unitToPushforwardObjUnit
          (structureSheafHom L.toLRSHom.toShHom)) ≫
        SheafOfModules.unitToPushforwardObjUnit (structureSheafHom j.toLRSHom.toShHom) := by
  subst hL
  exact idealRestrictHom_comp_ι k j

/-! ### The section-level factorization identity -/

/-- Let `L = k ≫ j` with `j` an open immersion. If a section `y` of `ℐ(L)` over `O` restricts to the
section `x` of `ℐ(k)` over `j⁻¹O`, then `y` and `x` give the same section of `L^* ℐ(L) ≅ k^* ℐ(k)`.
-/
theorem generator_eq_of_compEq (L : Z ⟶ V) (hL : k ≫ j = L)
    (O : V.Opens) (T : Z.Opens) (hT : T ≤ L ⁻¹ᵁ O) (hT' : T ≤ k ⁻¹ᵁ (j ⁻¹ᵁ O))
    (y : (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom).val.obj (.op O))
    (x : (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom).val.obj (.op (j ⁻¹ᵁ O)))
    (hxy : (idealRestrictHomOfCompEq k j L hL).val.app (.op O) y = x) :
    ((modulePullback L.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom)).val.map (homOfLE hT).op
        (((modulePullbackPushforwardAdjunction L.toLRSHom.toShHom).unit.app
          (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom)).val.app (.op O) y) =
      ((modulePullback L.toLRSHom.toShHom).obj
        (DCAG.ClosedImmersion.idealSheaf L.toLRSHom.toShHom)).val.map (homOfLE hT').op
        (((modulePullbackPushforwardAdjunction k.toLRSHom.toShHom).unit.app
              (DCAG.ClosedImmersion.idealSheaf k.toLRSHom.toShHom) ≫
            (modulePushforward k.toLRSHom.toShHom).map
              (DCAG.Conormal.pullbackIdealSheafIsoOfCompEq k j L hL).inv).val.app
          (.op (j ⁻¹ᵁ O)) x) := by
  subst hL
  subst hxy
  exact congrArg (((modulePullback (k ≫ j).toLRSHom.toShHom).obj
      (DCAG.ClosedImmersion.idealSheaf (k ≫ j).toLRSHom.toShHom)).val.map (homOfLE hT).op)
    (congr($(unit_eq_idealRestrictHom_comp k j).val.app (.op O) y))

end DCAG.Conormal.OpenFactorizations
