/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/ModuleEtaleBaseChangeHFace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModulePullbackSetSheaf
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.EtaleModuleUnitCompLaw
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleEtaleBaseChangeUnitSquare
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulePushforwardCompIsoSheafTransfer
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.SmallEtaleSetBaseChangeMate
public import AlgebraicSpaceTheory.PushoutsOfAlgebraicSpaces.Spaces.Pushouts.FormalGlueingModulesFlatBaseChange
public import Preliminaries.Categories.Adjunction.MatesCubeComponents
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardEssentialSurjectivity

/-!
# Étale base change of direct images of modules

Let `X'` be the fibre product of algebraic spaces `X` and `Y'` over `Y`, with projections
`i : X' ⟶ X` and `f' : X' ⟶ Y'`, for `f : X ⟶ Y` and `g : Y' ⟶ Y` étale. The base change map
`g^* f_* ⟶ f'_* i^*` of modules is an isomorphism. The forgetful functor to sheaves of sets reflects
isomorphisms, and the statement for sheaves of sets is known.

## Main results

* `AlgebraicGeometry.Space.moduleSheafFunctor_map_modulePushforwardSquareComparison`: the forgetful
  functor carries the comparison of the composite direct images around a commutative square to that
  for sheaves of sets.
* `AlgebraicGeometry.Space.isIso_moduleBaseChangeMap_of_isEtale`: the base change map is an
  isomorphism.

## References

* [Stacks Project, Tag 03G2](https://stacks.math.columbia.edu/tag/03G2)
* [Stacks Project, Tag 03LR](https://stacks.math.columbia.edu/tag/03LR)
* [Stacks Project, Tag 03LU](https://stacks.math.columbia.edu/tag/03LU)
* [Stacks Project, Tag 03LW](https://stacks.math.columbia.edu/tag/03LW)
* [Stacks Project, Tag 03LX](https://stacks.math.columbia.edu/tag/03LX)
-/

@[expose] public section

open CategoryTheory CategoryTheory.TwoSquare

universe u

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The forgetful functor from `𝒪_Z`-modules to sheaves of sets on the small étale site of `Z`. -/
noncomputable abbrev moduleSetSheafFunctor (Z : AlgebraicSpaces B S hS) :
    Modules.{u, u} B S hS Z.1 Z.2 ⥤ Sheaf (SmallEtale.topology B S hS Z.1) (Type u) :=
  Sheaf.moduleSheafFunctor.{u, u, u + 1} (structureRingSheaf B S hS Z)

section Factors

variable {A M Z : AlgebraicSpaces B S hS}

/-- The inverse of the isomorphism of `a_*` followed by `b_*` with `(a ≫ b)_*`, followed by the
isomorphism, is the identity on sections. -/
private theorem modulePushforwardCompIso_inv_hom_comp_val_app (a : A ⟶ M) (b : M ⟶ Z)
    (N : Modules.{u, u} B S hS A.1 A.2) (W : (SmallEtale B S hS Z.1)ᵒᵖ)
    (x : ((modulePushforward B S hS (a ≫ b)).obj N).val.obj W) :
    (((modulePushforwardCompIso B S hS a b).inv.app N ≫
          (modulePushforwardCompIso B S hS a b).hom.app N)).val.app W x =
      (CategoryStruct.id ((modulePushforward B S hS (a ≫ b)).obj N)).val.app W x :=
  modulesHom_val_app_congr ((modulePushforwardCompIso B S hS a b).inv_hom_id_app N) W x

/-- The isomorphism of `a_*` followed by `b_*` with `(a ≫ b)_*` cancels its inverse on sections. -/
private theorem modulePushforwardCompIso_hom_inv_val_app (a : A ⟶ M) (b : M ⟶ Z)
    (N : Modules.{u, u} B S hS A.1 A.2) (W : (SmallEtale B S hS Z.1)ᵒᵖ)
    (x : ((modulePushforward B S hS (a ≫ b)).obj N).val.obj W) :
    ((modulePushforwardCompIso B S hS a b).hom.app N).val.app W
        (((modulePushforwardCompIso B S hS a b).inv.app N).val.app W x) = x :=
  (modulesHom_comp_val_app_apply ((modulePushforwardCompIso B S hS a b).inv.app N)
        ((modulePushforwardCompIso B S hS a b).hom.app N) W x).symm.trans
    ((modulePushforwardCompIso_inv_hom_comp_val_app B S hS a b N W x).trans
      (modulesHom_id_val_app_apply W x))

/-- The inverse of the isomorphism of `a_*` followed by `b_*` with `(a ≫ b)_*` is that for sheaves
of sets, on sections. -/
private theorem modulePushforwardCompIso_inv_app_val_app (a : A ⟶ M) (b : M ⟶ Z)
    (N : Modules.{u, u} B S hS A.1 A.2) (W : (SmallEtale B S hS Z.1)ᵒᵖ)
    (x : ((modulePushforward B S hS (a ≫ b)).obj N).val.obj W) :
    ((modulePushforwardCompIso B S hS a b).inv.app N).val.app W x =
      ((smallEtaleDirectImageCompIso B S hS a b).inv.app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj N)).hom.app W x :=
  (Sheaf.iso_inv_hom_app_apply
        ((smallEtaleDirectImageCompIso B S hS a b).app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj N)) W
        (((modulePushforwardCompIso B S hS a b).inv.app N).val.app W x)).symm.trans
    (congrArg
      (fun y ↦ ((smallEtaleDirectImageCompIso B S hS a b).inv.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj N)).hom.app W y)
      ((modulePushforwardCompIso_hom_app_val_app B S hS a b N W
            (((modulePushforwardCompIso B S hS a b).inv.app N).val.app W x)).symm.trans
        (modulePushforwardCompIso_hom_inv_val_app B S hS a b N W x)))

/-- The transport of the direct image of modules along an equality of morphisms is that for sheaves
of sets, on sections. -/
private theorem eqToHom_modulePushforward_app_val_app {k k' : A ⟶ Z} (w : k = k')
    (N : Modules.{u, u} B S hS A.1 A.2) (W : (SmallEtale B S hS Z.1)ᵒᵖ)
    (x : ((modulePushforward B S hS k).obj N).val.obj W) :
    ((eqToHom (congrArg (fun m : A ⟶ Z ↦ modulePushforward B S hS m) w)).app N).val.app W x =
      ((eqToHom (congrArg (fun m : A ⟶ Z ↦ smallEtaleDirectImage B S hS m) w)).app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS A)).obj N)).hom.app W x :=
  Sheaf.hom_congr_app_apply
    (moduleSheafFunctor_map_eqToHom_modulePushforward_app B S hS w N) W x

end Factors

section Square

variable {X Y X' Y' : AlgebraicSpaces B S hS}
  (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The components of a composite of three natural transformations. -/
private theorem natTrans_comp_comp_app {C D : Type*} [Category C] [Category D] {F G H K : C ⥤ D}
    (α : F ⟶ G) (β : G ⟶ H) (γ : H ⟶ K) (X : C) :
    (α ≫ β ≫ γ).app X = α.app X ≫ β.app X ≫ γ.app X :=
  rfl

/-- The first two factors of the comparison of the composite direct images around the square, on
sections. -/
private theorem squareComparison_val_app_head (w : i ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2) (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (x : ((modulePushforward B S hS i ⋙ modulePushforward B S hS f).obj N).val.obj W) :
    ((eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) w)).app N).val.app W
        (((modulePushforwardCompIso B S hS i f).hom.app N).val.app W x) =
      ((eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w)).app
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N)).hom.app W
        (((smallEtaleDirectImageCompIso B S hS i f).hom.app
          ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N)).hom.app W x) :=
  (eqToHom_modulePushforward_app_val_app B S hS w N W
        (((modulePushforwardCompIso B S hS i f).hom.app N).val.app W x)).trans
    (congrArg
      (fun z ↦ ((eqToHom
          (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w)).app
            ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N)).hom.app W z)
      (modulePushforwardCompIso_hom_app_val_app B S hS i f N W x))

/-- The comparison of the composite direct images of modules around the square, as a composite. -/
private theorem modulePushforwardSquareComparison_spec (w : i ≫ f = f' ≫ g) :
    modulePushforwardSquareComparison B S hS i f' f g w =
      (modulePushforwardCompIso B S hS i f).hom ≫
        eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) w) ≫
        (modulePushforwardCompIso B S hS f' g).inv :=
  rfl

/-- The comparison of the composite direct images of modules around the square on sections, as a
composite of maps. -/
private theorem modulePushforwardSquareComparison_val_app_split (w : i ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2) (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (x : ((modulePushforward B S hS i ⋙ modulePushforward B S hS f).obj N).val.obj W) :
    ((modulePushforwardSquareComparison B S hS i f' f g w).app N).val.app W x =
      ((modulePushforwardCompIso B S hS f' g).inv.app N).val.app W
        (((eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) w)).app N).val.app W
          (((modulePushforwardCompIso B S hS i f).hom.app N).val.app W x)) :=
  (modulesHom_val_app_congr
        ((NatTrans.congr_app (modulePushforwardSquareComparison_spec B S hS i f' f g w) N).trans
          (natTrans_comp_comp_app _ _ _ N)) W x).trans
    ((modulesHom_comp_val_app_apply _ _ W x).trans
      (modulesHom_comp_val_app_apply _ _ W
        (((modulePushforwardCompIso B S hS i f).hom.app N).val.app W x)))

/-- The comparison of the composite direct images of sheaves of sets around the square on sections,
as a composite of maps. -/
private theorem smallSetSquareComparison_hom_app_apply (w : i ≫ f = f' ≫ g)
    (P : Sheaf (SmallEtale.topology B S hS X'.1) (Type u))
    (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (x : ((smallEtaleDirectImage B S hS i ⋙ smallEtaleDirectImage B S hS f).obj P).obj.obj W) :
    (((smallEtaleDirectImageCompIso B S hS i f).hom ≫
            eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w) ≫
            (smallEtaleDirectImageCompIso B S hS f' g).inv).app P).hom.app W x =
      ((smallEtaleDirectImageCompIso B S hS f' g).inv.app P).hom.app W
        (((eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w)).app P).hom.app W
          (((smallEtaleDirectImageCompIso B S hS i f).hom.app P).hom.app W x)) :=
  (Sheaf.hom_congr_app_apply (natTrans_comp_comp_app _ _ _ P) W x).trans
    ((Sheaf.comp_hom_app_apply _ _ W x).trans
      (Sheaf.comp_hom_app_apply _ _ W
        (((smallEtaleDirectImageCompIso B S hS i f).hom.app P).hom.app W x)))

/-- The comparison of the composite direct images of modules around a commutative square is that for
sheaves of sets, on sections. -/
theorem modulePushforwardSquareComparison_val_app (w : i ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2) (W : (SmallEtale B S hS Y.1)ᵒᵖ)
    (x : ((modulePushforward B S hS i ⋙ modulePushforward B S hS f).obj N).val.obj W) :
    ((modulePushforwardSquareComparison B S hS i f' f g w).app N).val.app W x =
      (((smallEtaleDirectImageCompIso B S hS i f).hom ≫
            eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w) ≫
            (smallEtaleDirectImageCompIso B S hS f' g).inv).app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N)).hom.app W x :=
  ((modulePushforwardSquareComparison_val_app_split B S hS i f' f g w N W x).trans
      ((modulePushforwardCompIso_inv_app_val_app B S hS f' g N W
            (((eqToHom (congrArg (fun k : X' ⟶ Y ↦ modulePushforward B S hS k) w)).app N).val.app
              W (((modulePushforwardCompIso B S hS i f).hom.app N).val.app W x))).trans
        (congrArg
          (fun z ↦ ((smallEtaleDirectImageCompIso B S hS f' g).inv.app
              ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N)).hom.app W z)
          (squareComparison_val_app_head B S hS i f' f g w N W x)))).trans
    (smallSetSquareComparison_hom_app_apply B S hS i f' f g w
      ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N) W x).symm

/-- The forgetful functor carries the comparison of the composite direct images of modules around a
commutative square to that for sheaves of sets. -/
theorem moduleSheafFunctor_map_modulePushforwardSquareComparison (w : i ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2) :
    (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Y)).map
        ((modulePushforwardSquareComparison B S hS i f' f g w).app N) =
      ((smallEtaleDirectImageCompIso B S hS i f).hom ≫
          eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w) ≫
          (smallEtaleDirectImageCompIso B S hS f' g).inv).app
        ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS X')).obj N) :=
  DCAG.Sheaves.RingedToposModules.moduleSheafFunctor_map_eq_of_val_app.{u, u, u + 1} _ _
    (modulePushforwardSquareComparison_val_app B S hS i f' f g w N)

/-- The functor `moduleSetSheafFunctor` agrees with `Sheaf.moduleSheafFunctor` on morphisms. -/
private theorem moduleSetSheafFunctor_map (Z : AlgebraicSpaces B S hS)
    {M N : Modules.{u, u} B S hS Z.1 Z.2} (φ : M ⟶ N) :
    (moduleSetSheafFunctor B S hS Z).map φ =
      (Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).map φ :=
  rfl

/-- The functors `moduleSetSheafFunctor` and `Sheaf.moduleSheafFunctor` give the same component of a
natural transformation. -/
private theorem natTrans_app_moduleSetSheafFunctor_obj {Z W : AlgebraicSpaces B S hS}
    {P Q : Sheaf (SmallEtale.topology B S hS Z.1) (Type u) ⥤
      Sheaf (SmallEtale.topology B S hS W.1) (Type u)} (θ : P ⟶ Q)
    (N : Modules.{u, u} B S hS Z.1 Z.2) :
    θ.app ((moduleSetSheafFunctor B S hS Z).obj N) =
      θ.app ((Sheaf.moduleSheafFunctor (structureRingSheaf B S hS Z)).obj N) :=
  rfl

/-- The functor `moduleSetSheafFunctor` carries the comparison of the composite direct images of
modules around a commutative square to that for sheaves of sets. -/
theorem moduleSetSheafFunctor_map_modulePushforwardSquareComparison (w : i ≫ f = f' ≫ g)
    (N : Modules.{u, u} B S hS X'.1 X'.2) :
    (moduleSetSheafFunctor B S hS Y).map
        ((modulePushforwardSquareComparison B S hS i f' f g w).app N) =
      ((smallEtaleDirectImageCompIso B S hS i f).hom ≫
          eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w) ≫
          (smallEtaleDirectImageCompIso B S hS f' g).inv).app
        ((moduleSetSheafFunctor B S hS X').obj N) :=
  ((moduleSetSheafFunctor_map B S hS Y
          ((modulePushforwardSquareComparison B S hS i f' f g w).app N)).trans
      (moduleSheafFunctor_map_modulePushforwardSquareComparison B S hS i f' f g w N)).trans
    (natTrans_app_moduleSetSheafFunctor_obj B S hS ((smallEtaleDirectImageCompIso B S hS i f).hom ≫
      eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w) ≫
      (smallEtaleDirectImageCompIso B S hS f' g).inv) N).symm

end Square

section Cube

section Tau

variable {U V : AlgebraicSpaces B S hS}

/-- The isomorphism between the underlying sheaf of sets of `h^* M` and the restriction of that of
`M`, for `h` étale, as a square of functors. -/
noncomputable def moduleSheafTauFace (h : U ⟶ V) (hh : IsEtale B S hS h.hom) :
    TwoSquare (moduleSetSheafFunctor B S hS V)
      (modulePullback B S hS h) (smallEtaleSetRestriction B S hS h hh)
      (moduleSetSheafFunctor B S hS U) :=
  TwoSquare.mk _ _ _ _
    (Functor.whiskerRight (modulePullbackIsoEtaleModulePullback B S hS h hh).inv
      (moduleSetSheafFunctor B S hS U))

/-- The square `moduleSheafTauFace` is invertible. -/
theorem isIso_moduleSheafTauFace (h : U ⟶ V) (hh : IsEtale B S hS h.hom) :
    IsIso (moduleSheafTauFace B S hS h hh) :=
  inferInstanceAs (IsIso (Functor.isoWhiskerRight
    (modulePullbackIsoEtaleModulePullback B S hS h hh).symm
    (moduleSetSheafFunctor B S hS U)).hom)

/-- Under the adjunctions between pullback and direct image, `moduleSheafTauFace` corresponds to the
identity. -/
theorem mateEquiv_moduleSheafTauFace_app (h : U ⟶ V) (hh : IsEtale B S hS h.hom)
    (M : Modules.{u, u} B S hS U.1 U.2) :
    (mateEquiv (modulePullbackAdjunction B S hS h)
        (smallEtaleSetRestrictionAdjunction B S hS h hh)
        (moduleSheafTauFace B S hS h hh)).app M =
      CategoryStruct.id ((moduleSetSheafFunctor B S hS V).obj
        ((modulePushforward B S hS h).obj M)) :=
  CategoryTheory.NatTrans.congr_app
    (mateEquiv_moduleSheafFunctor_modulePullbackIso B S hS h hh) M

end Tau

section Vertical

variable {U V : AlgebraicSpaces B S hS}

/-- The identity between the underlying sheaf of sets of `h_* M` and the direct image of that of
`M`. -/
noncomputable def moduleSheafVerticalFace (h : U ⟶ V) :
    modulePushforward B S hS h ⋙ (moduleSetSheafFunctor B S hS V) ⟶
      (moduleSetSheafFunctor B S hS U) ⋙ smallEtaleDirectImage B S hS h :=
  CategoryStruct.id _

/-- The inverse of `moduleSheafVerticalFace`. -/
noncomputable def moduleSheafVerticalFace' (h : U ⟶ V) :
    (moduleSetSheafFunctor B S hS U) ⋙ smallEtaleDirectImage B S hS h ⟶
      modulePushforward B S hS h ⋙ (moduleSetSheafFunctor B S hS V) :=
  CategoryStruct.id _

/-- The morphism `moduleSheafVerticalFace` is invertible. -/
theorem isIso_moduleSheafVerticalFace (h : U ⟶ V) :
    IsIso (moduleSheafVerticalFace B S hS h) :=
  inferInstanceAs (IsIso (CategoryStruct.id
    (modulePushforward B S hS h ⋙ (moduleSetSheafFunctor B S hS V))))

/-- The morphism `moduleSheafVerticalFace'` is invertible. -/
theorem isIso_moduleSheafVerticalFace' (h : U ⟶ V) :
    IsIso (moduleSheafVerticalFace' B S hS h) :=
  inferInstanceAs (IsIso (CategoryStruct.id
    ((moduleSetSheafFunctor B S hS U) ⋙ smallEtaleDirectImage B S hS h)))

/-- The components of `moduleSheafVerticalFace`. -/
theorem moduleSheafVerticalFace_app (h : U ⟶ V) (M : Modules.{u, u} B S hS U.1 U.2) :
    (moduleSheafVerticalFace B S hS h).app M =
      CategoryStruct.id ((modulePushforward B S hS h ⋙
        (moduleSetSheafFunctor B S hS V)).obj M) :=
  rfl

/-- The components of `moduleSheafVerticalFace'`. -/
theorem moduleSheafVerticalFace'_app (h : U ⟶ V) (M : Modules.{u, u} B S hS U.1 U.2) :
    (moduleSheafVerticalFace' B S hS h).app M =
      CategoryStruct.id (((moduleSetSheafFunctor B S hS U) ⋙
        smallEtaleDirectImage B S hS h).obj M) :=
  rfl

end Vertical

variable {X Y X' Y' : AlgebraicSpaces B S hS}
  (i : X' ⟶ X) (f' : X' ⟶ Y') (f : X ⟶ Y) (g : Y' ⟶ Y)

/-- The forgetful functor from modules to sheaves of sets on the small étale site of an algebraic
space reflects isomorphisms. -/
theorem reflectsIsomorphisms_moduleSheafFunctor (Z : AlgebraicSpaces B S hS) :
    Functor.ReflectsIsomorphisms (moduleSetSheafFunctor B S hS Z) :=
  ⟨fun {_ _} φ hφ ↦
    DCAG.Sheaves.PushforwardEssentialImage.isIso_of_isIso_moduleSheafFunctor_map
      (R := structureRingSheaf B S hS Z) φ hφ⟩

/-- Identities in a composite cancel. -/
private theorem id_comp_map_id_comp_comp_map_id {C D E : Type*} [Category* C] [Category* D]
    [Category* E] (F : C ⥤ E) (G : D ⥤ E) {P : C} {Q : D} {x y : F.obj P ⟶ G.obj Q} (h : x = y) :
    𝟙 (F.obj P) ≫ F.map (𝟙 P) ≫ x ≫ G.map (𝟙 Q) = y ≫ 𝟙 (G.obj Q) := by
  simp only [h, CategoryTheory.Functor.map_id, Category.id_comp, Category.comp_id]

/-- The comparisons of the composite direct images around the square for modules and for sheaves of
sets agree under the comparisons of the pullbacks and direct images. -/
private theorem cubeComponents_moduleSheafFunctor (w : i ≫ f = f' ≫ g) (hg : IsEtale B S hS g.hom)
    (hi : IsEtale B S hS i.hom) (N : Modules.{u, u} B S hS X'.1 X'.2) :
    (moduleSheafVerticalFace B S hS f).app ((modulePushforward B S hS i).obj N) ≫
        (smallEtaleDirectImage B S hS f).map
          ((mateEquiv (modulePullbackAdjunction B S hS i)
            (smallEtaleSetRestrictionAdjunction B S hS i hi)
            (moduleSheafTauFace B S hS i hi)).app N) ≫
        (TwoSquare.mk (smallEtaleDirectImage B S hS i) (smallEtaleDirectImage B S hS f')
            (smallEtaleDirectImage B S hS f) (smallEtaleDirectImage B S hS g)
            ((smallEtaleDirectImageCompIso B S hS i f).hom ≫
              eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) w) ≫
              (smallEtaleDirectImageCompIso B S hS f' g).inv)).app
          ((moduleSetSheafFunctor B S hS X').obj N) ≫
        (smallEtaleDirectImage B S hS g).map
          ((moduleSheafVerticalFace' B S hS f').app N) =
      (moduleSetSheafFunctor B S hS Y).map
          ((TwoSquare.mk (modulePushforward B S hS i) (modulePushforward B S hS f')
            (modulePushforward B S hS f) (modulePushforward B S hS g)
            (modulePushforwardSquareComparison B S hS i f' f g w)).app N) ≫
        (mateEquiv (modulePullbackAdjunction B S hS g)
          (smallEtaleSetRestrictionAdjunction B S hS g hg)
          (moduleSheafTauFace B S hS g hg)).app
          ((modulePushforward B S hS f').obj N) := by
  rw [mateEquiv_moduleSheafTauFace_app B S hS i hi N,
    mateEquiv_moduleSheafTauFace_app B S hS g hg ((modulePushforward B S hS f').obj N),
    moduleSheafVerticalFace_app B S hS f ((modulePushforward B S hS i).obj N),
    moduleSheafVerticalFace'_app B S hS f' N]
  exact id_comp_map_id_comp_comp_map_id (smallEtaleDirectImage B S hS f)
    (smallEtaleDirectImage B S hS g)
    (moduleSetSheafFunctor_map_modulePushforwardSquareComparison B S hS i f' f g w N).symm

/-- For a cartesian square of algebraic spaces with `g` étale, the base change map
`g^* f_* ⟶ f'_* i^*` of modules is an isomorphism. -/
theorem isIso_moduleBaseChangeMap_of_isEtale (sq : IsPullback i f' f g)
    (hg : IsEtale B S hS g.hom) : IsIso (moduleBaseChangeMap f g f' i sq.w) :=
  have hi := isEtale_of_isPullback B S hS f' i g f sq.flip hg
  DCAG.CategoryTheory.isIso_mateEquiv_symm_of_app
    (C := Modules.{u, u} B S hS X.1 X.2) (D := Modules.{u, u} B S hS X'.1 X'.2)
    (E := Modules.{u, u} B S hS Y.1 Y.2) (F := Modules.{u, u} B S hS Y'.1 Y'.2)
    (modulePullbackAdjunction B S hS i) (modulePullbackAdjunction B S hS g)
    (smallEtaleSetRestrictionAdjunction B S hS i hi)
    (smallEtaleSetRestrictionAdjunction B S hS g hg) (moduleSheafTauFace B S hS i hi)
    (moduleSheafTauFace B S hS g hg) (moduleSheafVerticalFace B S hS f)
    (moduleSheafVerticalFace' B S hS f')
    (TwoSquare.mk (modulePushforward B S hS i) (modulePushforward B S hS f')
      (modulePushforward B S hS f) (modulePushforward B S hS g)
      (modulePushforwardSquareComparison B S hS i f' f g sq.w))
    (TwoSquare.mk (smallEtaleDirectImage B S hS i) (smallEtaleDirectImage B S hS f')
          (smallEtaleDirectImage B S hS f) (smallEtaleDirectImage B S hS g)
          ((smallEtaleDirectImageCompIso B S hS i f).hom ≫
            eqToHom (congrArg (fun k : X' ⟶ Y ↦ smallEtaleDirectImage B S hS k) sq.w) ≫
            (smallEtaleDirectImageCompIso B S hS f' g).inv))
    (reflectsIsomorphisms_moduleSheafFunctor B S hS Y')
    (isIso_moduleSheafTauFace B S hS i hi) (isIso_moduleSheafTauFace B S hS g hg)
    (isIso_moduleSheafVerticalFace B S hS f) (isIso_moduleSheafVerticalFace' B S hS f')
    (isIso_mateEquiv_symm_smallSetPushforwardCompSquare B S hS i f' f g sq hg)
    (cubeComponents_moduleSheafFunctor B S hS i f' f g sq.w hg hi)

end Cube

end AlgebraicGeometry.Space
