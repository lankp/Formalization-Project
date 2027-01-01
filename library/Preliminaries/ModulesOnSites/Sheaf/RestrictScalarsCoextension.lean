/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Algebra/Category/ModuleCat/Sheaf/RestrictScalarsCoextension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Sheafification
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.ChangeOfRings
public import Mathlib.CategoryTheory.Sites.SheafHom
public import Mathlib.CategoryTheory.Sites.Subsheaf
public import Preliminaries.ModulesOnSites.Presheaf.RestrictScalarsCoextension

/-!
# Coextension of scalars for sheaves of modules

## References

* [Stacks Project, Tag 0932](https://stacks.math.columbia.edu/tag/0932)
-/

@[expose] public section

open CategoryTheory

namespace DCAG.SheafOfModules.CoextendScalars

universe u

variable {C : Type u} [Category.{u} C] {J : GrothendieckTopology C} {O O' : Sheaf J RingCat.{u}}

open DCAG.PresheafOfModules.CoextendScalars

/-- The presheaf of morphisms of groups from `O'` to `F`. -/
noncomputable def allHoms (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) : Cᵒᵖ ⥤ Type u :=
  presheafHom (O'asOModule φ.hom).presheaf F.presheaf

/-- `allHoms φ F` is a sheaf if `F` is. -/
theorem allHoms_isSheaf (φ : O ⟶ O') {F : PresheafOfModules.{u} O.obj}
    (hF : Presheaf.IsSheaf J F.presheaf) :
    Presieve.IsSheaf J (allHoms φ F) := by
  rw [← isSheaf_iff_isSheaf_of_type]
  exact Presheaf.IsSheaf.hom _ _ hF

/-! ### The `O`-linear subfunctor of `allHoms` -/

/-- The maps on sections of a section of `allHoms φ F`. -/
noncomputable def allHomsEval {φ : O ⟶ O'} {F : PresheafOfModules.{u} O.obj} {X : Cᵒᵖ}
    (η : (allHoms φ F).obj X) (W : (Over X.unop)ᵒᵖ) :
    (O'asOModule φ.hom).obj (Opposite.op W.unop.left) → F.obj (Opposite.op W.unop.left) :=
  η.app W

/-- The section `η` of `allHoms φ F` is `O`-linear. -/
def IsLin (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) (X : Cᵒᵖ)
    (η : (allHoms φ F).obj X) : Prop :=
  ∀ (W : (Over X.unop)ᵒᵖ) (r : O.obj.obj (Opposite.op W.unop.left))
    (m : (O'asOModule φ.hom).obj (Opposite.op W.unop.left)),
    allHomsEval η W (r • m) = r • allHomsEval η W m

/-- The `O`-linear sections of `allHoms φ F`. -/
noncomputable def linSub (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) :
    Subfunctor (allHoms φ F) where
  obj X := {η | IsLin φ F X η}
  map {_X _Y} i _η hη W r m := hη ((Over.map i.unop).op.obj W) r m

/-! ### The object-level bijection `coextSec φ.hom F X ≃ (linSub φ F).toFunctor.obj X` -/

/-- The sections over `X` of the coextension of scalars are the `O`-linear sections of `allHoms φ
F`. -/
noncomputable def coextSecEquiv (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) (X : Cᵒᵖ) :
    coextSec φ.hom F X ≃ (linSub φ F).toFunctor.obj X where
  toFun ψ := ⟨(PresheafOfModules.toPresheaf _).map ψ, fun W r m ↦ (ψ.app W).hom.map_smul r m⟩
  invFun η := PresheafOfModules.homMk η.1 η.2
  left_inv ψ := by
    apply PresheafOfModules.hom_ext
    intro W
    rfl
  right_inv η := by
    apply Subtype.ext
    apply NatTrans.ext
    funext W
    rfl

/-! ### Naturality of `coextSecEquiv` with respect to restriction -/

private alias mcHomHEq := DCAG.PresheafOfModules.CoextendScalars.mc_hom_heq

private alias hfunCongrHEq := DCAG.PresheafOfModules.CoextendScalars.hfun_congr_heq

private theorem eqToHomAppCast {Y : Cᵒᵖ}
    {M N : PresheafOfModules.{u} ((Over.forget Y.unop).op ⋙ O.obj)}
    (h : M = N) (V : (Over Y.unop)ᵒᵖ) :
    (eqToHom h).app V = eqToHom (congrArg (fun P ↦ P.obj V) h) := by
  subst h; rfl

/-- The restriction along `f` of a section `ψ` of the coextension of scalars is `ψ` on the objects
over the source of `f`. -/
theorem coextRestrFun_app (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (ψ : coextSec φ.hom F X) (V : (Over Y.unop)ᵒᵖ) :
    HEq ((coextRestrFun φ.hom F f ψ).app V) (ψ.app ((Over.map f.unop).op.obj V)) := by
  simp only [coextRestrFun, overRestrictIso, eqToIso.inv, eqToIso.hom,
    PresheafOfModules.comp_app, eqToHomAppCast, eqToHom_comp_heq_iff, comp_eqToHom_heq_iff]
  refine mcHomHEq (congrArg (fun M ↦ M.obj V)
    (overRestrict_objEq Y.unop X.unop f.unop (O'asOModule φ.hom)))
    (congrArg (fun M ↦ M.obj V) (overRestrict_objEq Y.unop X.unop f.unop F))
      _ _ (fun z ↦ ?_)
  refine hfunCongrHEq (congrArg (fun (M : ModuleCat (O.obj.obj _)) ↦ (M : Type u))
    (congrArg (fun M ↦ M.obj V) (overRestrict_objEq Y.unop X.unop f.unop F))) ?_
    (eqRec_heq _ z).symm
  unfold overRestrictFunctor
  simp only [PresheafOfModules.pushforward]
  rw [show (baseRingIso Y.unop X.unop f.unop).inv = 𝟙 ((Over.forget Y.unop).op ⋙ O.obj) from by
    ext W; simp [baseRingIso, Over.mapForget]]
  simp only [Functor.comp_obj, Functor.comp_map, PresheafOfModules.restrictScalars_map_app]
  exact heq_of_eq (funext fun x ↦ ModuleCat.restrictScalars.map_apply _ _ x)

/-! ### Naturality of `coextSecEquiv`: assembling into an isomorphism of presheaves of types -/

private theorem coextMap_apply_eq (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) {X Y : Cᵒᵖ}
    (f : X ⟶ Y) (ψ : coextSec φ.hom F X) :
    (coextObj φ.hom F).map f ψ = coextRestrFun φ.hom F f ψ := by
  change (ModuleCat.semilinearMapAddEquiv (RingCat.Hom.hom (O'.obj.map f)) _ _
    (coextRestrSemilinear φ.hom F f)) ψ = _
  exact LinearMap.congr_fun (congrArg ModuleCat.Hom.hom
    (ModuleCat.semilinearMapAddEquiv_apply _ _ _ (coextRestrSemilinear φ.hom F f))) ψ

/-- The presheaf of the coextension of scalars is that of the `O`-linear morphisms. -/
noncomputable def coextIsoLinSub (φ : O ⟶ O') (F : PresheafOfModules.{u} O.obj) :
    (coextObj φ.hom F).presheaf ⋙ CategoryTheory.forget AddCommGrpCat ≅ (linSub φ F).toFunctor :=
  NatIso.ofComponents (fun X ↦ Equiv.toIso (coextSecEquiv φ F X)) (by
    intro X Y f
    ext ψ
    change (((coextObj φ.hom F).presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f ≫
        (coextSecEquiv φ F Y).toIso.hom) ψ =
      ((coextSecEquiv φ F X).toIso.hom ≫ (linSub φ F).toFunctor.map f) ψ
    have e1 : (((coextObj φ.hom F).presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f ≫
        (coextSecEquiv φ F Y).toIso.hom) ψ =
        coextSecEquiv φ F Y
          (((coextObj φ.hom F).presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f ψ) :=
      (types_comp_apply _ _ ψ).trans (Equiv.toIso_hom_hom_apply _ _)
    have e2 : (((coextObj φ.hom F).presheaf ⋙ CategoryTheory.forget AddCommGrpCat).map f ψ) =
        coextRestrFun φ.hom F f ψ :=
      (PresheafOfModules.presheaf_map_apply_coe _ f ψ).trans (coextMap_apply_eq φ F f ψ)
    have e4 : ((coextSecEquiv φ F X).toIso.hom ≫ (linSub φ F).toFunctor.map f) ψ =
        (linSub φ F).toFunctor.map f (coextSecEquiv φ F X ψ) :=
      (types_comp_apply _ _ ψ).trans (congrArg ((linSub φ F).toFunctor.map f)
        (Equiv.toIso_hom_hom_apply _ _))
    rw [e1, e2, e4]
    apply Subtype.ext
    apply NatTrans.ext
    funext W
    apply ConcreteCategory.hom_ext
    intro w
    change (ConcreteCategory.hom ((coextRestrFun φ.hom F f ψ).app W)) w =
      (ConcreteCategory.hom (ψ.app ((Over.map f.unop).op.obj W))) w
    exact DFunLike.congr_fun (congrArg ConcreteCategory.hom
      (eq_of_heq (coextRestrFun_app φ F f ψ W))) w)

/-! ### `IsLin` is local: the sheaf condition for `linSub` -/

/-- If the restriction of `s` along `p` is `O`-linear, then `s(r • m)` and `r • s(m)` have the same
restriction along `p`. -/
private theorem restrict_allHomsEval_smul (φ : O ⟶ O') (F : SheafOfModules.{u} O) {U : Cᵒᵖ}
    (s : (allHoms φ F.val).obj U) (W : (Over U.unop)ᵒᵖ)
    (r : O.obj.obj (Opposite.op W.unop.left))
    (m : (O'asOModule φ.hom).obj (Opposite.op W.unop.left)) {Y : C} (p : Y ⟶ W.unop.left)
    (hlin : IsLin φ F.val (Opposite.op Y) ((allHoms φ F.val).map (p ≫ W.unop.hom).op s)) :
    F.val.restrictₛₗ p.op (allHomsEval s W (r • m)) =
      F.val.restrictₛₗ p.op (r • allHomsEval s W m) := by
  have etop : ∀ x : (O'asOModule φ.hom).obj (Opposite.op Y),
      allHomsEval ((allHoms φ F.val).map (p ≫ W.unop.hom).op s)
        (Opposite.op (Over.mk (𝟙 Y))) x =
        allHomsEval s (Opposite.op (Over.mk (p ≫ W.unop.hom))) x := fun x ↦
    DFunLike.congr_fun
      (congrArg ConcreteCategory.hom (presheafHom_map_app_op_mk_id (p ≫ W.unop.hom) s)) x
  have enat : ∀ x : (O'asOModule φ.hom).obj (Opposite.op W.unop.left),
      allHomsEval s (Opposite.op (Over.mk (p ≫ W.unop.hom)))
          ((O'asOModule φ.hom).restrictₛₗ p.op x) =
        F.val.restrictₛₗ p.op (allHomsEval s W x) := fun x ↦
    DFunLike.congr_fun
      (congrArg ConcreteCategory.hom
        (s.naturality
          (Over.homMk p (by rfl) : Over.mk (p ≫ W.unop.hom) ⟶ Over.mk W.unop.hom).op))
      x
  have key : allHomsEval s (Opposite.op (Over.mk (p ≫ W.unop.hom)))
        (O.obj.map p.op r • (O'asOModule φ.hom).restrictₛₗ p.op m) =
      O.obj.map p.op r • allHomsEval s (Opposite.op (Over.mk (p ≫ W.unop.hom)))
        ((O'asOModule φ.hom).restrictₛₗ p.op m) := by
    rw [← etop, hlin (Opposite.op (Over.mk (𝟙 Y))) (O.obj.map p.op r), etop]
  have hsmul : ∀ (M : PresheafOfModules.{u} O.obj) (x : M.obj (Opposite.op W.unop.left)),
      M.restrictₛₗ p.op (r • x) = O.obj.map p.op r • M.restrictₛₗ p.op x := fun M x ↦ by
    simp only [PresheafOfModules.restrictₛₗ_apply]
    exact PresheafOfModules.map_smul (M := M) p.op r x
  rw [← enat, hsmul (O'asOModule φ.hom), key, enat, ← hsmul F.val]

/-- The `O`-linear morphisms from `O'` to a sheaf form a sheaf. -/
theorem linSub_isSheaf (φ : O ⟶ O') (F : SheafOfModules.{u} O) :
    Presieve.IsSheaf J (linSub φ F.val).toFunctor := by
  rw [(linSub φ F.val).isSheaf_iff (allHoms_isSheaf φ F.isSheaf)]
  intro U s hs W r m
  have hcov : Sieve.pullback W.unop.hom ((linSub φ F.val).sieveOfSection s) ∈ J W.unop.left :=
    J.pullback_stable W.unop.hom hs
  have hsep : Presheaf.IsSeparated J F.val.presheaf := Presheaf.IsSheaf.isSeparated F.isSheaf
  refine hsep W.unop.left _ hcov (allHomsEval s W (r • m)) (r • allHomsEval s W m) ?_
  intro Y p hp
  exact restrict_allHomsEval_smul φ F s W r m p hp

/-! ### The sheaf condition for the internal-hom presheaf of modules -/

/-- The coextension of scalars of a sheaf is a sheaf. -/
theorem coextendScalars_isSheaf (φ : O ⟶ O') (F : SheafOfModules.{u} O) :
    Presheaf.IsSheaf J (coextObj φ.hom F.val).presheaf := by
  rw [Presheaf.isSheaf_iff_isSheaf_forget (s := CategoryTheory.forget AddCommGrpCat.{u}),
    Presheaf.isSheaf_of_iso_iff (coextIsoLinSub φ F.val), isSheaf_iff_isSheaf_of_type]
  exact linSub_isSheaf φ F

/-! ### Main Definition 2, sheaf level: the coextension-of-scalars functor -/

/-- The coextension of scalars `F ↦ Hom_O(O', F)` of sheaves of modules. -/
noncomputable def coextendScalars (φ : O ⟶ O') :
    SheafOfModules.{u} O ⥤ SheafOfModules.{u} O' where
  obj F := { val := coextObj φ.hom F.val, isSheaf := coextendScalars_isSheaf φ F }
  map {_ _} η := { val := coextFunMap φ.hom η.val }
  map_id F := by
    apply SheafOfModules.hom_ext
    exact coextFunMap_id φ.hom F.val
  map_comp η θ := by
    apply SheafOfModules.hom_ext
    exact coextFunMap_comp φ.hom η.val θ.val

/-! ### The sheaf-level Hom-bijection and the adjunction -/

/-- Morphisms `G ⟶ F` of `O`-modules are morphisms `G ⟶ Hom_O(O', F)` of `O'`-modules. -/
noncomputable def coextendScalarsSheafHomEquiv (φ : O ⟶ O') (G : SheafOfModules.{u} O')
    (F : SheafOfModules.{u} O) :
    ((SheafOfModules.restrictScalars φ).obj G ⟶ F) ≃ (G ⟶ (coextendScalars φ).obj F) where
  toFun β := ⟨homEquiv φ.hom G.val F.val β.val⟩
  invFun α := ⟨(homEquiv φ.hom G.val F.val).symm α.val⟩
  left_inv β := SheafOfModules.hom_ext ((homEquiv φ.hom G.val F.val).left_inv β.val)
  right_inv α := SheafOfModules.hom_ext ((homEquiv φ.hom G.val F.val).right_inv α.val)

/-- `coextendScalarsSheafHomEquiv` is natural in `G`. -/
theorem sheafHomEquiv_naturality_left_symm (φ : O ⟶ O') {G' G : SheafOfModules.{u} O'}
    {F : SheafOfModules.{u} O} (γ : G' ⟶ G) (β : G ⟶ (coextendScalars φ).obj F) :
    (coextendScalarsSheafHomEquiv φ G' F).symm (γ ≫ β) =
      (SheafOfModules.restrictScalars φ).map γ ≫ (coextendScalarsSheafHomEquiv φ G F).symm β := by
  apply SheafOfModules.hom_ext
  exact homEquiv_naturality_left_symm φ.hom γ.val β.val

/-- `coextendScalarsSheafHomEquiv` is natural in `F`. -/
theorem sheafHomEquiv_naturality_right (φ : O ⟶ O') {G : SheafOfModules.{u} O'}
    {F F' : SheafOfModules.{u} O} (α : (SheafOfModules.restrictScalars φ).obj G ⟶ F)
    (η : F ⟶ F') :
    coextendScalarsSheafHomEquiv φ G F' (α ≫ η) =
      coextendScalarsSheafHomEquiv φ G F α ≫ (coextendScalars φ).map η := by
  apply SheafOfModules.hom_ext
  exact homEquiv_naturality_right φ.hom α.val η.val

/-- Restriction of scalars is left adjoint to coextension of scalars. -/
@[stacks 0932 "for sheaves"]
noncomputable def restrictScalarsCoextendScalarsAdjunction (φ : O ⟶ O') :
    SheafOfModules.restrictScalars.{u} φ ⊣ coextendScalars φ :=
  Adjunction.mkOfHomEquiv
    { homEquiv := fun G F ↦ coextendScalarsSheafHomEquiv φ G F
      homEquiv_naturality_left_symm := fun γ β ↦ sheafHomEquiv_naturality_left_symm φ γ β
      homEquiv_naturality_right := fun α η ↦ sheafHomEquiv_naturality_right φ α η }

end DCAG.SheafOfModules.CoextendScalars
