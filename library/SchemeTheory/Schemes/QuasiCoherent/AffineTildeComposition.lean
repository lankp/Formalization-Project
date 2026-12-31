/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineTildeComposition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Preliminaries.Categories.CategoryTheory.Adjunction.Mates
public import SchemeTheory.Schemes.QuasiCoherent.AffineTilde

/-!
# The pullback of associated sheaves along a composition

For ring homomorphisms `f : R ⟶ S` and `g : S ⟶ T`, the isomorphism `(Spec f)^* M̃ ≅ (S ⊗_R M)~` of
`f ≫ g` is that of `f` followed by that of `g`. By adjunction this is a statement on pushforwards,
whose isomorphisms are the identity on global sections.

## Main definitions

* `AlgebraicGeometry.pushforwardSpecMapCompIso`: the pushforward along `Spec (f ≫ g)`.
* `AlgebraicGeometry.pullbackSpecMapCompIso`: the pullback along `Spec (f ≫ g)`.

## Main results

* `AlgebraicGeometry.conjugateEquiv_pullbackTildeIso_hom`: the conjugate of `pullbackTildeIso` is
  the inverse of `pushforwardΓIso`.
* `AlgebraicGeometry.pushforwardΓIso_inv_comp`: the statement on pushforwards.
* `AlgebraicGeometry.pullbackTildeIso_comp`: the statement on pullbacks.
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction
open scoped ChangeOfRings

universe u

/-- The adjunction of extension and restriction of scalars. -/
local notation "adjE" => ModuleCat.extendRestrictScalarsAdj

/-- The adjunction of pullback and pushforward. -/
local notation "adjP" => Scheme.Modules.pullbackPushforwardAdjunction

/-- The conjugate of the inverse of an isomorphism of left adjoints is the inverse of the
conjugate of the isomorphism. -/
private theorem conjugateEquiv_iso_inv {C D : Type*} [Category C] [Category D]
    {L₁ L₂ : C ⥤ D} {R₁ R₂ : D ⥤ C} {adj₁ : L₁ ⊣ R₁} {adj₂ : L₂ ⊣ R₂} {e : L₂ ≅ L₁}
    {t : R₁ ≅ R₂} (h : conjugateEquiv adj₁ adj₂ e.hom = t.hom) :
    conjugateEquiv adj₂ adj₁ e.inv = t.inv := by
  have h2 : t.hom ≫ conjugateEquiv adj₂ adj₁ e.inv = 𝟙 _ := by
    rw [← h]
    exact conjugateEquiv_comm adj₁ adj₂ e.inv_hom_id
  rw [← Category.id_comp (conjugateEquiv adj₂ adj₁ e.inv), ← t.inv_hom_id, Category.assoc, h2,
    Category.comp_id]

/-- The conjugate of `pullbackTildeIso` is the inverse of `pushforwardΓIso`. -/
theorem conjugateEquiv_pullbackTildeIso_hom (R S : CommRingCat.{u}) (f : R ⟶ S) :
    conjugateEquiv ((adjE f.hom).comp (tilde.adjunction (R := S)))
      ((tilde.adjunction (R := R)).comp
        (adjP (Spec.map f)))
      (pullbackTildeIso R S f).hom = (pushforwardΓIso R S f).inv :=
  DCAG.CategoryTheory.conjugateEquiv_leftAdjointUniq_ofNatIsoRight_hom _ _ _

/-- An isomorphism `(Spec f)^* M̃ ≅ (S ⊗_R M)~`, natural in `M`, whose conjugate is the inverse of
`pushforwardΓIso` is `pullbackTildeIso`. -/
theorem eq_pullbackTildeIso_of_conjugateEquiv (R S : CommRingCat.{u}) (f : R ⟶ S)
    (e : tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S)
    (he : conjugateEquiv ((adjE f.hom).comp
        (tilde.adjunction (R := S)))
        ((tilde.adjunction (R := R)).comp
          (adjP (Spec.map f)))
        e.hom = (pushforwardΓIso R S f).inv) :
    e = pullbackTildeIso R S f :=
  Iso.ext ((conjugateEquiv ((adjE f.hom).comp
    (tilde.adjunction (R := S))) ((tilde.adjunction (R := R)).comp
      (adjP (Spec.map f)))).injective
    (he.trans (conjugateEquiv_pullbackTildeIso_hom R S f).symm))

/-- The isomorphism of the pushforwards along equal morphisms is the identity for `rfl`. -/
private theorem pushforwardCongr_inv_eq_id {X Y : Scheme.{u}} (p : X ⟶ Y) :
    (Scheme.Modules.pushforwardCongr (rfl : p = p)).inv = 𝟙 _ := by
  refine NatTrans.ext (funext fun M ↦ Scheme.Modules.hom_ext _ _ fun U ↦ ?_)
  rw [Scheme.Modules.pushforwardCongr_inv_app_app, NatTrans.id_app,
    Scheme.Modules.Hom.id_app, eqToHom_refl, op_id]
  exact M.presheaf.map_id _

/-- For equal morphisms, the conjugate of the isomorphism of the pullbacks is the inverse of the
isomorphism of the pushforwards. -/
theorem conjugateEquiv_pullbackCongr_hom {X Y : Scheme.{u}} {p q : X ⟶ Y} (h : p = q) :
    conjugateEquiv (adjP q)
        (adjP p)
        (Scheme.Modules.pullbackCongr h).hom =
      (Scheme.Modules.pushforwardCongr h).inv := by
  subst h
  rw [pushforwardCongr_inv_eq_id,
    show (Scheme.Modules.pullbackCongr (rfl : p = p)).hom = 𝟙 _ from rfl, conjugateEquiv_id]

/-- The isomorphism of the pushforwards along equal morphisms is the identity on global sections. -/
private theorem pushforwardCongr_inv_app_appTop {X Y : Scheme.{u}} {p q : X ⟶ Y} (h : p = q)
    (M : X.Modules) (x : Γ((Scheme.Modules.pushforward q).obj M, ⊤)) :
    ((Scheme.Modules.pushforwardCongr h).inv.app M).app ⊤ x = x := by
  subst h
  rw [Scheme.Modules.pushforwardCongr_inv_app_app, eqToHom_refl, op_id]
  exact congr($(M.presheaf.map_id _) x)

/-- The pushforward along `Spec (f ≫ g)` is that along `Spec g` followed by that along `Spec f`. -/
noncomputable def pushforwardSpecMapCompIso (R S T : CommRingCat.{u}) (f : R ⟶ S)
    (g : S ⟶ T) :
    Scheme.Modules.pushforward (Spec.map g) ⋙ Scheme.Modules.pushforward (Spec.map f) ≅
      Scheme.Modules.pushforward (Spec.map (f ≫ g)) :=
  Scheme.Modules.pushforwardComp (Spec.map g) (Spec.map f) ≪≫
    (Scheme.Modules.pushforwardCongr (Spec.map_comp f g)).symm

/-- The pullback along `Spec (f ≫ g)` is that along `Spec f` followed by that along `Spec g`. -/
noncomputable def pullbackSpecMapCompIso (R S T : CommRingCat.{u}) (f : R ⟶ S)
    (g : S ⟶ T) :
    Scheme.Modules.pullback (Spec.map (f ≫ g)) ≅
      Scheme.Modules.pullback (Spec.map f) ⋙ Scheme.Modules.pullback (Spec.map g) :=
  Scheme.Modules.pullbackCongr (Spec.map_comp f g) ≪≫
    (Scheme.Modules.pullbackComp (Spec.map g) (Spec.map f)).symm

/-- The conjugate of `pullbackSpecMapCompIso` is `pushforwardSpecMapCompIso`. -/
theorem conjugateEquiv_pullbackSpecMapCompIso_hom (R S T : CommRingCat.{u})
    (f : R ⟶ S) (g : S ⟶ T) :
    conjugateEquiv
        ((adjP (Spec.map f)).comp
          (adjP (Spec.map g)))
        (adjP (Spec.map (f ≫ g)))
        (pullbackSpecMapCompIso R S T f g).hom =
      (pushforwardSpecMapCompIso R S T f g).hom := by
  rw [show (pullbackSpecMapCompIso R S T f g).hom =
      (Scheme.Modules.pullbackCongr (Spec.map_comp f g)).hom ≫
        (Scheme.Modules.pullbackComp (Spec.map g) (Spec.map f)).inv from rfl,
    ← conjugateEquiv_comp _
      (adjP (Spec.map g ≫ Spec.map f)) _,
    Scheme.Modules.conjugateEquiv_pullbackComp_inv, conjugateEquiv_pullbackCongr_hom]
  rfl

/-- The conjugate of the inverse of `ModuleCat.extendScalarsComp` is
`ModuleCat.restrictScalarsComp`. -/
private theorem conjugateEquiv_extendScalarsComp_inv (R S T : CommRingCat.{u}) (f : R ⟶ S)
    (g : S ⟶ T) :
    conjugateEquiv (adjE (f ≫ g).hom)
        ((adjE f.hom).comp
          (adjE g.hom))
        (ModuleCat.extendScalarsComp f.hom g.hom).inv =
      (ModuleCat.restrictScalarsComp f.hom g.hom).hom :=
  ((conjugateEquiv _ _).eq_symm_apply).1 rfl

/-- On global sections, `pushforwardSpecMapCompIso` is the identity. -/
private theorem pushforwardSpecMapCompIso_hom_app_appTop (R S T : CommRingCat.{u})
    (f : R ⟶ S) (g : S ⟶ T) (N : (Spec T).Modules)
    (x : Γ((Scheme.Modules.pushforward (Spec.map g) ⋙
      Scheme.Modules.pushforward (Spec.map f)).obj N, ⊤)) :
    ((pushforwardSpecMapCompIso R S T f g).hom.app N).app ⊤ x = x := by
  have h1 := congr($(Scheme.Modules.pushforwardComp_hom_app_app (Spec.map g) (Spec.map f)
    (M := N) ⊤) x)
  rw [show (pushforwardSpecMapCompIso R S T f g).hom =
      (Scheme.Modules.pushforwardComp (Spec.map g) (Spec.map f)).hom ≫
        (Scheme.Modules.pushforwardCongr (Spec.map_comp f g)).inv from rfl,
    NatTrans.comp_app, Scheme.Modules.Hom.comp_app, CategoryTheory.comp_apply, h1]
  exact pushforwardCongr_inv_app_appTop (Spec.map_comp f g) N x

/-- The inverse of `pushforwardΓIso` for `f ≫ g` is that for `g` followed by that for `f`, up to
`pushforwardSpecMapCompIso` and `ModuleCat.restrictScalarsComp`. -/
theorem pushforwardΓIso_inv_comp (R S T : CommRingCat.{u}) (f : R ⟶ S) (g : S ⟶ T) :
    (pushforwardΓIso R T (f ≫ g)).inv =
      Functor.whiskerLeft (moduleSpecΓFunctor (R := T))
          (ModuleCat.restrictScalarsComp f.hom g.hom).hom ≫
        (Functor.associator (moduleSpecΓFunctor (R := T))
          (ModuleCat.restrictScalars g.hom) (ModuleCat.restrictScalars f.hom)).inv ≫
        Functor.whiskerRight (pushforwardΓIso S T g).inv (ModuleCat.restrictScalars f.hom) ≫
        (Functor.associator (Scheme.Modules.pushforward (Spec.map g))
          (moduleSpecΓFunctor (R := S)) (ModuleCat.restrictScalars f.hom)).hom ≫
        Functor.whiskerLeft (Scheme.Modules.pushforward (Spec.map g))
          (pushforwardΓIso R S f).inv ≫
        (Functor.associator (Scheme.Modules.pushforward (Spec.map g))
          (Scheme.Modules.pushforward (Spec.map f)) (moduleSpecΓFunctor (R := R))).inv ≫
        Functor.whiskerRight (pushforwardSpecMapCompIso R S T f g).hom
          (moduleSpecΓFunctor (R := R)) := by
  ext N x
  exact (pushforwardSpecMapCompIso_hom_app_appTop R S T f g N
    (x : Γ((Scheme.Modules.pushforward (Spec.map g) ⋙
      Scheme.Modules.pushforward (Spec.map f)).obj N, ⊤))).symm

/-- For `f : R ⟶ S` and `g : S ⟶ T`, the isomorphism `pullbackTildeIso` of `f ≫ g` is that of `f`
followed by that of `g`, up to `pullbackSpecMapCompIso` and `ModuleCat.extendScalarsComp`. -/
theorem pullbackTildeIso_comp (R S T : CommRingCat.{u}) (f : R ⟶ S) (g : S ⟶ T) :
    pullbackTildeIso R T (f ≫ g) =
      Functor.isoWhiskerLeft (tilde.functor R) (pullbackSpecMapCompIso R S T f g) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (pullbackTildeIso R S f)
          (Scheme.Modules.pullback (Spec.map g)) ≪≫
        Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (ModuleCat.extendScalars f.hom) (pullbackTildeIso S T g) ≪≫
        (Functor.associator _ _ _).symm ≪≫
        Functor.isoWhiskerRight (ModuleCat.extendScalarsComp f.hom g.hom).symm
          (tilde.functor T) := by
  refine (eq_pullbackTildeIso_of_conjugateEquiv R T (f ≫ g) _ ?_).symm
  have h₀ := conjugateEquiv_whiskerLeft ((adjP (Spec.map f)).comp (adjP (Spec.map g)))
    (adjP (Spec.map (f ≫ g))) (tilde.adjunction (R := R)) (pullbackSpecMapCompIso R S T f g).hom
  rw [conjugateEquiv_pullbackSpecMapCompIso_hom] at h₀
  have h₁ := conjugateEquiv_iso_inv (conjugateEquiv_associator_hom
    (tilde.adjunction (R := R)) (adjP (Spec.map f)) (adjP (Spec.map g)))
  have h₂ := conjugateEquiv_whiskerRight ((adjE f.hom).comp (tilde.adjunction (R := S)))
    ((tilde.adjunction (R := R)).comp (adjP (Spec.map f))) (adjP (Spec.map g))
    (pullbackTildeIso R S f).hom
  rw [conjugateEquiv_pullbackTildeIso_hom] at h₂
  have h₃ := conjugateEquiv_associator_hom (adjE f.hom) (tilde.adjunction (R := S))
    (adjP (Spec.map g))
  have h₄ := conjugateEquiv_whiskerLeft ((adjE g.hom).comp (tilde.adjunction (R := T)))
    ((tilde.adjunction (R := S)).comp (adjP (Spec.map g))) (adjE f.hom)
    (pullbackTildeIso S T g).hom
  rw [conjugateEquiv_pullbackTildeIso_hom] at h₄
  have h₅ := conjugateEquiv_iso_inv (conjugateEquiv_associator_hom (adjE f.hom) (adjE g.hom)
    (tilde.adjunction (R := T)))
  have h₆ := conjugateEquiv_whiskerRight (adjE (f ≫ g).hom) ((adjE f.hom).comp (adjE g.hom))
    (tilde.adjunction (R := T)) (ModuleCat.extendScalarsComp f.hom g.hom).inv
  rw [conjugateEquiv_extendScalarsComp_inv] at h₆
  simp only [Iso.trans_hom, Iso.symm_hom, Functor.isoWhiskerLeft_hom, Functor.isoWhiskerRight_hom]
  rw [pushforwardΓIso_inv_comp R S T f g, ← h₆, ← h₅, ← h₄, ← h₃, ← h₂, ← h₁, ← h₀]
  simp only [conjugateEquiv_comp, Category.assoc]

end AlgebraicGeometry
