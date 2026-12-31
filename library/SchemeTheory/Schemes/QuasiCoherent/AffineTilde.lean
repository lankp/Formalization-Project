/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/QuasiCoherent/AffineTilde.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Tilde
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import Preliminaries.Tags.StacksAttribute

/-!
# Pullback and pushforward of associated sheaves along a map of affine schemes

Let `φ : R ⟶ S` be a homomorphism of rings.  The pullback of `M̃` along `Spec φ` is the sheaf
associated to `S ⊗_R M`, and the pushforward of `Ñ` is the sheaf associated to `N` as an `R`-module.

## Main definitions

* `AlgebraicGeometry.pullbackTildeIso`, `AlgebraicGeometry.pushforwardTildeIso`: these isomorphisms,
  natural in the module
* `AlgebraicGeometry.pushforwardΓIso`: pushforward restricts the scalars on global sections.

## Main results

* `AlgebraicGeometry.pullbackTildeIso_hom_app_unit_toOpen`,
  `AlgebraicGeometry.pushforwardTildeNatTrans_app_toOpen`: on global sections the isomorphisms send
  `m` to `1 ⊗ m`, and `n` to `n`.

## References

* [Stacks Project, Tag 01I9](https://stacks.math.columbia.edu/tag/01I9)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open AlgebraicGeometry CategoryTheory
open RingedSpaceModuleAdjunction
open scoped ChangeOfRings

universe u

/-- The global sections of a pushforward along `Spec φ` are the global sections of the module
itself, with the scalars restricted along `φ`; the underlying map is the identity. -/
def pushforwardΓLinearEquiv
    (R S : CommRingCat.{u}) (φ : R ⟶ S) (N : (Spec S).Modules) :
    ((moduleSpecΓFunctor (R := R)).obj
        ((Scheme.Modules.pushforward (Spec.map φ)).obj N)) ≃ₗ[R]
      ((ModuleCat.restrictScalars φ.hom).obj ((moduleSpecΓFunctor (R := S)).obj N)) where
  toFun x := x
  invFun x := x
  left_inv _ := rfl
  right_inv _ := rfl
  map_add' _ _ := rfl
  map_smul' r x := by
    change @SMul.smul Γ(Spec S, ⊤) Γ(N, ⊤) _
      ((Spec.map φ).appTop ((Scheme.ΓSpecIso R).inv r)) x =
      @SMul.smul Γ(Spec S, ⊤) Γ(N, ⊤) _ ((Scheme.ΓSpecIso S).inv (φ r)) x
    congr 1
    exact congr($(Scheme.ΓSpecIso_inv_naturality φ) r).symm

/-- Pushforward along a morphism of affine schemes restricts the scalar action on global
sections; the underlying map of this comparison is the identity. -/
def pushforwardΓIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor ≅
      moduleSpecΓFunctor ⋙ ModuleCat.restrictScalars φ.hom :=
  NatIso.ofComponents (fun N ↦ LinearEquiv.toModuleIso (pushforwardΓLinearEquiv R S φ N))
    (fun h ↦ by ext x; rfl)

/-- Pullback along the map of affine schemes induced by `f : R ⟶ S` carries the associated sheaf
of an `R`-module to the associated sheaf of its extension of scalars to `S`, naturally in the
module. -/
@[stacks 01I9 "affine_pullback_tilde"]
def pullbackTildeIso (R S : CommRingCat.{u}) (f : R ⟶ S) :
    tilde.functor R ⋙ Scheme.Modules.pullback (Spec.map f) ≅
      ModuleCat.extendScalars f.hom ⋙ tilde.functor S :=
  ((tilde.adjunction.comp
    (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
      (pushforwardΓIso R S f)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj f.hom).comp tilde.adjunction)

/-- On global sections `pullbackTildeIso` sends the pullback of the section `m` to `1 ⊗ m`. -/
@[stacks 01I9 "affine_pullback_tilde"]
theorem pullbackTildeIso_hom_app_unit_toOpen
    (R S : CommRingCat.{u}) (f : R ⟶ S) (M : ModuleCat R) (m : M) :
    ((pullbackTildeIso R S f).hom.app M).val.app (.op ⊤)
      (((Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f)).unit.app
        (tilde M)).val.app (.op ⊤) (tilde.toOpen M ⊤ m)) =
    tilde.toOpen ((ModuleCat.extendScalars f.hom).obj M) ⊤
      ((1 : S) ⊗ₜ[R, f.hom] m) := by
  have h := Adjunction.unit_leftAdjointUniq_hom_app
    ((tilde.adjunction.comp
      (Scheme.Modules.pullbackPushforwardAdjunction (Spec.map f))).ofNatIsoRight
        (pushforwardΓIso R S f))
    ((ModuleCat.extendRestrictScalarsAdj f.hom).comp tilde.adjunction) M
  simp only [Adjunction.ofNatIsoRight_unit, NatTrans.comp_app, Functor.whiskerLeft_app,
    Adjunction.comp_unit_app] at h
  exact congr($(h).hom m)

/-- The global sections of the pushforward of an associated sheaf: for an `S`-module `N`, the
`R`-module of global sections of `Spec φ_* Ñ` is `N` with its scalars restricted along `φ`,
naturally in `N`. -/
def pushforwardTildeΓIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    ModuleCat.restrictScalars φ.hom ≅
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) ⋙ moduleSpecΓFunctor (R := R) :=
  (Functor.leftUnitor _).symm ≪≫
    Functor.isoWhiskerRight (tilde.toTildeΓNatIso (R := S)) (ModuleCat.restrictScalars φ.hom) ≪≫
    Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tilde.functor S) (pushforwardΓIso R S φ).symm

/-- The canonical map from the sheaf associated to an `S`-module as an `R`-module to the pushforward
of its associated sheaf along `Spec φ`. -/
def pushforwardTildeNatTrans (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R ⟶
      tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) :=
  Functor.whiskerRight (pushforwardTildeΓIso R S φ).hom (tilde.functor R) ≫
    Functor.whiskerLeft (tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ))
      (Scheme.Modules.fromTildeΓNatTrans (R := R))

/-- Every component of `pushforwardTildeNatTrans` is an isomorphism. -/
instance isIso_pushforwardTildeNatTrans_app (R S : CommRingCat.{u}) (φ : R ⟶ S)
    (N : ModuleCat S) : IsIso ((pushforwardTildeNatTrans R S φ).app N) := by
  dsimp only [pushforwardTildeNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  have h : IsIso ((Scheme.Modules.fromTildeΓNatTrans (R := R)).app
      ((tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ)).obj N)) :=
    isIso_fromTildeΓ_pushforward φ (tilde N)
  infer_instance

/-- `pushforwardTildeNatTrans` is an isomorphism of functors. -/
instance isIso_pushforwardTildeNatTrans (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    IsIso (pushforwardTildeNatTrans R S φ) := NatIso.isIso_of_isIso_app _

/-- Pushforward along the map of affine schemes induced by `φ : R ⟶ S` carries the associated
sheaf of an `S`-module to the associated sheaf of its restriction of scalars along `φ`, naturally
in the module. -/
@[stacks 01I9 "affine_pushforward_tilde"]
def pushforwardTildeIso (R S : CommRingCat.{u}) (φ : R ⟶ S) :
    tilde.functor S ⋙ Scheme.Modules.pushforward (Spec.map φ) ≅
      ModuleCat.restrictScalars φ.hom ⋙ tilde.functor R :=
  (asIso (pushforwardTildeNatTrans R S φ)).symm

/-- On global sections `pushforwardTildeNatTrans` sends the section `n` to the section `n`. -/
theorem pushforwardTildeNatTrans_app_toOpen
    (R S : CommRingCat.{u}) (φ : R ⟶ S) (N : ModuleCat S) (n : N) :
    ((pushforwardTildeNatTrans R S φ).app N).val.app (Opposite.op (⊤ : (Spec R).Opens))
      (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) (⊤ : (Spec R).Opens) n) =
    tilde.toOpen N (⊤ : (Spec S).Opens) n := by
  set M := (Scheme.Modules.pushforward (Spec.map φ)).obj (tilde N)
  set η := (pushforwardTildeΓIso R S φ).hom.app N
  change ((modulesSpecToSheaf.map (tilde.map η)).1.app (.op ⊤) ≫
      (modulesSpecToSheaf.map M.fromTildeΓ).1.app (.op ⊤))
    (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) ⊤ n) = _
  have h₁ : (modulesSpecToSheaf.map (tilde.map η)).1.app (.op ⊤)
      (tilde.toOpen ((ModuleCat.restrictScalars φ.hom).obj N) ⊤ n) =
      tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj M) ⊤ (η n) := by
    exact (congrArg (fun g ↦ g.hom n) (tilde.toOpen_map_app η (⊤ : (Spec R).Opens)) :)
  have h₂ : (modulesSpecToSheaf.map M.fromTildeΓ).1.app (.op ⊤)
      (tilde.toOpen ((moduleSpecΓFunctor (R := R)).obj M) ⊤ (η n)) = η n := by
    have hh := congr($(Scheme.Modules.toOpen_fromTildeΓ_app M (⊤ : (Spec R).Opens)) (η n))
    refine Eq.trans (CategoryTheory.comp_apply _ _ _).symm (hh.trans ?_)
    simp only [homOfLE_refl, op_id, CategoryTheory.Functor.map_id, ModuleCat.hom_id,
      Functor.comp_obj, LinearMap.id_coe]
    rfl
  exact (CategoryTheory.comp_apply _ _ _).trans
    ((congrArg ((modulesSpecToSheaf.map M.fromTildeΓ).1.app (.op ⊤)) h₁).trans h₂)

end AlgebraicGeometry
