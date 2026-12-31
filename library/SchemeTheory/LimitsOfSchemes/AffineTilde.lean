/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ModuleLimits/AffineTilde.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.LimitsOfSchemes.AlgebraicGeometry.ModuleLimits.Basic

/-!
# Quasi-coherent modules on an affine scheme as modules over its global sections

For an affine scheme `X`, modules of finite presentation on `X` are the modules associated to
finitely presented `Γ(X, ⊤)`-modules, compatibly with pullback.

## Main definitions

* `AlgebraicGeometry.Scheme.Modules.pullbackEquivOfIso`: pullback along an isomorphism is an
  equivalence.
* `DCAG.AlgebraicGeometry.AffineTilde.tildeOf`: the functor `M ↦ M~` on an affine scheme.
* `DCAG.AlgebraicGeometry.AffineTilde.tildeOfPullbackIso`: `f^*(M~) ≅ (Γ(X) ⊗ M)~`.

## Main results

* `DCAG.AlgebraicGeometry.AffineTilde.exists_iso_tildeOf`: a module of finite presentation is `M~`
  for a finitely presented `M`.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open scoped TensorProduct

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- Pullback along an isomorphism of schemes is an equivalence of the categories of sheaves of
modules. -/
noncomputable def pullbackEquivOfIso {X Y : Scheme.{u}} (e : X ≅ Y) : Y.Modules ≌ X.Modules :=
  CategoryTheory.Equivalence.mk (Scheme.Modules.pullback e.hom) (Scheme.Modules.pullback e.inv)
    ((pullbackId Y).symm ≪≫ pullbackCongr e.inv_hom_id.symm ≪≫ (pullbackComp e.inv e.hom).symm)
    (pullbackComp e.hom e.inv ≪≫ pullbackCongr e.hom_inv_id ≪≫ pullbackId X)

/-- Pullback along an isomorphism of schemes is an equivalence of the categories of sheaves of
modules. -/
instance isEquivalence_pullback_of_isIso {X Y : Scheme.{u}} (f : X ⟶ Y) [IsIso f] :
    (Scheme.Modules.pullback f).IsEquivalence := by
  have h : (pullbackEquivOfIso (asIso f)).functor = Scheme.Modules.pullback f := rfl
  exact h ▸ (pullbackEquivOfIso (asIso f)).isEquivalence_functor

end AlgebraicGeometry.Scheme.Modules

namespace DCAG.AlgebraicGeometry.AffineTilde

open Scheme.Modules

/-- The module associated to a module of global sections of an affine scheme:
`tilde.functor Γ(X, ⊤)` transported along `AlgebraicGeometry.Scheme.isoSpec`. -/
noncomputable def tildeOf (X : Scheme.{u}) [IsAffine X] : ModuleCat.{u} Γ(X, ⊤) ⥤ X.Modules :=
  tilde.functor Γ(X, ⊤) ⋙ Scheme.Modules.pullback X.isoSpec.hom

/-- The functor `tildeOf X` is full. -/
noncomputable instance (X : Scheme.{u}) [IsAffine X] : (tildeOf X).Full := by
  unfold tildeOf; infer_instance

/-- The functor `tildeOf X` is faithful. -/
noncomputable instance (X : Scheme.{u}) [IsAffine X] : (tildeOf X).Faithful := by
  unfold tildeOf; infer_instance

/-- Pulling back `M~` along a morphism of affine schemes gives the module associated to the base
change of `M` along the induced map of global sections, naturally in `M`. -/
noncomputable def tildeOfPullbackIso {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y) :
    tildeOf Y ⋙ Scheme.Modules.pullback f ≅
      ModuleCat.extendScalars (Scheme.Hom.appTop f).hom ⋙ tildeOf X :=
  Functor.associator _ _ _ ≪≫
    Functor.isoWhiskerLeft (tilde.functor Γ(Y, ⊤))
      (pullbackComp f Y.isoSpec.hom ≪≫
        pullbackCongr (Scheme.isoSpec_hom_naturality f).symm ≪≫
        (pullbackComp X.isoSpec.hom (Spec.map (Scheme.Hom.appTop f))).symm) ≪≫
    (Functor.associator _ _ _).symm ≪≫
    Functor.isoWhiskerRight (DCAG.AlgebraicGeometry.SectionsColimit.tildePullbackIso
      (Scheme.Hom.appTop f)) (Scheme.Modules.pullback X.isoSpec.hom) ≪≫
    Functor.associator _ _ _

/-- The component `f^*(M~) ≅ (Γ(X) ⊗ M)~` of `tildeOfPullbackIso` at a module `M`. -/
noncomputable def tildeOfPullbackIsoApp {X Y : Scheme.{u}} [IsAffine X] [IsAffine Y] (f : X ⟶ Y)
    (M : ModuleCat.{u} Γ(Y, ⊤)) :
    (Scheme.Modules.pullback f).obj ((tildeOf Y).obj M) ≅
      (tildeOf X).obj ((ModuleCat.extendScalars (Scheme.Hom.appTop f).hom).obj M) :=
  (tildeOfPullbackIso f).app M

/-- Every sheaf of modules of finite presentation on an affine scheme is the module associated to a
finitely presented module of global sections. -/
theorem exists_iso_tildeOf (X : Scheme.{u}) [IsAffine X] (F : X.Modules)
    [F.IsFinitePresentation] :
    ∃ M : ModuleCat.{u} Γ(X, ⊤), Module.FinitePresentation Γ(X, ⊤) M ∧
      Nonempty ((tildeOf X).obj M ≅ F) := by
  let F' : (Spec Γ(X, ⊤)).Modules := (Scheme.Modules.pullback X.isoSpec.inv).obj F
  have hF' : F'.IsFinitePresentation :=
    DCAG.AlgebraicGeometry.ModuleLimits.isFinitePresentation_pullback _ F
  have hqc : F'.IsQuasicoherent := by
    obtain ⟨σ, -⟩ := SheafOfModules.IsFinitePresentation.exists_quasicoherentData F'
    exact σ.isQuasicoherent
  have hiso : IsIso (Scheme.Modules.fromTildeΓ F') :=
    @Scheme.Modules.isIso_fromTildeΓ_of_isQuasicoherent _ F' hqc
  let M : ModuleCat.{u} Γ(X, ⊤) := moduleSpecΓFunctor.obj F'
  let eF' : (tilde.functor Γ(X, ⊤)).obj M ≅ F' :=
    @asIso _ _ _ _ (Scheme.Modules.fromTildeΓ F') hiso
  have : ((tilde.functor Γ(X, ⊤)).obj M).IsFinitePresentation :=
    (SheafOfModules.isFinitePresentation (Spec Γ(X, ⊤)).ringCatSheaf).prop_of_iso eF'.symm hF'
  refine ⟨M, (tilde_isFinitePresentation_iff M).mp ‹_›, ⟨?_⟩⟩
  exact (Scheme.Modules.pullback X.isoSpec.hom).mapIso eF' ≪≫
    (pullbackEquivOfIso X.isoSpec).counitIso.app F

end DCAG.AlgebraicGeometry.AffineTilde
