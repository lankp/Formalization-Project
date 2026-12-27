/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.AlgebraicSpace.Affine.DerivedEquivalence
public import FourierMukai.BaseChange.MorphismOfAdjoints
public import FourierMukai.Duality.ProperOverField
public import FourierMukai.ForStacks.CategoryTheory.Sites.Cohomology.DerivedPushforward.LerayCorepresented
public import StacksFrontier.AlgebraicGeometry.Spaces.DerivedPushforwardHigherDirectImages

/-!
# Derived direct image to an affine scheme and derived global sections

Let `f : Y ⟶ X` be a morphism from an algebraic space to an affine scheme with ring of global
functions `A`. The functor `RΓ(Y, -) : D(Y) ⥤ D(A)` is isomorphic to `RΓ(X, Rf_*(-))`. If `f` is
quasi-compact and quasi-separated and `E ∈ D_qc(Y)`, then `Rf_*E` corresponds to `RΓ(Y, E)` under
the equivalence `D(A) ≌ D_qc(X)`, and `H^i(Y, E) ≅ Γ(X, R^i f_*E)`.

## Main definitions

* `FourierMukai.AlgebraicSpace.Affine.globalSections`: the functor `Γ(Y, -)`, with values in the
  `A`-modules.
* `FourierMukai.AlgebraicSpace.Affine.derivedGlobalSections`: the functor `RΓ(Y, -) : D(Y) ⥤ D(A)`.
* `FourierMukai.AlgebraicSpace.Affine.pushCompDerivedSectionsIso`: the isomorphism
  `RΓ(X, Rf_*(-)) ≅ RΓ(Y, -)`.

## Main results

* `FourierMukai.AlgebraicSpace.Affine.nonempty_push_iso_and_cohomology_iso`: the object `Rf_*E`
  corresponds to `RΓ(Y, E)`.

## References

* [Lan26m] P. Lank, Lemma 2.6.
* [Stacks Project, Tag 0D6H](https://stacks.math.columbia.edu/tag/0D6H)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space Opposite
open AlgebraicGeometry.BigFppfOver
open FourierMukai.IntegralTransform FourierMukai.IntegralTransform.Elliptic
open Stacks.Cohomology.LerayUnbounded

namespace FourierMukai.AlgebraicSpace.Affine

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] Stacks.Cohomology.SiteModules.moduleSheavesAbelian
  Stacks.Cohomology.SiteModules.moduleSheavesGrothendieck
attribute [local instance] isGrothendieckAbelian_modules

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

/-! ### Derived global sections -/

variable (U : BigFppfOver B S hS) [IsAffine ((toScheme B S hS).obj U)]
  {Y : AlgebraicSpaces B S hS} (f : Y ⟶ space U)

/-- The functor `Γ(X, -)` is corepresented by `𝒪_X`: `Hom(𝒪_X, M) ≅ Hom(ε_X^*(A^~), M) ≅
Hom_A(A, Γ(X, M)) ≅ Γ(X, M)`. -/
def coyonedaUnitSectionsIso :
    preadditiveCoyoneda.obj (op (SheafOfModules.unit
      (ringedToposStructureRingSheaf B S hS (space U)))) ≅
      sections U ⋙ forget₂ (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) AddCommGrpCat.{u} ⋙
        AddCommGrpCat.uliftFunctor.{u + 1, u} :=
  NatIso.ofComponents (fun M ↦ AddEquiv.toAddCommGrpIso <|
    ((preadditiveYoneda.obj M).mapIso
      (representedAffineAssociatedObjUnitIso B S hS U).op).addCommGroupIsoToAddEquiv.trans <|
    ((associatedAdjunction U).homAddEquiv _ _).trans <|
    ModuleCat.homAddEquiv.trans <|
    (LinearMap.ringLmapEquivSelf _ Γ((toScheme B S hS).obj U, ⊤) _).toAddEquiv.trans
      AddEquiv.ulift.symm) fun {M N} φ ↦ by
    ext a
    exact congrArg (fun g : ModuleCat.of _ Γ((toScheme B S hS).obj U, ⊤) ⟶ (sections U).obj N ↦
      ULift.up.{u + 1} (g.hom 1)) <|
        (congrArg ((associatedAdjunction U).homEquiv _ _) (Category.assoc _ _ _).symm).trans
          ((associatedAdjunction U).homEquiv_naturality_right _ _)

/-- The functor `Γ(Y, -)` for a morphism `f : Y ⟶ X` to an affine scheme with ring of global
functions `A`: the functor `M ↦ Γ(X, f_*M) = Γ(Y, M)`, an `A`-module through `f`. -/
def globalSections :
    SheafOfModules.{u} (ringedToposStructureRingSheaf B S hS Y) ⥤
      ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) :=
  modulePushforward B S hS f ⋙ sections U

/-- The functor `Γ(Y, -)` is additive. -/
instance additive_globalSections : (globalSections U f).Additive where
  map_add :=
    (congrArg (sections U).map (modulePushforward_additive B S hS f).map_add).trans
      (additive_sections U).map_add

/-- The functor `RΓ(Y, -) : D(Y) ⥤ D(A)` for a morphism `f : Y ⟶ X` to an affine scheme with ring of
global functions `A`: the right derived functor of `Γ(Y, -)`. -/
def derivedGlobalSections :
    D B S hS Y ⥤ DerivedCategory (ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) :=
  Stacks.DerivedFunctor.totalRightDerived (globalSections U f)

/-- The isomorphism `RΓ(X, Rf_*(-)) ≅ RΓ(Y, -)` ([Stacks, Tag 0D6H]). -/
def pushCompDerivedSectionsIso : push f ⋙ derivedSections U ≅ derivedGlobalSections U f :=
  let F := (Space.smallEtaleRingedToposHom B S hS f).pushforwardModules
  let G : SheafOfModules.{u} (Stacks.SheafOfModules.Tensor.ringSheaf
      (Space.smallEtaleRingedTopos B S hS (space U)).O) ⥤
        ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤) := sections U
  have := modulePushforward_additive B S hS f
  have : F.Additive := Functor.additive_of_iso (F := modulePushforward B S hS f)
    (pushforwardModulesIsoModulePushforward B S hS f).symm
  have : G.Additive := additive_sections U
  derivedCompIsoOfComputes F G (globalSections U f)
    (Functor.isoWhiskerRight (pushforwardModulesIsoModulePushforward B S hS f) (sections U))
    ((Space.smallEtaleRingedToposHom B S hS f).computesSecond_of_corepresented G _
      (coyonedaUnitSectionsIso U))

/-- **Lemma 2.6** (`lem:sites-affine`), (5): let `f : Y ⟶ X` be a quasi-compact and quasi-separated
morphism from an algebraic space `Y` to the affine scheme `X`, and let `E ∈ D_qc(Y)`. Then `Rf_*E`
corresponds to `RΓ(Y, E)`, that is, `Φ(RΓ(Y, E)) ≅ Rf_*E`; and `H^i(Y, E) = Hom(𝒪_Y, E[i])` is
isomorphic to `Γ(X, R^i f_*E)`, as is the `A`-module `H^i(RΓ(Y, E))`.

Source statement: "Let $f\colon Y \to X$ be a quasi-compact quasi-separated morphism from an
algebraic space $Y$. Pick $E \in D_{\operatorname{qc}}(Y)$. Then $\mathbf{R}f_\ast E$ corresponds to
$\mathbf{R}\Gamma(Y, E)$, and $H^i(Y, E) \cong \Gamma(X, \mathbf{R}^if_\ast E)$." -/
@[paper Lan26m "lem:sites-affine-global"]
theorem nonempty_push_iso_and_cohomology_iso
    (hqc : IsQuasiCompact B S hS f.hom) (hqs : IsQuasiSeparated B S hS f.hom)
    (E : D B S hS Y) (hE : Dqc Y E) :
    Nonempty ((derivedAssociated U).obj ((derivedGlobalSections U f).obj E) ≅ (push f).obj E) ∧
      ∀ i : ℤ,
        Nonempty ((structureObj Y ⟶ E⟦i⟧) ≃+ (sections U).obj ((DerivedCategory.homologyFunctor
          (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj ((push f).obj E))) ∧
        Nonempty ((DerivedCategory.homologyFunctor _ i).obj ((derivedGlobalSections U f).obj E) ≅
          (sections U).obj ((DerivedCategory.homologyFunctor
            (Space.Modules.{u, u} B S hS (space U).1 (space U).2) i).obj ((push f).obj E))) := by
  have hpush := BaseChange.dqc_push f hqc hqs E hE
  have : IsIso ((derivedAssociatedAdjunction U).counit.app ((push f).obj E)) :=
    (isEquivalenceOn_dqc_and_isIso_unit_and_isIso_counit U).2.2 _ hpush
  let e : (derivedAssociated U).obj ((derivedGlobalSections U f).obj E) ≅ (push f).obj E :=
    (derivedAssociated U).mapIso ((pushCompDerivedSectionsIso U f).app E).symm ≪≫
      asIso ((derivedAssociatedAdjunction U).counit.app ((push f).obj E))
  refine ⟨⟨e⟩, fun i ↦ ?_⟩
  obtain ⟨⟨e₁⟩, ⟨φ⟩, ⟨e₂⟩, -⟩ := nonempty_homology_iso U e i
  have := Duality.additive_push f
  have := (pullPushAdj f).left_adjoint_additive
  exact ⟨⟨AddEquiv.trans (((preadditiveYoneda.obj (E⟦i⟧)).mapIso
      (pullStructureIso f).op).addCommGroupIsoToAddEquiv.trans
        (((pullPushAdj f).homAddEquiv _ _).trans ((preadditiveCoyoneda.obj (op _)).mapIso
          (((push f).commShiftIso i).app E)).addCommGroupIsoToAddEquiv))
      (φ.trans (e₁ ≪≫ e₂).toLinearEquiv.toAddEquiv)⟩, ⟨e₁ ≪≫ e₂⟩⟩

end FourierMukai.AlgebraicSpace.Affine
