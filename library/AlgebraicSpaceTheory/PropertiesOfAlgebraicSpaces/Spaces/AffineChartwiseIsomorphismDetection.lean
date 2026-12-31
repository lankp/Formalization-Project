/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/AffineChartwiseIsomorphismDetection.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.AffineChartsHaveEnoughObjects
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.RingedSite
public import Mathlib.Algebra.Category.Grp.Adjunctions
public import Mathlib.AlgebraicGeometry.Sites.Proetale
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Preliminaries.SitesAndSheaves.LocallyBijective

/-!
# Affine étale charts detect isomorphisms of modules

## Main results

* `DCAG.SheafOfModules.isIso_of_hasEnoughObjects_bijective_val_app`: a morphism of sheaves of
  modules on a site is an isomorphism if it is bijective on the sections over objects which cover
  every object.
* `AlgebraicGeometry.Space.isIso_of_forall_bijective_val_app_affine_chart`: a morphism of modules on
  an algebraic space is an isomorphism if it is bijective on the sections over the affine étale
  charts.
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite

universe u m

namespace DCAG.SheafOfModules

variable {C : Type*} [Category* C] {J : GrothendieckTopology C} {R : Sheaf J RingCat.{u}}

/-- Let every object of a site have a covering by objects with the property `P`. A morphism of
sheaves of modules which is bijective on the sections over the objects with `P` is an isomorphism.
-/
theorem isIso_of_hasEnoughObjects_bijective_val_app
    [(CategoryTheory.forget AddCommGrpCat.{m}).ReflectsIsomorphisms]
    [J.HasSheafCompose (CategoryTheory.forget AddCommGrpCat.{m})]
    {M N : _root_.SheafOfModules.{m} R} (φ : M ⟶ N) {P : ObjectProperty C}
    (hP : J.HasEnoughObjects P)
    (hbij : ∀ ⦃U : C⦄, P U → Function.Bijective (φ.val.app (op U)).hom) :
    IsIso φ := by
  let ψ := (_root_.SheafOfModules.toSheaf R).map φ
  have happ ⦃U : C⦄ (hU : P U) : Function.Bijective (ConcreteCategory.hom (ψ.hom.app (op U))) :=
    hbij hU
  have : Presheaf.IsLocallyInjective J ψ.hom :=
    Presheaf.isLocallyInjective_of_hasEnoughObjects_injective J ψ.hom hP
      fun _ h ↦ (happ h).injective
  have : Presheaf.IsLocallySurjective J ψ.hom :=
    Presheaf.isLocallySurjective_of_hasEnoughObjects_surjective J ψ.hom hP
      fun _ h ↦ (happ h).surjective
  have hs : IsIso ψ := (Sheaf.isLocallyBijective_iff_isIso ψ).1 ⟨inferInstance, inferInstance⟩
  exact isIso_of_reflects_iso φ (_root_.SheafOfModules.toSheaf R)

end DCAG.SheafOfModules

namespace AlgebraicGeometry.Space

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- A morphism of modules on an algebraic space which is bijective on the sections over every affine
étale chart is an isomorphism. -/
theorem isIso_of_forall_bijective_val_app_affine_chart (Y : AlgebraicSpaces B S hS)
    {M N : Modules.{u, m} B S hS Y.obj Y.property} (φ : M ⟶ N)
    (hφ : ∀ V : SmallEtale B S hS Y.obj, IsAffineChart B S hS Y.obj V →
      Function.Bijective (φ.val.app (op V)).hom) :
    IsIso φ :=
  DCAG.SheafOfModules.isIso_of_hasEnoughObjects_bijective_val_app φ
    (hasEnoughObjects_isAffineChart B S hS Y.obj) fun _ h ↦ hφ _ h

end AlgebraicGeometry.Space
