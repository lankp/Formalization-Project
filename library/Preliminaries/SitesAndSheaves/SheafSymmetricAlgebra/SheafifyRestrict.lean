/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SheafSymmetricAlgebra/SheafifyRestrict.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Localization
public import Mathlib.AlgebraicGeometry.Modules.Presheaf
public import Preliminaries.ModulesOnSites.Sheaf.GradedAlgebraSheafification
public import SchemeTheory.ConstructionsOfSchemes.SheafSymmetricAlgebra.Scheme

/-!
# Locally bijective morphisms and sheafification of presheaves of modules

Sheafification maps a locally bijective morphism of presheaves of modules to an isomorphism. In
particular the sheafification of `P` is `N` if there is a locally bijective morphism from `P` to a
sheaf of modules `N`.

## Main definitions

* `DCAG.PresheafOfModules.sheafificationIsoOfIsLocallyBijective`: the isomorphism with `N`.

## Main results

* `DCAG.PresheafOfModules.isIso_sheafification_map_of_isLocallyBijective`: the sheafification of a
  locally bijective morphism is an isomorphism.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry TopologicalSpace Opposite

namespace DCAG.PresheafOfModules

universe v u t a

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The sheafification of a locally bijective morphism of presheaves of modules is an isomorphism.
-/
theorem isIso_sheafification_map_of_isLocallyBijective
    {P Q : _root_.PresheafOfModules.{a} R₀} (u : P ⟶ Q)
    [_root_.PresheafOfModules.IsLocallyInjective J u]
    [_root_.PresheafOfModules.IsLocallySurjective J u] :
    IsIso ((_root_.PresheafOfModules.sheafification.{a} α).map u) := by
  have h : (MorphismProperty.isomorphisms _).inverseImage
      (_root_.PresheafOfModules.sheafification.{a} α) u := by
    rw [← _root_.PresheafOfModules.inverseImage_W_toPresheaf_eq_inverseImage_isomorphisms α]
    exact J.W_of_isLocallyBijective _
  exact h

/-- The sheafification of `P` is isomorphic to a sheaf of modules `N` if there is a locally
bijective morphism `P ⟶ N`. -/
def sheafificationIsoOfIsLocallyBijective {P : _root_.PresheafOfModules.{a} R₀}
    (N : SheafOfModules.{a} R)
    (u : P ⟶ (SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u) :
    (_root_.PresheafOfModules.sheafification.{a} α).obj P ≅ N :=
  haveI := hinj
  haveI := hsurj
  haveI := isIso_sheafification_map_of_isLocallyBijective α u
  asIso ((_root_.PresheafOfModules.sheafification.{a} α).map u) ≪≫
    (asIso ((_root_.PresheafOfModules.sheafificationAdjunction.{a} α).counit)).app N

end DCAG.PresheafOfModules

namespace DCAG.AlgebraicGeometry.SheafifyRestrict

universe u

variable {X : Scheme.{u}} (U : X.Opens)

variable {P Q : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj} (v : P ⟶ Q)

/-- The morphism from a presheaf of modules on a scheme to its sheafification is locally surjective.
-/
instance isLocallySurjective_sheafifyUnit
    (P : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    _root_.PresheafOfModules.IsLocallySurjective (Opens.grothendieckTopology X)
      (_root_.PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P) :=
  inferInstanceAs (Presheaf.IsLocallySurjective (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf))

/-- The morphism from a presheaf of modules on a scheme to its sheafification is locally injective.
-/
instance isLocallyInjective_sheafifyUnit
    (P : _root_.PresheafOfModules.{u} X.ringCatSheaf.obj) :
    _root_.PresheafOfModules.IsLocallyInjective (Opens.grothendieckTopology X)
      (_root_.PresheafOfModules.sheafifyUnit (𝟙 X.ringCatSheaf.obj) P) :=
  inferInstanceAs (Presheaf.IsLocallyInjective (Opens.grothendieckTopology X)
    (CategoryTheory.toSheafify (Opens.grothendieckTopology X) P.presheaf))

end DCAG.AlgebraicGeometry.SheafifyRestrict
