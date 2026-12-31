/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/SymGenDegreeOne/Unit.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.SheafificationUnitSections
public import Preliminaries.SitesAndSheaves.SheafSymmetricAlgebra.SheafifyRestrict

/-!
# Sections of the sheafification of a presheaf of modules

Let `u : P ⟶ N` be a locally bijective morphism from a presheaf of modules to a sheaf of modules.
The map from the sections of `P` over an object to those of its sheafification is surjective if
and only if `u` is surjective on these sections.

## Main results

* `DCAG.PresheafOfModules.bijective_hom_app`: an isomorphism of presheaves of modules is bijective
  on sections.
* `DCAG.PresheafOfModules.bijective_sheafifyUnit_forget`: a sheaf of modules has the sections of
  its sheafification.
* `DCAG.PresheafOfModules.surjective_sheafifyUnit_app_iff`: the criterion for surjectivity.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite

namespace DCAG.PresheafOfModules

universe v u t a

section IsoApp

variable {C : Type u} [Category.{v} C] {R : Cᵒᵖ ⥤ RingCat.{t}}

/-- The components of an isomorphism of presheaves of modules are isomorphisms. -/
instance isIso_hom_app {M N : _root_.PresheafOfModules.{a} R} (φ : M ⟶ N) [IsIso φ] (Z : Cᵒᵖ) :
    IsIso (_root_.PresheafOfModules.Hom.app φ Z) :=
  inferInstanceAs (IsIso ((_root_.PresheafOfModules.evaluation R Z).map φ))

/-- An isomorphism of presheaves of modules is bijective on the sections over every object. -/
theorem bijective_hom_app {M N : _root_.PresheafOfModules.{a} R} (φ : M ⟶ N) [IsIso φ]
    (Z : Cᵒᵖ) :
    Function.Bijective fun x ↦ _root_.PresheafOfModules.Hom.app φ Z x :=
  ConcreteCategory.bijective_of_isIso _

end IsoApp

section Unit

variable {C : Type u} [Category.{v} C] {J : GrothendieckTopology C}
  {R₀ : Cᵒᵖ ⥤ RingCat.{t}} {R : Sheaf J RingCat.{t}} (α : R₀ ⟶ R.obj)
  [Presheaf.IsLocallyInjective J α] [Presheaf.IsLocallySurjective J α]
  [J.WEqualsLocallyBijective AddCommGrpCat.{a}] [HasWeakSheafify J AddCommGrpCat.{a}]

/-- The morphism from a sheaf of modules to its sheafification is bijective on the sections over
every object. -/
theorem bijective_sheafifyUnit_forget (N : SheafOfModules.{a} R) (Z : Cᵒᵖ) :
    Function.Bijective fun x ↦ _root_.PresheafOfModules.Hom.app
      (_root_.PresheafOfModules.sheafifyUnit α
        ((SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).obj N)) Z x := by
  set G := SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α with hG
  have hiso : IsIso ((_root_.PresheafOfModules.sheafificationAdjunction.{a} α).counit.app N) :=
    inferInstance
  have hg : Function.Bijective fun x ↦ _root_.PresheafOfModules.Hom.app
      (G.map ((_root_.PresheafOfModules.sheafificationAdjunction.{a} α).counit.app N)) Z x :=
    bijective_hom_app _ Z
  have htri := (_root_.PresheafOfModules.sheafificationAdjunction.{a} α).right_triangle_components N
  have hcomp : (fun x ↦ _root_.PresheafOfModules.Hom.app
      (G.map ((_root_.PresheafOfModules.sheafificationAdjunction.{a} α).counit.app N)) Z x) ∘
      (fun x ↦ _root_.PresheafOfModules.Hom.app
        (_root_.PresheafOfModules.sheafifyUnit α (G.obj N)) Z x) = id :=
    funext fun x ↦ (_root_.PresheafOfModules.hom_congr_apply htri Z x).trans rfl
  exact (hg.of_comp_iff' _).1 (hcomp ▸ Function.bijective_id)

/-- Let `u : P ⟶ N` be a locally bijective morphism from a presheaf of modules to a sheaf of
modules. The morphism from `P` to its sheafification is surjective on the sections over `Z` if and
only if `u` is. -/
theorem surjective_sheafifyUnit_app_iff {P : _root_.PresheafOfModules.{a} R₀}
    (N : SheafOfModules.{a} R)
    (u : P ⟶ (SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).obj N)
    (hinj : _root_.PresheafOfModules.IsLocallyInjective J u)
    (hsurj : _root_.PresheafOfModules.IsLocallySurjective J u) (Z : Cᵒᵖ) :
    (Function.Surjective fun x ↦
        _root_.PresheafOfModules.Hom.app (_root_.PresheafOfModules.sheafifyUnit α P) Z x) ↔
      (Function.Surjective fun x ↦ _root_.PresheafOfModules.Hom.app u Z x) := by
  have := hinj
  have := hsurj
  have := isIso_sheafification_map_of_isLocallyBijective α u
  have : IsIso (((_root_.PresheafOfModules.sheafification.{a} α).map u).val) :=
    inferInstanceAs (IsIso ((SheafOfModules.forget R).map
      ((_root_.PresheafOfModules.sheafification.{a} α).map u)))
  have hpsi := bijective_hom_app (((_root_.PresheafOfModules.sheafification.{a} α).map u).val) Z
  have hN := bijective_sheafifyUnit_forget α N Z
  have hnat := fun x ↦ _root_.PresheafOfModules.unit_naturality_apply (α := α) u Z x
  constructor
  · intro hs t
    obtain ⟨w, hw⟩ := hpsi.2 (_root_.PresheafOfModules.Hom.app
      (_root_.PresheafOfModules.sheafifyUnit α
        ((SheafOfModules.forget R ⋙ _root_.PresheafOfModules.restrictScalars α).obj N)) Z t)
    obtain ⟨x, hx⟩ := hs w
    exact ⟨x, hN.1 (((hnat x).symm.trans (congrArg _ hx)).trans hw)⟩
  · intro hu s
    obtain ⟨t, ht⟩ := hN.2 (_root_.PresheafOfModules.Hom.app
      (((_root_.PresheafOfModules.sheafification.{a} α).map u).val) Z s)
    obtain ⟨x, hx⟩ := hu t
    exact ⟨x, hpsi.1 (((hnat x).trans (congrArg _ hx)).trans ht)⟩

end Unit

end DCAG.PresheafOfModules
