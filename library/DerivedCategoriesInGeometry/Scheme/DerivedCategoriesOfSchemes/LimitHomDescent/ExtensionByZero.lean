/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Perfect/LimitHomDescent/ExtensionByZero.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.DerivedCategories.Perfect.LimitHomDescent.System
public import Preliminaries.CohomologyOfSheaves.ExtensionByZero.MayerVietorisTriangle
public import Preliminaries.CohomologyOfSheaves.MayerVietoris.ExtSequenceRestrictions
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.ExtensionByZeroBaseChangeDerived
public import Preliminaries.CohomologyOfSheaves.DerivedPullback.OpenImmersionRestriction
public import Preliminaries.CohomologyOfSheaves.PerfectComplexes.Triangles
public import Preliminaries.SheavesOnSpaces.OpenImmersion.ModuleExtensionByZero
public import Preliminaries.DerivedCategories.HomotopyCategory.ExactFunctorHomology

/-!
# Extension by zero and derived pullback along open immersions

For the inclusion `j : U ⟶ X` of an open subspace of a ringed space, extension by zero `j_!` is
left adjoint to restriction `j^*` and `j^* j_! ≅ id`; on unbounded derived categories the same
holds for the induced functors (Stacks 08BT). This file records the following consequences:

* restriction to `U` is bijective on morphisms out of `j_{U!}(E|_U)`;
* derived pullback along an open immersion with range `U` is bijective on morphisms out of an
  object isomorphic to `j_{U!}(E|_U)`, and carries `j_{U!}(E|_U)` to the pullback of `E`;
* derived pullback carries `j_{U!}(E|_U)` to `j_{U'!}((Lf^*E)|_{U'})` with `U' = f^{-1}U`;
* the Mayer--Vietoris triangle of Stacks 08BU at the concrete derived functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated TopologicalSpace
open AlgebraicGeometry RingedSpaceModuleAdjunction ExtensionByZeroModules
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces (derivedPullback)
open DCAG.ExtensionByZero (derivedRestriction derivedExtensionRestriction)
open DCAG.Cohomology.PerfectComplexTriangles (mapDerivedCategoryCompIso
  mapDerivedCategoryIsoOfNatIso)
open DCAG.DerivedPullback (schemeFactorIso schemeFactorHom)

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance] preservesFiniteLimits_jStar preservesFiniteColimits_jStar

universe u

namespace DCAG.LimitHomDescent

section Instances

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- Restriction `j^*` to an open `U` is an additive functor. -/
instance jStar_additive' : (jStar U O).Additive :=
  (DCAG.ExtensionByZero.jStar_additive_and_exact O U).1

/-- Extension by zero `j_!` from an open `U` is an additive functor. -/
instance jShriek_additive' : (jShriek U O).Additive :=
  (DCAG.ExtensionByZero.jShriek_additive_and_exact O U).1

attribute [instance] DCAG.ExtensionByZero.jStarPFL DCAG.ExtensionByZero.jStarPFC
  DCAG.ExtensionByZero.jShriekPFL DCAG.ExtensionByZero.jShriekPFC

end Instances

/-- Precomposition with an isomorphism is bijective. -/
theorem bijective_precomp {C : Type*} [Category* C] {A A' Z : C} (i : A ≅ A') :
    Function.Bijective (fun ψ : A' ⟶ Z => i.hom ≫ ψ) :=
  Function.bijective_iff_has_inverse.2
    ⟨fun ψ => i.inv ≫ ψ, i.inv_hom_id_assoc, i.hom_inv_id_assoc⟩

/-- A functor naturally isomorphic to one bijective on a morphism set is bijective on it. -/
theorem bijective_map_of_natIso {C D : Type*} [Category* C] [Category* D] {P Q : C ⥤ D}
    (β : P ≅ Q) {A A' : C} (h : Function.Bijective (fun φ : A ⟶ A' => Q.map φ)) :
    Function.Bijective (fun φ : A ⟶ A' => P.map φ) := by
  have key : (fun φ : A ⟶ A' => P.map φ) =
      (Iso.homCongr (β.app A).symm (β.app A').symm) ∘ (fun φ : A ⟶ A' => Q.map φ) := by
    funext φ
    simp only [Function.comp_apply, Iso.homCongr_apply, Iso.symm_inv, Iso.app_hom,
      Iso.symm_hom, Iso.app_inv]
    rw [← NatTrans.naturality_assoc, Iso.hom_inv_id_app, Category.comp_id]
  rw [key]
  exact (Equiv.bijective _).comp h

section Space

variable {X : TopCat.{u}} (O : Sheaf (Opens.grothendieckTopology X) RingCat.{u}) (U : Opens X)

/-- `D(j_!) ⋙ D(j^*) ≅ 𝟭`, induced by the unit `𝟭 ≅ j_! ⋙ j^*`. -/
def restrictionExtensionIso :
    (jShriek U O).mapDerivedCategory ⋙ derivedRestriction O U ≅
      𝟭 (DerivedCategory (SheafOfModules.{u} (resRing U O))) :=
  have := isIso_jShriekAdjunction_unit U O
  (mapDerivedCategoryCompIso (jShriek U O) (jStar U O)).symm ≪≫
    mapDerivedCategoryIsoOfNatIso _ _ (asIso (jShriekAdjunction U O).unit).symm ≪≫
    DCAG.Homology.mapDerivedCategoryIdIso

/-- Restriction to `U` is bijective on morphisms out of an extension by zero `D(j_!)N`. -/
theorem bijective_restriction_map_extension
    (N : DerivedCategory (SheafOfModules.{u} (resRing U O)))
    (F : DerivedCategory (SheafOfModules.{u} O)) :
    Function.Bijective
      (fun φ : (jShriek U O).mapDerivedCategory.obj N ⟶ F => (derivedRestriction O U).map φ) := by
  let adj := (jShriekAdjunction U O).mapDerivedCategory
  have : IsIso adj.unit := adj.isIso_unit_of_iso (restrictionExtensionIso O U)
  have key : (fun φ : (jShriek U O).mapDerivedCategory.obj N ⟶ F =>
      (derivedRestriction O U).map φ) =
      (fun ψ => (asIso (adj.unit.app N)).symm.hom ≫ ψ) ∘ adj.homEquiv N F := by
    funext φ
    simp only [Function.comp_apply, Adjunction.homEquiv_unit, Iso.symm_hom, asIso_inv,
      IsIso.inv_hom_id_assoc]
  rw [key]
  exact (bijective_precomp (asIso (adj.unit.app N)).symm).comp (Equiv.bijective _)

/-- Restriction to `U` is bijective on morphisms out of an object isomorphic to
`D(j_!)D(j^*)E'`. -/
theorem bijective_restriction_map_of_iso {E E' : DerivedCategory (SheafOfModules.{u} O)}
    (e : E ≅ (derivedExtensionRestriction O U).obj E')
    (F : DerivedCategory (SheafOfModules.{u} O)) :
    Function.Bijective (fun φ : E ⟶ F => (derivedRestriction O U).map φ) := by
  have key : (fun φ : E ⟶ F => (derivedRestriction O U).map φ) =
      (fun ψ => ((derivedRestriction O U).mapIso e).hom ≫ ψ) ∘
        (fun φ : (derivedExtensionRestriction O U).obj E' ⟶ F =>
          (derivedRestriction O U).map φ) ∘ (fun φ : E ⟶ F => e.symm.hom ≫ φ) := by
    funext φ
    simp only [Function.comp_apply, Functor.mapIso_hom, Iso.symm_hom, Functor.map_comp,
      Iso.hom_inv_id_map_assoc]
  rw [key]
  exact (bijective_precomp ((derivedRestriction O U).mapIso e)).comp
    ((bijective_restriction_map_extension O U _ F).comp (bijective_precomp e.symm))

end Space

/-! ### Open immersions of schemes -/

section Schemes

variable {X Y Z : Scheme.{u}}

/-- Derived pullback along the inclusion of an open subscheme is derived restriction. -/
def pbOpensιIso (V : Y.Opens) :
    (derivedPullback V.ι.toLRSHom.toShHom :
      DerivedCategory (SheafOfModules.{u} (structureSheafRing Y.toRingedSpace)) ⥤
        DerivedCategory (SheafOfModules.{u} (resRing V (structureSheafRing Y.toRingedSpace)))) ≅
      derivedRestriction (structureSheafRing Y.toRingedSpace) V :=
  DCAG.Cohomology.DerivedOpenImmersion.derivedPullbackOpenRestrictionIso Y.toRingedSpace V

end Schemes

end DCAG.LimitHomDescent

end
