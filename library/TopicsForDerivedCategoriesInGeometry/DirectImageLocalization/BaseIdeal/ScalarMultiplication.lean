/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.ProperSupportHomFinite
public import TopicsForDerivedCategoriesInGeometry.DirectImageLocalization.BaseIdeal.Factorization
import AlgebraicSpaceTheory.GroupoidsInAlgebraicSpaces.Spaces.Groupoids.QuasicoherentAbelian
import DerivedCategoriesInGeometry.AlgebraicSpace.DerivedCategoriesOfSpaces.Spaces.ChartDerivedSectionsRepresented

/-!
# Multiplication by a function of an affine base

Let `p : Z ⟶ Spec A` be a morphism of algebraic spaces.  An element `r` of `A` gives a global
function on `Z`, and so an endomorphism of each `𝒪_Z`-module.  The functors `M ↦ M^~` and `p^*`
carry multiplication by `r` to this endomorphism.

## Main results

* `DCAG.DirectImageLocalization.modulePullback_map_globalSmul`: multiplication by `r` and
  pullbacks.
* `DCAG.DirectImageLocalization.associated_map_smul_id`: multiplication by `r` on `M` and on
  `M^~`.
* `DCAG.DirectImageLocalization.pull_associated_map_smul`: the functor `M ↦ p^*(M^~)`.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 01I8 and 03LC.

## Tags

quasi-coherent module, scalar multiplication, affine base
-/

public section

open CategoryTheory CategoryTheory.Limits Opposite
open AlgebraicGeometry AlgebraicGeometry.Space AlgebraicGeometry.BigFppfOver

namespace DCAG.DirectImageLocalization

open DCAG.AlgebraicSpace

universe u

attribute [local instance 5000] SheafOfModules.instAbelian
attribute [-instance] DCAG.Cohomology.SiteModules.moduleSheavesAbelian
  DCAG.Cohomology.SiteModules.moduleSheavesGrothendieck

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S} {W Z : AlgebraicSpaces B S hS}
  {U : BigFppfOver B S hS}

/-- The pullback along `q : W ⟶ Z` maps multiplication by the function given by `r` on a module over
`Z` to multiplication by the function given by `r` on the pullback. -/
theorem modulePullback_map_globalSmul (q : W ⟶ Z) (h : Z ⟶ schemeSpace U)
    {k : W ⟶ schemeSpace U} (hk : q ≫ h = k) (M : Space.Modules.{u, u} B S hS Z.1 Z.2)
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    (modulePullback B S hS q).map (DCAG.Cohomology.SiteModules.globalSmul
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS Z.1 Z.2).O)
          (globalFunctionsOfMap h r) M) =
      DCAG.Cohomology.SiteModules.globalSmul
        (DCAG.SheafOfModules.Tensor.ringSheaf (smallEtaleRingedSite B S hS W.1 W.2).O)
          (globalFunctionsOfMap k r) ((modulePullback B S hS q).obj M) := by
  subst hk
  exact modulePullback_map_globalSmul_pullbackToGlobalFunctions q h M r

variable [IsAffine ((toScheme B S hS).obj U)]

omit [IsAffine ((toScheme B S hS).obj U)] in
/-- The function on a chart `C` of `U` given by `r` is the restriction of `r` along `C ⟶ U`. -/
private theorem globalFunctionsOfMap_id_apply (r : Γ((toScheme B S hS).obj U, ⊤))
    (C : SmallEtale B S hS (yoneda.obj U)) :
    (globalFunctionsOfMap (𝟙 (schemeSpace U)) r).1 (op C) =
      ((structurePresheaf B S hS (yoneda.obj U)).map (toSelfChart B S hS U C).op).hom r := by
  have h : chartToBaseOfMap (𝟙 (schemeSpace U)) C = (toSelfChart B S hS U C).hom.left :=
    yoneda.map_injective ((yoneda_map_chartToBaseOfMap _ _).trans
      ((Category.comp_id _).trans (CostructuredArrow.w (toSelfChart B S hS U C).hom).symm))
  exact congrArg (fun k ↦ (Scheme.Γ.map ((toScheme B S hS).map k).op).hom r) h

/-- A morphism `b : L M ⟶ L M'` with `η ≫ R(b) = a ≫ η` is `L(a)`. -/
private theorem map_eq_of_unit_comp {C D : Type*} [Category* C]
    [Category* D] {L : C ⥤ D} {R : D ⥤ C} (adj : L ⊣ R) {M M' : C} (a : M ⟶ M')
    (b : L.obj M ⟶ L.obj M') (h : adj.unit.app M ≫ R.map b = a ≫ adj.unit.app M') : L.map a = b :=
  (adj.homEquiv _ _).injective (by
    rw [Adjunction.homEquiv_unit, Adjunction.homEquiv_unit, h]
    exact (adj.unit.naturality a).symm)

/-- A linear map commutes with multiplication by `r`. -/
private theorem comp_smul_id {R : Type*} [CommRing R] {M N : ModuleCat R} (f : M ⟶ N)
    (r : R) : f ≫ (r • 𝟙 N) = (r • 𝟙 M) ≫ f := by
  ext; simp

/-- The global sections of multiplication by the function given by `r`. -/
private theorem sections_map_globalSmul
    (F : Space.Modules.{u, u} B S hS (schemeSpace U).1 (schemeSpace U).2)
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    (representedAffineSections B S hS U).map (DCAG.Cohomology.SiteModules.globalSmul
        (DCAG.SheafOfModules.Tensor.ringSheaf
          (smallEtaleRingedSite B S hS (schemeSpace U).1 (schemeSpace U).2).O)
            (globalFunctionsOfMap (𝟙 (schemeSpace U)) r) F) = r • 𝟙 _ := by
  refine ModuleCat.hom_ext (LinearMap.ext fun y ↦ ?_)
  refine Eq.trans ?_ (smul_representedAffineSections B S hS U F r y).symm
  exact congrArg (sheafSectionSmul (R := smallEtaleRingSheaf B S hS (yoneda.obj U)
    (isAlgebraicSpace_yoneda B S hS U)) F (representedAffineTopChart B S hS U) · y)
      (globalFunctionsOfMap_id_apply r (representedAffineTopChart B S hS U))

/-- The functor `M ↦ M^~` maps multiplication by `r` to multiplication by the function given by `r`
([Stacks, Tag 01I8]). -/
theorem associated_map_smul_id (M : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤))
    (r : Γ((toScheme B S hS).obj U, ⊤)) :
    (Affine.associated U).map (r • 𝟙 M) =
      DCAG.Cohomology.SiteModules.globalSmul (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS (Affine.space U).1 (Affine.space U).2).O)
        (globalFunctionsOfMap (X := Affine.space U) (𝟙 (schemeSpace U)) r)
          ((Affine.associated U).obj M) := by
  refine map_eq_of_unit_comp (representedAffineAssociatedAdjunction B S hS U) _ _ ?_
  exact (congrArg (_ ≫ ·) (sections_map_globalSmul _ r)).trans (comp_smul_id _ r)

/-- A functor on modules maps `r • w` to its value at multiplication by `r`, followed by its
value at `w`. -/
private theorem map_smul_eq_comp {R : Type*} [CommRing R] {D : Type*} [Category* D]
    (G : ModuleCat R ⥤ D) {P F : ModuleCat R} (r : R) (w : P ⟶ F) {σ : G.obj P ⟶ G.obj P}
    (h : G.map (r • 𝟙 P) = σ) : G.map (r • w) = σ ≫ G.map w := by
  have hw : r • w = (r • 𝟙 P) ≫ w := by ext; simp
  rw [hw, G.map_comp, h]

/-- The functor `M ↦ p^*(M^~)` maps multiplication by `r` to multiplication by the function given by
`r`. -/
private theorem pull_associated_map_smul_id (p : Z ⟶ Affine.space U)
    (P : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)) (r : Γ((toScheme B S hS).obj U, ⊤)) :
    (Affine.associated U ⋙ modulePullback B S hS p).map (r • 𝟙 P) =
      DCAG.Cohomology.SiteModules.globalSmul (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O) (globalFunctionsOfMap p r) _ :=
  (congrArg (modulePullback B S hS p).map (associated_map_smul_id P r)).trans
    (modulePullback_map_globalSmul (Z := Affine.space U) p (𝟙 (schemeSpace U))
      (Category.comp_id p) _ r)

/-- The functor `M ↦ p^*(M^~)` maps `r • w` to its value at `w` after multiplication by the function
given by `r`. -/
theorem pull_associated_map_smul (p : Z ⟶ Affine.space U)
    {P F : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)} (r : Γ((toScheme B S hS).obj U, ⊤))
    (w : P ⟶ F) :
    (modulePullback B S hS p).map ((Affine.associated U).map (r • w)) =
      DCAG.Cohomology.SiteModules.globalSmul (DCAG.SheafOfModules.Tensor.ringSheaf
        (smallEtaleRingedSite B S hS Z.1 Z.2).O) (globalFunctionsOfMap p r) _ ≫
          (modulePullback B S hS p).map ((Affine.associated U).map w) :=
  map_smul_eq_comp (Affine.associated U ⋙ modulePullback B S hS p) r w
    (pull_associated_map_smul_id p P r)

/-- The functor `M ↦ p^*(M^~)` is additive. -/
theorem pull_associated_map_add (p : Z ⟶ Affine.space U)
    {P F : ModuleCat.{u} Γ((toScheme B S hS).obj U, ⊤)} (v w : P ⟶ F) :
    (modulePullback B S hS p).map ((Affine.associated U).map (v + w)) =
      (modulePullback B S hS p).map ((Affine.associated U).map v) +
        (modulePullback B S hS p).map ((Affine.associated U).map w) :=
  have : (modulePullback B S hS p).Additive := modulePullback_additive _
  (congrArg _ ((Affine.associated U).map_add)).trans (Functor.map_add _)

end DCAG.DirectImageLocalization
