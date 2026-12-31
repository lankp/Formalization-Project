/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Spaces/NoetherianCoherator/MayerVietorisVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library.
-/
module

public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.Perfect.MayerVietorisRelative
public import Preliminaries.CohomologyOnSites.UnboundedDerivedFunctor.SingleObject
public import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModuleHigherPushforwardEtaleBaseChange
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.ModulesGlobalSections

/-!
# Vanishing of higher direct images over an elementary distinguished square

Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with `P = U ×_W V`, and `f : W ⟶ Z` a
morphism. The relative Mayer–Vietoris triangle gives an exact sequence `R^p f_{P,*}(G|_P) ⟶ R^{p+1}
f_* G ⟶ R^{p+1} f_{U,*}(G|_U) ⊕ R^{p+1} f_{V,*}(G|_V)`.

## Main results

* `AlgebraicGeometry.Space.isZero_rightDerived_succ_of_eds`: if the outer terms vanish, then so does
  `R^{p+1} f_* G`.

## References

* [Stacks Project, Tag 08JK](https://stacks.math.columbia.edu/tag/08JK)
* [Stacks Project, Tag 08GP](https://stacks.math.columbia.edu/tag/08GP)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CategoryTheory.Pretriangulated

attribute [local instance 5000] SheafOfModules.instAbelian

universe u

namespace AlgebraicGeometry.Space

attribute [local instance] HasDerivedCategory.standard
  smallEtaleRingedSite_hasSheafify_addCommGrpCat
  smallEtaleRingedSite_wEqualsLocallyBijective_addCommGrpCat
  etaleModulePullback_additive preservesFiniteLimits_etaleModulePullback
  preservesFiniteColimits_etaleModulePullback
  isGrothendieckAbelian_modules enoughInjectives_modules hasInjectiveResolutions_modules

variable (B : BigFppfSite.{u}) (S : Scheme.{u}) (hS : B.Contains S)

/-- The `n`-th cohomology of the total right derived functor of an additive functor, at a module in
degree zero, is the `n`-th right derived functor. -/
def homologyTotalRightDerivedSingleModulesIso {X Z : AlgebraicSpaces B S hS}
    (Φ : Modules.{u, u} B S hS X.1 X.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2) [Φ.Additive]
    (G : Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    have := hasRightDerivedFunctor_mapMayerVietorisFunctor_modules B S hS Φ
    (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Z.1 Z.2) n).obj
        (((Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived
          DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))).obj
          ((DerivedCategory.singleFunctor _ 0).obj G)) ≅
      (Φ.rightDerived n).obj G :=
  have := hasRightDerivedFunctor_mapMayerVietorisFunctor_modules B S hS Φ
  DCAG.DerivedFunctor.homologyTotalRightDerivedSingleShiftIso Φ _
    ((Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh
      (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ)))
    (exists_quasiIso_isKInjective_modules B S hS X.1 X.2) G 0 n n (by lia)

/-- The right derived functors of the restriction along an étale morphism followed by a direct image
are the higher direct images of the restriction. -/
def rightDerivedRestrictPushforwardIso {X Y Z : AlgebraicSpaces B S hS} (i : Y ⟶ X)
    (hi : IsEtale B S hS i.hom) (g : Y ⟶ Z) (G : Modules.{u, u} B S hS X.1 X.2) (n : ℕ) :
    ((etaleModulePullback.{u, u} B S hS i hi ⋙ modulePushforward B S hS g).rightDerived n).obj G ≅
      ((modulePushforward B S hS g).rightDerived n).obj
        ((etaleModulePullback.{u, u} B S hS i hi).obj G) :=
  have := preservesInjectiveObjects_etaleModulePullback B S hS i hi
  (DCAG.Cohomology.CompositeRightDerived.compRightDerivedNatIso
    (etaleModulePullback.{u, u} B S hS i hi) (modulePushforward B S hS g) n).app G

/-- Let `i : Y ⟶ X` be étale and `g : Y ⟶ Z`. If `R^n g_*(G|_Y) = 0`, then the `n`-th cohomology of
the total right derived functor of `g_*((-)|_Y)` vanishes at `G`. -/
private theorem isZero_homology_totalRightDerived_restrictPushforward
    {X Y Z : AlgebraicSpaces B S hS} (i : Y ⟶ X) (hi : IsEtale B S hS i.hom) (g : Y ⟶ Z)
    (G : Modules.{u, u} B S hS X.1 X.2) (n : ℕ)
    (h : IsZero (((modulePushforward B S hS g).rightDerived n).obj
      ((etaleModulePullback.{u, u} B S hS i hi).obj G))) :
    have := hasRightDerivedFunctor_mapMayerVietorisFunctor_modules B S hS
      (etaleModulePullback.{u, u} B S hS i hi ⋙ modulePushforward B S hS g)
    IsZero ((DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Z.1 Z.2) n).obj
      ((((etaleModulePullback.{u, u} B S hS i hi ⋙ modulePushforward B S hS g).mapHomotopyCategory
        (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerived DerivedCategory.Qh
          (HomotopyCategory.quasiIso (Modules.{u, u} B S hS X.1 X.2) (ComplexShape.up ℤ))).obj
        ((DerivedCategory.singleFunctor _ 0).obj G))) :=
  h.of_iso (homologyTotalRightDerivedSingleModulesIso B S hS _ G n ≪≫
    rightDerivedRestrictPushforwardIso B S hS i hi g G n)

/-- An additive functor that maps two objects to zero maps their biproduct to zero. -/
theorem _root_.CategoryTheory.Functor.isZero_obj_biprod_of_isZero {C D : Type*} [Category* C]
    [Category* D] [Preadditive C] [Preadditive D] (F : C ⥤ D) [F.Additive] {A B : C}
    [HasBinaryBiproduct A B] (hA : IsZero (F.obj A)) (hB : IsZero (F.obj B)) :
    IsZero (F.obj (A ⊞ B)) := by
  rw [IsZero.iff_id_eq_zero, ← F.map_id, ← biprod.total, F.map_add, F.map_comp, F.map_comp,
    hA.eq_of_src (F.map biprod.inl) 0, hB.eq_of_src (F.map biprod.inr) 0, comp_zero, comp_zero,
    add_zero]

section Square

variable {W : AlgebraicSpaces B S hS} {V : (BigFppfOver B S hS)ᵒᵖ ⥤ Type u}
  {Uo : Subfunctor W.1} {fV : V ⟶ W.1}
  (hsq : IsElementaryDistinguishedSquare B S hS W.2 Uo fV)
  {Z : AlgebraicSpaces B S hS} (f : W ⟶ Z)

/-- Let `(U ⊆ W, V ⟶ W)` be an elementary distinguished square with intersection `P`, `f : W ⟶ Z` a
morphism and `G` a module on `W`. If the `p`-th higher direct image of `G|_P` and the `(p+1)`-st of
`G|_U` and `G|_V` vanish, then `R^{p+1} f_* G = 0`. -/
theorem isZero_rightDerived_succ_of_eds (G : Modules.{u, u} B S hS W.1 W.2) (p : ℕ)
    (hU : IsZero (((modulePushforward B S hS (edsOpenHom B S hS hsq ≫ f)).rightDerived (p + 1)).obj
        ((etaleModulePullback.{u, u} B S hS (edsOpenHom B S hS hsq)
          (isEtale_edsOpenHom B S hS hsq)).obj G)))
    (hV : IsZero (((modulePushforward B S hS (edsEtaleHom B S hS hsq ≫ f)).rightDerived
          (p + 1)).obj
        ((etaleModulePullback.{u, u} B S hS (edsEtaleHom B S hS hsq)
          (isEtale_edsEtaleHom B S hS hsq)).obj G)))
    (hP : IsZero (((modulePushforward B S hS (edsInterHom B S hS hsq ≫ f)).rightDerived p).obj
        ((etaleModulePullback.{u, u} B S hS (edsInterHom B S hS hsq)
          (isEtale_edsInterHom B S hS hsq)).obj G))) :
    IsZero (((modulePushforward B S hS f).rightDerived (p + 1)).obj G) := by
  let WW := HomotopyCategory.quasiIso (Modules.{u, u} B S hS W.1 W.2) (ComplexShape.up ℤ)
  have (Φ : Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2) [Φ.Additive] :=
    hasRightDerivedFunctor_mapMayerVietorisFunctor_modules B S hS Φ
  let α (Φ : Modules.{u, u} B S hS W.1 W.2 ⥤ Modules.{u, u} B S hS Z.1 Z.2) [Φ.Additive] :=
    (Φ.mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh).totalRightDerivedUnit
      DerivedCategory.Qh WW
  have hU' := isZero_homology_totalRightDerived_restrictPushforward B S hS _ _ _ G (p + 1) hU
  have hV' := isZero_homology_totalRightDerived_restrictPushforward B S hS _ _ _ G (p + 1) hV
  have hP' := isZero_homology_totalRightDerived_restrictPushforward B S hS _ _ _ G p hP
  obtain ⟨fU, fV, gU, gV, δ, hT⟩ :=
    exists_mem_distTriang_edsRelativeMayerVietoris B S hS hsq f _ _ _ _ (α _) (α _) (α _) (α _)
      inferInstance inferInstance inferInstance inferInstance
      ((DerivedCategory.singleFunctor (Modules.{u, u} B S hS W.1 W.2) 0).obj G)
  have hex := (DerivedCategory.homologyFunctor
    (Modules.{u, u} B S hS Z.1 Z.2) 0).homologySequence_exact₁ _ hT (p : ℤ)
      ((p + 1 : ℕ) : ℤ) (by push_cast; ring)
  have hUV := (DerivedCategory.homologyFunctor (Modules.{u, u} B S hS Z.1 Z.2)
    ((p + 1 : ℕ) : ℤ)).isZero_obj_biprod_of_isZero hU' hV'
  exact (hex.isZero_X₂ (hP'.eq_of_src _ _) (hUV.eq_of_tgt _ _)).of_iso
    (homologyTotalRightDerivedSingleModulesIso B S hS (modulePushforward B S hS f) G (p + 1)).symm

end Square

end AlgebraicGeometry.Space

end
