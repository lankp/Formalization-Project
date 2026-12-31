/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPullback/PullbackNatTransAlongAComposite.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPullback.TotalTensorComplexAlongAComposite

/-!
# The comparison of derived and degreewise pullback along a composite

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. The comparison `Lh^* M ⟶ h^* M` for
complexes `M` is compatible with the isomorphisms `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` and
`g^* ⋙ f^* ≅ (f ≫ g)^*`.

## Main results

* `derivedPullbackCompIsoCanonical_hom_app_comp_derivedPullbackNatTrans`:
  the compatibility.

## References

* [Stacks Project, Tag 0D5S](https://stacks.math.columbia.edu/tag/0D5S)
* [Stacks Project, Tag 06YJ](https://stacks.math.columbia.edu/tag/06YJ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces

namespace DCAG.Cohomology.DerivedPullbackTensor

universe u

/-- Let `Qh` denote the localization of a homotopy category, and let `c` be a comparison of derived
with underived functors that is compatible with composition on homotopy categories. Then the
comparison that it induces on complexes is compatible with composition. -/
private lemma comp_of_factors
    {CZ CY CX KZ KY KX DZ DY DX : Type*}
    [Category CZ] [Category CY] [Category CX] [Category KZ] [Category KY] [Category KX]
    [Category DZ] [Category DY] [Category DX]
    {pZ : CZ ⥤ KZ} {pY : CY ⥤ KY} {pX : CX ⥤ KX}
    {hZ : KZ ⥤ DZ} {hY : KY ⥤ DY} {hX : KX ⥤ DX}
    {QZ : CZ ⥤ DZ} {QY : CY ⥤ DY} {QX : CX ⥤ DX}
    (bZ : pZ ⋙ hZ ≅ QZ) (bY : pY ⋙ hY ≅ QY) (bX : pX ⋙ hX ≅ QX)
    {Kf : KY ⥤ KX} {Kg : KZ ⥤ KY} {Kgf : KZ ⥤ KX}
    {Cf : CY ⥤ CX} {Cg : CZ ⥤ CY} {Cgf : CZ ⥤ CX}
    (Ff : pY ⋙ Kf ≅ Cf ⋙ pX) (Fg : pZ ⋙ Kg ≅ Cg ⋙ pY) (Fgf : pZ ⋙ Kgf ≅ Cgf ⋙ pX)
    {Lf : DY ⥤ DX} {Lg : DZ ⥤ DY} {Lgf : DZ ⥤ DX}
    (εf : hY ⋙ Lf ⟶ Kf ⋙ hX) (εg : hZ ⋙ Lg ⟶ Kg ⋙ hY) (εgf : hZ ⋙ Lgf ⟶ Kgf ⋙ hX)
    (cK : Kg ⋙ Kf ≅ Kgf) (cC : Cg ⋙ Cf ≅ Cgf) (D : Lg ⋙ Lf ≅ Lgf)
    (hfac : ∀ W : KZ, D.hom.app (hZ.obj W) ≫ εgf.app W =
      Lf.map (εg.app W) ≫ εf.app (Kg.obj W) ≫ hX.map (cK.hom.app W))
    (hcompat : ∀ M : CZ, cK.hom.app (pZ.obj M) ≫ Fgf.hom.app M =
      Kf.map (Fg.hom.app M) ≫ Ff.hom.app (Cg.obj M) ≫ pX.map (cC.hom.app M))
    (M : CZ) :
    D.hom.app (QZ.obj M) ≫ (Lgf.map (bZ.inv.app M) ≫ εgf.app (pZ.obj M) ≫
        hX.map (Fgf.hom.app M) ≫ bX.hom.app (Cgf.obj M)) =
      Lf.map (Lg.map (bZ.inv.app M) ≫ εg.app (pZ.obj M) ≫ hY.map (Fg.hom.app M) ≫
          bY.hom.app (Cg.obj M)) ≫
        (Lf.map (bY.inv.app (Cg.obj M)) ≫ εf.app (pY.obj (Cg.obj M)) ≫
          hX.map (Ff.hom.app (Cg.obj M)) ≫ bX.hom.app (Cf.obj (Cg.obj M))) ≫
        QX.map (cC.hom.app M) := by
  have hnat := D.hom.naturality (bZ.inv.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hnat
  have hb := bX.hom.naturality (cC.hom.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at hb
  have he := εf.naturality (Fg.hom.app M)
  dsimp only [Functor.comp_map, Functor.comp_obj] at he
  have hc : hX.map (cK.hom.app (pZ.obj M)) ≫ hX.map (Fgf.hom.app M) =
      hX.map (Kf.map (Fg.hom.app M)) ≫ hX.map (Ff.hom.app (Cg.obj M)) ≫
        hX.map (pX.map (cC.hom.app M)) := by
    rw [← hX.map_comp, hcompat M, hX.map_comp, hX.map_comp]
  have hcancel : Lf.map (bY.hom.app (Cg.obj M)) ≫ Lf.map (bY.inv.app (Cg.obj M)) = 𝟙 _ := by
    rw [← Lf.map_comp, Iso.hom_inv_id_app, Lf.map_id]
  simp only [Category.assoc]
  rw [← reassoc_of% hnat, reassoc_of% (hfac (pZ.obj M)), reassoc_of% hc, hb]
  simp only [Functor.map_comp, Category.assoc]
  rw [reassoc_of% hcancel, reassoc_of% he]

/-- Cancelling three identities out of a composite: if `jy`, `ix` and `i'x` are identities and
`u = v`, then `u ≫ jy = ix ≫ i'x ≫ v`. -/
private lemma comp_id_eq_id_comp {C : Type*} [Category C] {x y : C}
    {u v : x ⟶ y} {jy : y ⟶ y} {ix i'x : x ⟶ x}
    (hj : jy = 𝟙 y) (hi : ix = 𝟙 x) (hi' : i'x = 𝟙 x) (huv : u = v) :
    u ≫ jy = ix ≫ i'x ≫ v := by
  rw [hj, hi, hi', Category.comp_id, Category.id_comp, Category.id_comp, huv]

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] structureSheafRing
  DCAG.KFlat.modulePullback

variable {X Y Z : RingedSpace.{u, u}} (f : X ⟶ Y) (g : Y ⟶ Z)

/-- On the class of a complex, the isomorphism `g^* ⋙ f^* ≅ (f ≫ g)^*` on homotopy categories is the
class of the one on complexes. -/
theorem pullbackOnHomotopyCompIso_hom_app_comp_factors
    (M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (DCAG.DerivedPullback.Composition.pullbackOnHomotopyCompIso f g).hom.app
          ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj M) ≫
        ((RingedSpaceModuleAdjunction.modulePullback (f ≫ g)).mapHomotopyCategoryFactors
          (ComplexShape.up ℤ)).hom.app M =
      ((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategory
            (ComplexShape.up ℤ)).map
          (((RingedSpaceModuleAdjunction.modulePullback g).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app M) ≫
        ((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app ((pullbackComplex g).obj M) ≫
          (HomotopyCategory.quotient _ (ComplexShape.up ℤ)).map
            ((DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app M) :=
  comp_id_eq_id_comp rfl
    (((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategory
      (ComplexShape.up ℤ)).map_id _) rfl rfl

/-- The morphism `Lf^* M ⟶ f^* M` for a complex `M`, in terms of the comparison on the homotopy
category. -/
private lemma derivedPullbackNatTrans_app_eq {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (derivedPullbackNatTrans f).app M =
      (derivedPullback f).map ((DerivedCategory.quotientCompQhIso _).inv.app M) ≫
        (derivedPullbackComparison f).app
            ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj M) ≫
          DerivedCategory.Qh.map
              (((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
                (ComplexShape.up ℤ)).hom.app M) ≫
            (DerivedCategory.quotientCompQhIso _).hom.app ((pullbackComplex f).obj M) :=
  rfl

open DCAG.Cohomology.DerivedPushforwardComposition in
/-- For a complex `M` of `O_Z`-modules, the isomorphism `Lg^* ⋙ Lf^* ≅ L(f ≫ g)^*` followed by the
comparison for `f ≫ g` is the comparison for `g`, then the one for `f`, then the isomorphism
`f^* g^* M ≅ (f ≫ g)^* M`. -/
theorem derivedPullbackCompIsoCanonical_hom_app_comp_derivedPullbackNatTrans
    (M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Z) ℤ) :
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g).hom.app
          (DerivedCategory.Q.obj M) ≫
        (derivedPullbackNatTrans (f ≫ g)).app M =
      (derivedPullback f).map ((derivedPullbackNatTrans g).app M) ≫
        (derivedPullbackNatTrans f).app ((pullbackComplex g).obj M) ≫
          DerivedCategory.Q.map
            ((DCAG.PullbackTensorComposition.pullbackComplexCompIso f g).hom.app M) := by
  simp only [derivedPullbackNatTrans_app_eq]
  exact comp_of_factors (DerivedCategory.quotientCompQhIso _)
    (DerivedCategory.quotientCompQhIso _) (DerivedCategory.quotientCompQhIso _)
    ((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors _)
    ((RingedSpaceModuleAdjunction.modulePullback g).mapHomotopyCategoryFactors _)
    ((RingedSpaceModuleAdjunction.modulePullback (f ≫ g)).mapHomotopyCategoryFactors _)
    (derivedPullbackComparison f) (derivedPullbackComparison g)
    (derivedPullbackComparison (f ≫ g))
    (DCAG.DerivedPullback.Composition.pullbackOnHomotopyCompIso f g)
    (DCAG.PullbackTensorComposition.pullbackComplexCompIso f g)
    (DCAG.DerivedPullback.Composition.derivedPullbackCompIsoCanonical f g)
    (derivedPullbackCompIsoCanonical_hom_app_comp_comparison f g)
    (pullbackOnHomotopyCompIso_hom_app_comp_factors f g) M

end DCAG.Cohomology.DerivedPullbackTensor

end
