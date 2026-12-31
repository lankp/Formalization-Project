/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/CupProductAndDerivedPushforward.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.NaiveCupProduct

/-!
# The comparison of pushforward and derived pushforward, and the counits

Let `f : (X, O_X) ⟶ (Y, O_Y)` be a morphism of ringed spaces. For a complex `K` of `O_X`-modules
there is a canonical morphism `Q(f_* K) ⟶ Rf_*(Q K)`. It is compatible with the counits of
`f^* ⊣ f_*` and `Lf^* ⊣ Rf_*`.

## Main definitions

* `DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces.pushforwardComparisonQ`: the
  morphism.

## Main results

*
`DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces.derivedCounit_pushforwardComparisonQ`:
the compatibility with the counits.

## References

* [Stacks Project, Tag 0FP1](https://stacks.math.columbia.edu/tag/0FP1)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open DCAG.Cohomology.DerivedPullbackTensor
open DCAG.Cohomology.NaiveCupProductOnRingedSpaces
open DCAG.DerivedTensor.RingedSite
open DCAG.SheafOfModules.Tensor
open scoped CategoryTheory.Prod

namespace DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces

/-! ## Adjunctions -/

section Bookkeeping

universe v₁ v₂ u₁ u₂

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {L : C ⥤ D} {R : D ⥤ C}

/-- Let `L ⊣ R` be an adjunction and `η : b ⟶ R W` a morphism that corresponds to `p ≫ q`. If
`q ≫ c₂ = e ≫ r`, then `η ≫ R c₂` corresponds to `(p ≫ e) ≫ r`. -/
lemma counit_comp_of_counit_fac (adj : L ⊣ R) {a b : C} {W Z P E : D}
    (c₁ : a ⟶ b) (η : b ⟶ R.obj W) (c₂ : W ⟶ Z) (p : L.obj b ⟶ P) (q : P ⟶ W)
    (e : P ⟶ E) (r : E ⟶ Z)
    (h : L.map η ≫ adj.counit.app W = p ≫ q) (k : q ≫ c₂ = e ≫ r) :
    L.map (c₁ ≫ η ≫ R.map c₂) ≫ adj.counit.app Z = (L.map c₁ ≫ p ≫ e) ≫ r := by
  have hc : L.map (R.map c₂) ≫ adj.counit.app Z = adj.counit.app W ≫ c₂ :=
    adj.counit.naturality c₂
  rw [Functor.map_comp, Functor.map_comp, Category.assoc, Category.assoc, hc,
    ← Category.assoc (L.map η), h, Category.assoc, Category.assoc, k]
  simp only [Category.assoc]

end Bookkeeping

/-! ## The comparison `f_* ⟶ Rf_*` at the localization functor -/

universe u

attribute [local instance] HasDerivedCategory.standard

attribute [local implicit_reducible] TopCat.Sheaf DCAG.KFlat.modulePullback
  DCAG.KFlat.modulePushforward CategoryTheory.sheafCompose
  AlgebraicGeometry.SheafedSpace.sheaf DCAG.SheafOfModules.Tensor.ringSheaf

variable {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)

/-- The canonical morphism `Q(f_* K) ⟶ Rf_*(Q K)` for a complex `K` of `O_X`-modules. -/
def pushforwardComparisonQ
    (K : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    DerivedCategory.Q.obj ((pushforwardComplex f).obj K) ⟶
      (derivedPushforward f).obj (DerivedCategory.Q.obj K) :=
  (DerivedCategory.quotientCompQhIso
      (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y)).inv.app
        ((pushforwardComplex f).obj K) ≫
    ((derivedPushforwardUnit f).app
        ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj K) ≫
      (derivedPushforward f).map ((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app K))

/-! ## The derived counit -/

/-- For a complex `M` of `O_Y`-modules, the morphism `Lf^* M ⟶ f^* M` in terms of the comparison on
the homotopy category. -/
private lemma derivedPullbackNatTrans_app_eq
    (M : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules Y) ℤ) :
    (derivedPullbackNatTrans f).app M =
    (derivedPullback f).map ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).inv.app
      M) ≫
      (derivedPullbackComparison f).app ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj
          M) ≫
        (DerivedCategory.quotientCompQhIso
          (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
            ((pullbackComplex f).obj M) := by
  have hid : DerivedCategory.Qh.map
          (((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
            (ComplexShape.up ℤ)).hom.app M) ≫
        (DerivedCategory.quotientCompQhIso
          (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
            ((pullbackComplex f).obj M) =
      (DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
          ((pullbackComplex f).obj M) := by
    have h : DerivedCategory.Qh.map
        (((RingedSpaceModuleAdjunction.modulePullback f).mapHomotopyCategoryFactors
          (ComplexShape.up ℤ)).hom.app M) = 𝟙 _ :=
      DerivedCategory.Qh.map_id _
    rw [h]
    exact Category.id_comp _
  dsimp only [derivedPullbackNatTrans, NatTrans.comp_app, Functor.whiskerRight_app,
    Functor.whiskerLeft_app]
  rw [hid]

/-- For a complex `N` of `O_X`-modules, the morphism `Lf^*(f_* N) ⟶ Lf^* Rf_* N ⟶ N` is the morphism
`Lf^*(f_* N) ⟶ f^* f_* N ⟶ N`. See [Stacks, Tag 0FP1]. -/
theorem derivedCounit_pushforwardComparisonQ
    (N : CochainComplex (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X) ℤ) :
    (derivedPullback f).map (pushforwardComparisonQ f N) ≫
        (derivedAdjunction f).counit.app (DerivedCategory.Q.obj N) =
      (derivedPullbackNatTrans f).app ((pushforwardComplex f).obj N) ≫
        DerivedCategory.Q.map ((complexAdjunction f).counit.app N) := by
  have key := counit_comp_of_counit_fac (derivedAdjunction f)
    ((DerivedCategory.quotientCompQhIso
        (SheafOfModules.{u} (structureSheafRing Y))).inv.app
      ((pushforwardComplex f).obj N))
    ((derivedPushforwardUnit f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj N))
    ((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app N)
    ((derivedPullbackComparison f).app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj ((pushforwardComplex f).obj N)))
    (DerivedCategory.Qh.map ((homotopyPullbackPushforwardAdjunction f).counit.app
      ((HomotopyCategory.quotient _ (ComplexShape.up ℤ)).obj N)))
    ((DerivedCategory.quotientCompQhIso
        (AlgebraicGeometry.RingedSpace.KFlatDerivedPullback.Modules X)).hom.app
      ((pullbackComplex f).obj ((pushforwardComplex f).obj N)))
    (DerivedCategory.Q.map ((complexAdjunction f).counit.app N))
    (derivedAdjunction_counit_fac f _)
    (DerivedCategory.quotientCompQhIso_hom_naturality ((complexAdjunction f).counit.app N))
  refine key.trans ?_
  rw [derivedPullbackNatTrans_app_eq]

end DCAG.Cohomology.CupProductAndDerivedPushforwardOnRingedSpaces

end
