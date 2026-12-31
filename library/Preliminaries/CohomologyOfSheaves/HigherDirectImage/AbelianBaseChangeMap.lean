/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/HigherDirectImage/AbelianBaseChangeMap.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Topology.Sheaves.Abelian
import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The base change map for a square of additive functors

A commutative square of functors whose horizontal arrows are left adjoints has a mate
`F ⋙ G ⟶ G' ⋙ F'`. For additive functors between abelian categories with `G` exact, the mate
descends to a transformation `RF ⋙ RG ⟶ RG' ⋙ RF'` of right derived functors on bounded below
derived categories. For the direct and inverse images of abelian sheaves along a commutative
square of topological spaces it is the base change map `g⁻¹ Rf_* ⟶ Rf'_* g'⁻¹`; the inverse image
of abelian sheaves is exact for every continuous map.

## Main definitions

* `DCAG.Cohomology.BaseChange.mate`: the mate `F ⋙ G ⟶ G' ⋙ F'` of a commutative square.
* `DCAG.Cohomology.BaseChange.onHomotopy`: the map that a comparison `F ⋙ G ⟶ G' ⋙ F'` induces
  on the bounded below homotopy category.
* `DCAG.Cohomology.BaseChange.derived`: its descent `RF ⋙ RG ⟶ RG' ⋙ RF'`.

## Main results

* `DCAG.Cohomology.BaseChange.unit_comp_map_mate`: the equation that determines the mate.
* `DCAG.Cohomology.BaseChange.derived_fac`: the equation that determines `derived`.
* `DCAG.Cohomology.BaseChange.exactUnit_isIso`: the right derived functor of an exact functor is
  computed degreewise.

## References

* [Stacks Project, Tag 02N7](https://stacks.math.columbia.edu/tag/02N7)
* [Stacks Project, Tag 09V6](https://stacks.math.columbia.edu/tag/09V6)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits

namespace DCAG.Cohomology.BaseChange

attribute [local instance] HasDerivedCategory.standard

/-! ### The mate of a commutative square of adjunctions -/

section Mate

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]

/-- The mate `F ⋙ G ⟶ G' ⋙ F'` of an isomorphism `P' ⋙ F ≅ F' ⋙ P`, where `G` and `G'` are left
adjoint to `P` and `P'`. -/
noncomputable def mate {G : B ⥤ D} {P : D ⥤ B} (adj : G ⊣ P)
    {G' : A ⥤ C} {P' : C ⥤ A} (adj' : G' ⊣ P')
    (F : A ⥤ B) (F' : C ⥤ D) (e : P' ⋙ F ≅ F' ⋙ P) :
    F ⋙ G ⟶ G' ⋙ F' :=
  Functor.whiskerRight (Functor.whiskerRight adj'.unit F) G ≫
    Functor.whiskerRight (Functor.associator G' P' F).hom G ≫
    Functor.whiskerRight (Functor.whiskerLeft G' e.hom) G ≫
    (Functor.associator G' (F' ⋙ P) G).hom ≫
    Functor.whiskerLeft G' ((Functor.associator F' P G).hom ≫
      Functor.whiskerLeft F' adj.counit ≫ F'.rightUnitor.hom)

/-- The components of `DCAG.Cohomology.BaseChange.mate`. -/
theorem mate_app {G : B ⥤ D} {P : D ⥤ B} (adj : G ⊣ P)
    {G' : A ⥤ C} {P' : C ⥤ A} (adj' : G' ⊣ P')
    (F : A ⥤ B) (F' : C ⥤ D) (e : P' ⋙ F ≅ F' ⋙ P) (X : A) :
    (mate adj adj' F F' e).app X =
      G.map (F.map (adj'.unit.app X)) ≫ G.map (e.hom.app (G'.obj X)) ≫
        adj.counit.app (F'.obj (G'.obj X)) := by
  simp [mate, Functor.associator, Functor.rightUnitor]

/-- The transpose of the mate across the adjunction of `G` is `F` applied to the unit of the
adjunction of `G'`, followed by the given isomorphism. This determines the mate. -/
theorem unit_comp_map_mate {G : B ⥤ D} {P : D ⥤ B} (adj : G ⊣ P)
    {G' : A ⥤ C} {P' : C ⥤ A} (adj' : G' ⊣ P')
    (F : A ⥤ B) (F' : C ⥤ D) (e : P' ⋙ F ≅ F' ⋙ P) (a : A) :
    adj.unit.app (F.obj a) ≫ P.map ((mate adj adj' F F' e).app a) =
      F.map (adj'.unit.app a) ≫ e.hom.app (G'.obj a) := by
  rw [mate_app, ← G.map_comp_assoc]
  simp

end Mate

/-! ### Descending a square to bounded below derived categories -/

section Derived

variable {A B C D : Type*} [Category* A] [Category* B] [Category* C] [Category* D]
  [Abelian A] [Abelian B] [Abelian C] [Abelian D]
  [EnoughInjectives A] [EnoughInjectives B] [EnoughInjectives C]
  (F : A ⥤ B) (F' : C ⥤ D) (G : B ⥤ D) (G' : A ⥤ C)
  [F.Additive] [F'.Additive] [G.Additive] [G'.Additive]

/-- Apply a natural transformation degreewise on the bounded below homotopy category. -/
noncomputable def mapPlus {E H : A ⥤ D} [E.Additive] [H.Additive] (τ : E ⟶ H) :
    E.mapHomotopyCategoryPlus ⟶ H.mapHomotopyCategoryPlus where
  app K := ObjectProperty.homMk ((τ.mapHomotopyCategory (.up ℤ)).app K.obj)
  naturality _ _ φ := by
    ext
    exact (τ.mapHomotopyCategory (.up ℤ)).naturality φ.hom

/-- The transformation on the bounded below homotopy category induced by `τ : F ⋙ G ⟶ G' ⋙ F'`: `τ`
applied degreewise, followed by the units of `RG'` and `RF'`. The isomorphism `e` replaces `RG` by
`G` applied degreewise. -/
@[sga "4 XVII 4.2.13" "special case"]
noncomputable def onHomotopy (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus) :
    (F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh) ⋙ G.rightDerivedFunctorPlus ⟶
      DerivedCategory.Plus.Qh ⋙ (G'.rightDerivedFunctorPlus ⋙ F'.rightDerivedFunctorPlus) :=
  (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft F.mapHomotopyCategoryPlus e.inv ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight
      ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (F ⋙ G))).hom ≫
        mapPlus τ ≫ (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl (G' ⋙ F'))).inv)
      DerivedCategory.Plus.Qh ≫
    (Functor.associator _ _ _).hom ≫
    Functor.whiskerLeft G'.mapHomotopyCategoryPlus F'.rightDerivedFunctorPlusUnith ≫
    (Functor.associator _ _ _).inv ≫
    Functor.whiskerRight G'.rightDerivedFunctorPlusUnith F'.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom

/-- The descent `RF ⋙ RG ⟶ RG' ⋙ RF'` of a comparison `τ : F ⋙ G ⟶ G' ⋙ F'` to bounded below
derived categories, by the universal property of `RF ⋙ RG` as a right derived functor of
`F ⋙ G`. -/
noncomputable def derived (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus) :
    F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus ⟶
      G'.rightDerivedFunctorPlus ⋙ F'.rightDerivedFunctorPlus := by
  let α := Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom
  letI : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor α
      (HomotopyCategory.Plus.quasiIso A) :=
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso α
      (fun K ↦ by dsimp [α]; infer_instance)
  exact (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).rightDerivedDesc α
    (HomotopyCategory.Plus.quasiIso A) _ (onHomotopy F F' G G' τ e)

/-- `derived` composed with the unit of `RF` is `onHomotopy`. This determines `derived`. -/
theorem derived_fac (τ : F ⋙ G ⟶ G' ⋙ F')
    (e : G.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ≅
      DerivedCategory.Plus.Qh ⋙ G.rightDerivedFunctorPlus) :
    Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
      (Functor.associator _ _ _).hom ≫
      Functor.whiskerLeft DerivedCategory.Plus.Qh (derived F F' G G' τ e) =
        onHomotopy F F' G G' τ e := by
  let α := Functor.whiskerRight F.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus ≫
    (Functor.associator _ _ _).hom
  let _ : (F.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus).IsRightDerivedFunctor α
      (HomotopyCategory.Plus.quasiIso A) :=
    (HomotopyCategory.Plus.localizerMorphism_derives _).isRightDerivedFunctor_of_isIso α
      (fun K ↦ by dsimp [α]; infer_instance)
  unfold derived
  rw [← Category.assoc]
  apply Functor.rightDerived_fac

end Derived

/-- The unit of the right derived functor of an exact functor is invertible: the derived functor is
computed degreewise. -/
instance exactUnit_isIso {A B : Type*} [Category* A] [Category* B]
    [Abelian A] [Abelian B] [EnoughInjectives A] (F : A ⥤ B) [F.Additive]
    [PreservesFiniteLimits F] [PreservesFiniteColimits F] :
    IsIso F.rightDerivedFunctorPlusUnith :=
  F.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology

/-! ### Abelian sheaves on topological spaces -/

universe u

/-- Direct image of abelian sheaves is additive. -/
noncomputable instance abelianPushforward_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).Additive :=
  (TopCat.Sheaf.pushforward AddCommGrpCat.{u} f).additive_of_preserves_binary_products

/-- Inverse image of abelian sheaves is additive. -/
noncomputable instance abelianInverseImage_additive {X Y : TopCat.{u}} (f : X ⟶ Y) :
    (TopCat.Sheaf.pullback AddCommGrpCat.{u} f).Additive := by
  let _ : PreservesBinaryBiproducts (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) :=
    preservesBinaryBiproducts_of_preservesBinaryCoproducts _
  exact Functor.additive_of_preservesBinaryBiproducts _

/-- Inverse image of abelian sheaves preserves finite limits. -/
noncomputable instance abelianInverseImage_preservesFiniteLimits
    {X Y : TopCat.{u}} (f : X ⟶ Y) :
    PreservesFiniteLimits (TopCat.Sheaf.pullback AddCommGrpCat.{u} f) := by
  apply Functor.sheafPullbackConstruction.preservesFiniteLimits

end DCAG.Cohomology.BaseChange
