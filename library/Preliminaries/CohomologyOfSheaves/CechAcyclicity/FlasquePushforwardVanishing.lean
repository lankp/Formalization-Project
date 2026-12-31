/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/CechAcyclicity/FlasquePushforwardVanishing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

import Preliminaries.CohomologyOnSites.HigherDirectImage.CompositeRightDerivedFunctors
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.CategoryTheory.EffectiveEpi.Comp
public import Mathlib.CategoryTheory.ExtremalEpi
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.CohomologyOfSheaves.CechAcyclicity.PushforwardOfAnInjective
public import Preliminaries.DerivedCategories.DerivedCategory.RightDerivedFunctorInjective.Exactness
import Mathlib.Algebra.Category.ModuleCat.EnoughInjectives
import Preliminaries.CohomologyOfSheaves.CechAcyclicity.FlasqueModulesAreAcyclic
import Preliminaries.CohomologyOfSheaves.HigherDirectImage.SheafifiedCohomologyPresheaf
import Preliminaries.DerivedCategories.DerivedCategory.CompositionOfRightDerivedFunctors
import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
import Preliminaries.Tags.StacksAttribute
import all Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus

/-!
# Flasque sheaves of modules are acyclic for pushforward

Let `f : X ⟶ Y` be a morphism of ringed spaces and let `F` be a sheaf of `O_X`-modules whose
underlying sheaf of abelian groups is flasque. Tag 09T0 says that all positive higher direct
images `R^p f_* F` vanish.

The `p`-th higher direct image is the sheafification of `V ↦ H^p(f⁻¹ V, F)` [Stacks, Tag 01E4], and
these groups vanish because `F` is acyclic for sections over every open [Stacks, Tag 09SY].

## Main results

* `DCAG.Cohomology.FlasquePushforward.isZero_rightDerivedPlus_modulePushforward_of_isFlasque`:
  the positive higher direct images of a flasque sheaf of modules are zero.

## References

* [Stacks Project, Tag 09T0](https://stacks.math.columbia.edu/tag/09T0)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace TopCat
open DCAG.Cohomology.HigherDirectImagePresheaf DCAG.Cohomology.FlasqueAcyclic

namespace DCAG.Cohomology.FlasquePushforward

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance] preservesBinaryBiproducts_of_preservesBinaryProducts

-- Without this shortcut the search for `HasRightDerivedFunctor` runs out of heartbeats.
attribute [local instance] DCAG.Cohomology.PushforwardAcyclic.sheafOfModules_abelian

/-- An object acyclic for `E` is acyclic for the composite of `E` with an exact functor. -/
private lemma isIso_rightDerivedFunctorPlusUnit_comp_app
    {A B C : Type*} [Category* A] [Category* B] [Category* C] [Abelian A] [Abelian B] [Abelian C]
    [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C] [EnoughInjectives A]
    [EnoughInjectives B] (E : A ⥤ B) (G : B ⥤ C) [E.Additive] [G.Additive]
    [IsIso G.rightDerivedFunctorPlusUnith] (K : HomotopyCategory.Plus A)
    [IsIso (E.rightDerivedFunctorPlusUnith.app K)] :
    IsIso ((E ⋙ G).rightDerivedFunctorPlusUnith.app K) := by
  let S := E ⋙ G
  let β : S.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh ⟶
      DerivedCategory.Plus.Qh ⋙ E.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus :=
    Functor.whiskerRight (Functor.mapHomotopyCategoryPlusCompIso (Iso.refl S)).inv
        DerivedCategory.Plus.Qh ≫
      Functor.whiskerLeft E.mapHomotopyCategoryPlus G.rightDerivedFunctorPlusUnith ≫
      Functor.whiskerRight E.rightDerivedFunctorPlusUnith G.rightDerivedFunctorPlus
  let t := S.rightDerivedFunctorPlus.rightDerivedDesc S.rightDerivedFunctorPlusUnith
    (HomotopyCategory.Plus.quasiIso A)
    (E.rightDerivedFunctorPlus ⋙ G.rightDerivedFunctorPlus) β
  have ht : S.rightDerivedFunctorPlusUnith ≫ Functor.whiskerLeft DerivedCategory.Plus.Qh t = β :=
    Functor.rightDerived_fac _ _ _ _ _
  have : IsIso t := (Functor.isIso_iff_rightAcyclic_obj_injective E G t ht).2 fun I _ ↦
    NatIso.isIso_app_of_isIso G.rightDerivedFunctorPlusUnith _
  have hβ : IsIso (β.app K) := by
    dsimp [β]
    have hcoh : IsIso (DerivedCategory.Plus.Qh.map
        ((Functor.mapHomotopyCategoryPlusCompIso (Iso.refl S)).inv.app K)) := by
      infer_instance
    have hG : IsIso (G.rightDerivedFunctorPlusUnith.app (E.mapHomotopyCategoryPlus.obj K)) :=
      NatIso.isIso_app_of_isIso G.rightDerivedFunctorPlusUnith _
    exact IsIso.comp_isIso' hcoh (IsIso.comp_isIso' hG inferInstance)
  have hfac : S.rightDerivedFunctorPlusUnith.app K ≫
      t.app (DerivedCategory.Plus.Qh.obj K) = β.app K := by
    simpa using congrArg (fun α ↦ α.app K) ht
  exact IsIso.of_isIso_fac_right hfac

/-- The right derived functor of `S` at an `S`-acyclic object has no homology in positive
degrees. -/
private lemma isZero_homology_rightDerivedFunctorPlus
    {A B : Type*} [Category* A] [Category* B] [Abelian A] [Abelian B]
    [HasDerivedCategory A] [HasDerivedCategory B] [EnoughInjectives A] (S : A ⥤ B) [S.Additive]
    (F : A)
    [IsIso (S.rightDerivedFunctorPlusUnith.app ((HomotopyCategory.Plus.singleFunctor A 0).obj F))]
    (i : ℤ) (hi : 0 < i) :
    IsZero ((S.rightDerivedFunctorPlus ⋙ DerivedCategory.Plus.homologyFunctor B i).obj
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor A 0).obj F))) := by
  have hsingle : IsZero ((DerivedCategory.Plus.homologyFunctor B i).obj
      ((DerivedCategory.Plus.singleFunctor B 0).obj (S.obj F))) :=
    DerivedCategory.Plus.isZero_homology_of_isLE _ 0 i hi
  exact (hsingle.of_iso ((DerivedCategory.Plus.homologyFunctor B i).mapIso
    ((Functor.mapSingleFunctorCompQhIso S).app F))).of_iso
      (asIso ((DerivedCategory.Plus.homologyFunctor B i).map
        (S.rightDerivedFunctorPlusUnith.app _))).symm

private lemma isZero_sectionsDerivedPlus_of_isFlasque
    {X : RingedSpace.{u, u}}
    (F : SheafOfModules.{u} (structureSheafRing X))
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf _).obj F)]
    (U : Opens X.carrier) (i : ℤ) (hi : 0 < i) :
    IsZero (((secF (structureSheafRing X) U).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor AddCommGrpCat.{u} i).obj
      (DerivedCategory.Plus.Qh.obj
        ((HomotopyCategory.Plus.singleFunctor
          (SheafOfModules.{u} (structureSheafRing X)) 0).obj F))) := by
  let E := _root_.SheafOfModules.evaluation (structureSheafRing X) (op U)
  let G := forget₂ (ModuleCat.{u}
    ((structureSheafRing X).obj.obj (op U))) AddCommGrpCat.{u}
  let S := E ⋙ G
  let K := (HomotopyCategory.Plus.singleFunctor
    (SheafOfModules.{u} (structureSheafRing X)) 0).obj F
  have : (E.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).HasRightDerivedFunctor
      (HomotopyCategory.Plus.quasiIso (SheafOfModules (structureSheafRing X))) :=
    Functor.HasRightDerivedFunctor.mk' E.rightDerivedFunctorPlus E.rightDerivedFunctorPlusUnith
  have hE : E.rightAcyclic F :=
    rightAcyclic_evaluation_of_isFlasque (F := F) (U := U)
      (R := structureSheafRing X) (by infer_instance)
  have : PreservesFiniteLimits G := inferInstance
  have : PreservesFiniteColimits G := inferInstance
  have : G.PreservesHomology := Functor.preservesHomologyOfExact G
  have : IsIso G.rightDerivedFunctorPlusUnith :=
    G.isIso_rightDerivedFunctorPlusUnit_of_preservesHomology
  have : IsIso (E.rightDerivedFunctorPlusUnith.app K) := hE
  have : IsIso (S.rightDerivedFunctorPlusUnith.app K) :=
    isIso_rightDerivedFunctorPlusUnit_comp_app E G K
  exact isZero_homology_rightDerivedFunctorPlus S F i hi

private lemma isZero_preimageHypercohomologyPresheaf_of_isFlasque
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X))
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf _).obj F)]
    (i : ℤ) (hi : 0 < i) :
    IsZero (preimageHypercohomologyPresheaf f
      (DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor
        (SheafOfModules.{u} (structureSheafRing X)) 0).obj F)) i) := by
  let K := DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor
    (SheafOfModules.{u} (structureSheafRing X)) 0).obj F)
  let P := preimageHypercohomologyPresheaf f K i
  have hPobj (V : (Opens Y.carrier)ᵒᵖ) : IsZero (P.obj V) := by
    let U := (RingedSpaceModuleAdjunction.opensMap f).obj V.unop
    let G := forget₂ (ModuleCat.{u} ((structureSheafRing Y).obj.obj V))
      AddCommGrpCat.{u}
    have hgroups : IsZero (((RingedSpaceModuleAdjunction.modulePushforward f ⋙
        SheafOfModules.forget (structureSheafRing Y)).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor
          (PresheafOfModules (structureSheafRing Y).obj) i ⋙
        PresheafOfModules.toPresheaf (structureSheafRing Y).obj ⋙
        (evaluation (Opens Y.carrier)ᵒᵖ AddCommGrpCat.{u}).obj (op V.unop)).obj K) :=
      IsZero.of_iso (isZero_sectionsDerivedPlus_of_isFlasque F U i hi)
        ((preimageHypercohomologyPresheafEvaluationIso f V.unop i).app K)
    have hgroups' : IsZero (G.obj (P.obj V)) := by
      change IsZero (((PresheafOfModules.toPresheaf
        (structureSheafRing Y).obj).obj
          ((DerivedCategory.Plus.homologyFunctor
            (PresheafOfModules (structureSheafRing Y).obj) i).obj
            ((RingedSpaceModuleAdjunction.modulePushforward f ⋙
                SheafOfModules.forget
                  (structureSheafRing Y)).rightDerivedFunctorPlus.obj
              K))).obj V)
      exact hgroups
    exact (IsZero.iff_id_eq_zero _).mpr
      (G.map_injective (by simpa using (IsZero.iff_id_eq_zero _).mp hgroups'))
  exact (IsZero.iff_id_eq_zero _).mpr
    (PresheafOfModules.hom_ext fun V ↦ (IsZero.iff_id_eq_zero _).mp (hPobj V))

/-- A flasque sheaf of modules has vanishing positive higher direct images under any
morphism of ringed spaces. -/
@[stacks 09T0, sga "4 V 5.2" "special case"]
public lemma isZero_rightDerivedPlus_modulePushforward_of_isFlasque
    {X Y : RingedSpace.{u, u}} (f : X ⟶ Y)
    (F : SheafOfModules.{u} (structureSheafRing X))
    [TopCat.Sheaf.IsFlasque ((SheafOfModules.toSheaf _).obj F)]
    (p : ℤ) (hp : 0 < p) :
    IsZero (((RingedSpaceModuleAdjunction.modulePushforward f).rightDerivedPlus p).obj F) := by
  let K := DerivedCategory.Plus.Qh.obj ((HomotopyCategory.Plus.singleFunctor
    (SheafOfModules.{u} (structureSheafRing X)) 0).obj F)
  have hQh : IsZero (((RingedSpaceModuleAdjunction.modulePushforward f).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ p).obj K) :=
    IsZero.of_iso
      (Functor.map_isZero (PresheafOfModules.sheafification
        (𝟙 (structureSheafRing Y).obj))
        (isZero_preimageHypercohomologyPresheaf_of_isFlasque f F p hp))
      ((derivedPushforwardPlusHomologyIsoSheafifyPreimageHypercohomology f p).app K)
  have eTarget :
      (((RingedSpaceModuleAdjunction.modulePushforward f).rightDerivedFunctorPlus ⋙
        DerivedCategory.Plus.homologyFunctor _ p).obj K) ≅
      (((RingedSpaceModuleAdjunction.modulePushforward f).rightDerivedPlus p).obj F) :=
    ((RingedSpaceModuleAdjunction.modulePushforward f).rightDerivedFunctorPlus ⋙
      DerivedCategory.Plus.homologyFunctor _ p).mapIso
        ((Functor.mapSingleFunctorCompQhIso
          (𝟭 (SheafOfModules.{u} (structureSheafRing X)))).app F)
  exact IsZero.of_iso hQh eTarget.symm

end DCAG.Cohomology.FlasquePushforward
