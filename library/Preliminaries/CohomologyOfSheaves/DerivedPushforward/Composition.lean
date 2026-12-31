/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Topology/Sheaves/Cohomology/DerivedPushforward/Composition.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Preliminaries.CohomologyOfSheaves.DerivedPushforward.PullbackPushforwardAdjunction
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Preliminaries.SheavesOnSpaces.Functors.Module.PullbackComp

/-!
# Composition of derived pushforwards

Let `f : X ⟶ Y` and `g : Y ⟶ Z` be morphisms of ringed spaces. Write `Rf_*`, `Rg_*` and `R(f ≫ g)_*`
for right derived functors of the degreewise pushforwards. The universal property of `R(f ≫ g)_*`
gives a canonical comparison `R(f ≫ g)_* ⟶ Rf_* ⋙ Rg_*`. It is an isomorphism if and only if `f_*`
carries K-injective complexes to complexes on which `g_*` computes `Rg_*`.

## Main definitions

* `DCAG.Cohomology.DerivedPushforwardComposition.derivedPushforwardComparison`: the comparison.
* `DCAG.Cohomology.DerivedPushforwardComposition.PushforwardComputesDerived`: the condition on
  `f_*`.

## Main results

* `DCAG.Cohomology.DerivedPushforwardComposition.isIso_derivedPushforwardComparison_iff`: the
  criterion.

## References

* [Stacks Project, Tag 0D5T](https://stacks.math.columbia.edu/tag/0D5T)
-/

@[expose] public section

open DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces
open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open RingedSpaceModuleAdjunction

namespace DCAG.Cohomology.DerivedPushforwardComposition

export RingedSpaceModuleAdjunction (ModuleSheaves)

universe u wX wY wZ

/-- Degreewise pushforward on the unbounded homotopy category, followed by localization to the
derived category. It is reducible since it only abbreviates a composite of functors. -/
noncomputable abbrev pushforwardToDerivedCategory
    {X Y : RingedSpace.{u, u}} [HasDerivedCategory.{wY} (ModuleSheaves Y)]
    (f : X ⟶ Y) :
    HomotopyCategory (ModuleSheaves X) (ComplexShape.up ℤ) ⥤
      DerivedCategory (ModuleSheaves Y) :=
  (modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ) ⋙ DerivedCategory.Qh

/-- The comparison from degreewise pushforward along `f ≫ g` to `Rf_* ⋙ Rg_*`: the isomorphism
`(f ≫ g)_* ≅ f_* ⋙ g_*`, then the comparison for `Rg_*`, then the one for `Rf_*`. -/
noncomputable def derivedPushforwardCompUnit {X Y Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{wX} (ModuleSheaves X)]
    [HasDerivedCategory.{wY} (ModuleSheaves Y)]
    [HasDerivedCategory.{wZ} (ModuleSheaves Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (Rf : DerivedCategory (ModuleSheaves X) ⥤ DerivedCategory (ModuleSheaves Y))
    (Rg : DerivedCategory (ModuleSheaves Y) ⥤ DerivedCategory (ModuleSheaves Z))
    (αf : pushforwardToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ Rf)
    (αg : pushforwardToDerivedCategory g ⟶ DerivedCategory.Qh ⋙ Rg) :
    pushforwardToDerivedCategory (f ≫ g) ⟶ DerivedCategory.Qh ⋙ (Rf ⋙ Rg) :=
  Functor.whiskerRight
      (Functor.mapHomotopyCategoryCompIso (modulePushforwardComp f g)
        (ComplexShape.up ℤ)).inv DerivedCategory.Qh ≫
    Functor.whiskerLeft
      ((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)) αg ≫
    Functor.whiskerRight αf Rg

/-- The value of `derivedPushforwardCompUnit` at an object of the homotopy category is a composite
of three morphisms. -/
theorem derivedPushforwardCompUnit_app {X Y Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{wX} (ModuleSheaves X)]
    [HasDerivedCategory.{wY} (ModuleSheaves Y)]
    [HasDerivedCategory.{wZ} (ModuleSheaves Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (Rf : DerivedCategory (ModuleSheaves X) ⥤ DerivedCategory (ModuleSheaves Y))
    (Rg : DerivedCategory (ModuleSheaves Y) ⥤ DerivedCategory (ModuleSheaves Z))
    (αf : pushforwardToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ Rf)
    (αg : pushforwardToDerivedCategory g ⟶ DerivedCategory.Qh ⋙ Rg)
    (K : HomotopyCategory (ModuleSheaves X) (ComplexShape.up ℤ)) :
    (derivedPushforwardCompUnit f g Rf Rg αf αg).app K =
      DerivedCategory.Qh.map
          ((Functor.mapHomotopyCategoryCompIso (modulePushforwardComp f g)
            (ComplexShape.up ℤ)).inv.app K) ≫
        αg.app (((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj K) ≫
        Rg.map (αf.app K) :=
  rfl

/-- The condition that the comparison `g_*(f_* I) ⟶ Rg_*(f_* I)` is an isomorphism for every
K-injective complex `I` of `O_X`-modules. It is reducible since it only abbreviates this
statement. -/
abbrev PushforwardComputesDerived {X Y Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{wY} (ModuleSheaves Y)]
    [HasDerivedCategory.{wZ} (ModuleSheaves Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (Rg : DerivedCategory (ModuleSheaves Y) ⥤ DerivedCategory (ModuleSheaves Z))
    (αg : pushforwardToDerivedCategory g ⟶ DerivedCategory.Qh ⋙ Rg) : Prop :=
  ∀ I : CochainComplex (ModuleSheaves X) ℤ, I.IsKInjective →
    IsIso (αg.app (((modulePushforward f).mapHomotopyCategory (ComplexShape.up ℤ)).obj
      ((HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).obj I)))

/-- The middle factor of a three-fold composite is invertible as soon as the composite and the two
outer factors are. -/
theorem isIso_middle_of_comp {C : Type*} [Category C] {W X Y Z : C} {a : W ⟶ X} {b : X ⟶ Y}
    {c : Y ⟶ Z} [IsIso a] [IsIso c] (h : IsIso (a ≫ b ≫ c)) : IsIso b :=
  have := h
  have : IsIso (b ≫ c) := IsIso.of_isIso_comp_left a (b ≫ c)
  IsIso.of_isIso_comp_right b c

section

variable {X Y Z : RingedSpace.{u, u}}
    [HasDerivedCategory.{wX} (ModuleSheaves X)]
    [HasDerivedCategory.{wY} (ModuleSheaves Y)]
    [HasDerivedCategory.{wZ} (ModuleSheaves Z)]
    (f : X ⟶ Y) (g : Y ⟶ Z)
    (Rf : DerivedCategory (ModuleSheaves X) ⥤ DerivedCategory (ModuleSheaves Y))
    (Rg : DerivedCategory (ModuleSheaves Y) ⥤ DerivedCategory (ModuleSheaves Z))
    (Rgf : DerivedCategory (ModuleSheaves X) ⥤ DerivedCategory (ModuleSheaves Z))
    (αf : pushforwardToDerivedCategory f ⟶ DerivedCategory.Qh ⋙ Rf)
    (αg : pushforwardToDerivedCategory g ⟶ DerivedCategory.Qh ⋙ Rg)
    (αgf : pushforwardToDerivedCategory (f ≫ g) ⟶ DerivedCategory.Qh ⋙ Rgf)

/-- The canonical comparison from a derived pushforward along `f ≫ g` to the composite of
derived pushforwards along `f` and `g`, obtained from the universal property of the former.

By `CategoryTheory.Functor.rightDerived_fac`, precomposing it with `αgf` returns
`derivedPushforwardCompUnit f g Rf Rg αf αg`, which characterizes it. -/
noncomputable def derivedPushforwardComparison
    [Rgf.IsRightDerivedFunctor αgf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))] :
    Rgf ⟶ Rf ⋙ Rg :=
  Rgf.rightDerivedDesc αgf
    (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ)) _
    (derivedPushforwardCompUnit f g Rf Rg αf αg)

/-- A K-injective complex computes any derived pushforward: the comparison of a right derived
functor of degreewise pushforward is invertible there. -/
theorem isIso_app_of_isKInjective
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))]
    (I : CochainComplex (ModuleSheaves X) ℤ) (hI : I.IsKInjective) :
    IsIso (αf.app ((HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).obj I)) :=
  (Functor.hasPointwiseRightDerivedFunctor_and_isIso_app_of_exists_quasiIso_isKInjective.{
      u, wY, wX, u + 1, u + 1, u + 1}
      (pushforwardToDerivedCategory f)
        (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective X)).2
    DerivedCategory.Qh Rf αf I hI

/-- If `f_*` carries K-injective complexes to complexes on which `g_*` computes `Rg_*`, then
`Rf_* ⋙ Rg_*` is a right derived functor of degreewise pushforward along `f ≫ g`. -/
theorem isRightDerivedFunctor_comp
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))]
    (h : PushforwardComputesDerived f g Rg αg) :
    (Rf ⋙ Rg).IsRightDerivedFunctor (derivedPushforwardCompUnit f g Rf Rg αf αg)
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ)) := by
  refine
    isRightDerivedFunctor_of_isIso_app_isKInjective.{
      u, wZ, wX, u + 1, u + 1, u + 1}
    (pushforwardToDerivedCategory (f ≫ g))
      (DCAG.Cohomology.DerivedAdjunctionOnRingedSpaces.exists_quasiIso_isKInjective X)
    DerivedCategory.Qh _ _ fun I hI ↦ ?_
  rw [derivedPushforwardCompUnit_app]
  have h₂ := h I hI
  have h₃ := isIso_app_of_isKInjective f Rf αf I hI
  infer_instance

/-- If `f_*` carries K-injective complexes to complexes on which `g_*` computes `Rg_*`, then the
comparison `R(f ≫ g)_* ⟶ Rf_* ⋙ Rg_*` is an isomorphism. -/
theorem isIso_derivedPushforwardComparison
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))]
    [Rgf.IsRightDerivedFunctor αgf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))]
    (h : PushforwardComputesDerived f g Rg αg) :
    IsIso (derivedPushforwardComparison f g Rf Rg Rgf αf αg αgf) :=
  (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc Rgf αgf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ)) (Rf ⋙ Rg)
      (derivedPushforwardCompUnit f g Rf Rg αf αg)).1
    (isRightDerivedFunctor_comp f g Rf Rg αf αg h)

/-- The canonical comparison from a derived pushforward along `f ≫ g` to the composite of derived
pushforwards along `f` and `g` is an isomorphism exactly when degreewise pushforward along `f`
carries K-injective complexes to complexes computing the derived pushforward along `g`. -/
theorem isIso_derivedPushforwardComparison_iff
    [Rf.IsRightDerivedFunctor αf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))]
    [Rgf.IsRightDerivedFunctor αgf
      (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ))] :
    IsIso (derivedPushforwardComparison f g Rf Rg Rgf αf αg αgf) ↔
      PushforwardComputesDerived f g Rg αg := by
  refine ⟨fun hiso I hI ↦ ?_, isIso_derivedPushforwardComparison f g Rf Rg Rgf αf αg αgf⟩
  have hgf := isIso_app_of_isKInjective (f ≫ g) Rgf αgf I hI
  have h₃ := isIso_app_of_isKInjective f Rf αf I hI
  have hfac := Functor.rightDerived_fac_app Rgf αgf
    (HomotopyCategory.quasiIso (ModuleSheaves X) (ComplexShape.up ℤ)) (Rf ⋙ Rg)
    (derivedPushforwardCompUnit f g Rf Rg αf αg)
    ((HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).obj I)
  have hunit := IsIso.comp_isIso' hgf
    (NatIso.isIso_app_of_isIso (derivedPushforwardComparison f g Rf Rg Rgf αf αg αgf)
      (DerivedCategory.Qh.obj
        ((HomotopyCategory.quotient (ModuleSheaves X) (ComplexShape.up ℤ)).obj I)))
  rw [derivedPushforwardComparison, hfac, derivedPushforwardCompUnit_app] at hunit
  exact isIso_middle_of_comp hunit

end

end DCAG.Cohomology.DerivedPushforwardComposition

end
