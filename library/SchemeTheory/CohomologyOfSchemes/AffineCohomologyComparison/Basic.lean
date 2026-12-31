/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineCohomologyComparison/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.ModulesOnSites.Topologies.ModuleTypesOnSite
public import Preliminaries.SitesAndSheaves.Continuous
public import Preliminaries.SitesAndSheaves.CoverLifting
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import Std.Tactic.BVDecide.Normalize.Prop

/-!
# Cohomology along an affine morphism

Let `f : X ⟶ S` be an affine morphism of schemes and `F` a quasi-coherent `𝒪_X`-module.  Then
`H^i(X, F) ≅ H^i(S, f_* F)` as modules over `Γ(S, ⊤)`, for every `i`.

## Main definitions

* `rightDerivedPlusCollapseIso`, `rightDerivedCollapseIso`: `R^n (G ∘ F)(X) ≅ R^n G (F X)` for an
  `F`-acyclic `X`, if `F` takes injective objects to `G`-acyclic ones.
* `cohomologyIsoPushforward`: the isomorphism above.

## Main results

* `rightAcyclic_pushforward_of_isAffineHom`: a quasi-coherent module is acyclic for the direct image
  along an affine morphism.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 015M, 01EX, 01EZ, 01XC, 089W
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Cohomology.AffineBase
open AlgebraicGeometry (moduleGlobalSections)
open scoped AlgebraicGeometry

namespace DCAG.Cohomology.AffineComparison

universe u

attribute [local instance] HasDerivedCategory.standard
attribute [local instance 2000] HomotopyCategory.Plus.instHasPointwiseRightDerivedFunctorQuasiIso

/-! ### The collapse of a composite at an acyclic object -/

section Collapse

variable {A B C : Type*} [Category* A] [Category* B] [Category* C]
  [Abelian A] [Abelian B] [Abelian C]
  [HasDerivedCategory A] [HasDerivedCategory B] [HasDerivedCategory C]
  [EnoughInjectives A] [EnoughInjectives B]
  (F : A ⥤ B) (G : B ⥤ C) [F.Additive] [G.Additive]

omit [EnoughInjectives B] in
/-- The unit of the right derived functor of `F` is invertible at an `F`-acyclic object. -/
theorem isIso_rightDerivedFunctorPlusUnith_app_of_rightAcyclic (X : A) (hX : F.rightAcyclic X) :
    IsIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) := by
  have hX' : IsIso (((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A)).app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X)) := hX
  have hd := (Functor.isRightDerivedFunctor_iff_isIso_rightDerivedDesc
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerived
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith).1 inferInstance
  rw [← Functor.rightDerived_fac_app _
    ((F.mapHomotopyCategoryPlus ⋙ DerivedCategory.Plus.Qh).totalRightDerivedUnit
      DerivedCategory.Plus.Qh (HomotopyCategory.Plus.quasiIso A))
    (HomotopyCategory.Plus.quasiIso A) F.rightDerivedFunctorPlus
    F.rightDerivedFunctorPlusUnith]
  infer_instance

/-- The right derived functor of `F` takes `X[0]` to `F(X)[0]`, for an `F`-acyclic object `X`. -/
def rightDerivedFunctorPlusObjSingleIso (X : A) (hX : F.rightAcyclic X) :
    F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≅
      (DerivedCategory.Plus.singleFunctor B 0).obj (F.obj X) :=
  haveI := isIso_rightDerivedFunctorPlusUnith_app_of_rightAcyclic F X hX
  F.rightDerivedFunctorPlus.mapIso ((Functor.singleFunctorPlusIsoCompQh 0).app X) ≪≫
    (asIso (F.rightDerivedFunctorPlusUnith.app
      ((HomotopyCategory.Plus.singleFunctor A 0).obj X))).symm ≪≫
    F.mapSingleFunctorCompQhIso.app X

/-- Let `F` take injective objects to `G`-acyclic objects and let `X` be `F`-acyclic.  Then
`R^n (G ∘ F)(X) ≅ R^n G (F X)`, for the derived functors indexed by integers. -/
def rightDerivedPlusCollapseIso
    (hFG : ∀ I : A, Injective I → G.rightAcyclic (F.obj I))
    (X : A) (hX : F.rightAcyclic X) (n : ℤ) :
    ((F ⋙ G).rightDerivedPlus n).obj X ≅ (G.rightDerivedPlus n).obj (F.obj X) :=
  (DerivedCategory.Plus.homologyFunctor C n).mapIso
    ((CategoryTheory.Functor.rightDerivedFunctorPlusCompIsoOfRightAcyclic F G hFG).app
        ((DerivedCategory.Plus.singleFunctor A 0).obj X) ≪≫
      G.rightDerivedFunctorPlus.mapIso (rightDerivedFunctorPlusObjSingleIso F X hX))

/-- Let `F` take injective objects to `G`-acyclic objects and let `X` be `F`-acyclic.  Then
`R^n (G ∘ F)(X) ≅ R^n G (F X)`. -/
def rightDerivedCollapseIso
    (hFG : ∀ I : A, Injective I → G.rightAcyclic (F.obj I))
    (X : A) (hX : F.rightAcyclic X) (n : ℕ) :
    ((F ⋙ G).rightDerived n).obj X ≅ (G.rightDerived n).obj (F.obj X) :=
  (DCAG.DerivedIndexing.rightDerivedIso (F ⋙ G) n).app X ≪≫
    rightDerivedPlusCollapseIso F G hFG X hX n ≪≫
    ((DCAG.DerivedIndexing.rightDerivedIso G n).app (F.obj X)).symm

end Collapse

/-! ### Acyclicity for the direct image -/

section Acyclicity

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/-- A quasi-coherent module is acyclic for the direct image along an affine morphism
([Stacks, Tag 01XC]). -/
theorem rightAcyclic_pushforward_of_isAffineHom
    [AlgebraicGeometry.IsAffineHom f] (F : X.Modules) [F.IsQuasicoherent] :
    (AlgebraicGeometry.Scheme.Modules.pushforward f).rightAcyclic F := by
  refine (DCAG.DerivedIndexing.rightAcyclic_iff_forall_nat
    (AlgebraicGeometry.Scheme.Modules.pushforward f) F).2 fun n hn ↦ ?_
  exact (DCAG.DerivedIndexing.isZero_rightDerived_obj_iff _ n F).2
    (DCAG.Cohomology.Affine.isZero_rightDerived_pushforward_of_isAffineHom f F (n : ℤ)
      (by exact_mod_cast hn))

/-- The direct image of an injective module is acyclic for global sections, for every morphism
([Stacks, Tag 01EX], part (2)). -/
theorem rightAcyclic_moduleGlobalSections_pushforward_obj
    (I : X.Modules) (hI : Injective I) :
    (moduleGlobalSections S).rightAcyclic
      ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj I) :=
  @DCAG.Cohomology.PushforwardAcyclic.pushforward_injective_rightAcyclic _ _
    (asRingedSpaceHom f) I hI ⊤

end Acyclicity

/-! ### The comparison -/

section Comparison

variable {X S : AlgebraicGeometry.Scheme.{u}} (f : X ⟶ S)

/-- `H^n(X, F)` as a module over `Γ(S, ⊤)` is the `n`-th right derived functor of `Γ(S, f_* −)` at
`F`. -/
def restrictScalarsRightDerivedIso (F : X.Modules) (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F) ≅
      ((AlgebraicGeometry.Scheme.Modules.pushforward f ⋙
        moduleGlobalSections S).rightDerived n).obj F :=
  let R := ModuleCat.restrictScalars.{u} f.appTop.hom
  have _ : R.Additive := ⟨by intros; rfl⟩
  have _ : PreservesFiniteLimits R := ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  have _ : PreservesFiniteColimits R := ⟨fun _ _ _ ↦ ⟨fun {_} ↦ inferInstance⟩⟩
  have _ : R.PreservesHomology := Functor.preservesHomologyOfExact R
  (DCAG.Cohomology.ModuleComparison.rightDerivedCompIso (moduleGlobalSections X) R
    (AlgebraicGeometry.Scheme.Modules.pushforward f ⋙ moduleGlobalSections S)
    (sectionsRestrictionIsoTop f) n).app F

/-- For an affine morphism `f : X ⟶ S` and a quasi-coherent `𝒪_X`-module `F`,
`H^n(X, F) ≅ H^n(S, f_* F)` as modules over `Γ(S, ⊤)`, for every `n`. -/
@[stacks 089W]
def cohomologyIsoPushforward [AlgebraicGeometry.IsAffineHom f]
    (F : X.Modules) [F.IsQuasicoherent] (n : ℕ) :
    (ModuleCat.restrictScalars f.appTop.hom).obj
        (((moduleGlobalSections X).rightDerived n).obj F) ≅
      ((moduleGlobalSections S).rightDerived n).obj
        ((AlgebraicGeometry.Scheme.Modules.pushforward f).obj F) :=
  restrictScalarsRightDerivedIso f F n ≪≫
    rightDerivedCollapseIso (AlgebraicGeometry.Scheme.Modules.pushforward f)
      (moduleGlobalSections S)
      (rightAcyclic_moduleGlobalSections_pushforward_obj f) F
      (rightAcyclic_pushforward_of_isAffineHom f F) n

end Comparison

end DCAG.Cohomology.AffineComparison
