/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FlatBaseChangeCohomology/Derived/FlatBaseChange.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.CategoryTheory.Subterminal
public import Preliminaries.CohomologyOnSites.HypercohomologyEdge.EdgeMorphismOnARingedSite
public import Preliminaries.DerivedCategories.DerivedCategory.SerreSubcategory
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Convergence
public import Preliminaries.HomologicalAlgebra.DoubleComplex.Pages
public import Preliminaries.SitesAndSheaves.Localization.LowerShriekCoproductSheaf
public import SchemeTheory.CohomologyOfSchemes.AffineCohomologyVanishing.AffineBase
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChangeCohomology.Derived.Induction

/-!
# Flat base change for higher direct images

Let `f : X ⟶ S` be quasi-compact and quasi-separated and `g : S' ⟶ S` flat, with projections `f'`
and `g'` of `X' = X ×_S S'`.  Then `g^* Rⁱ f_* ℱ ≅ Rⁱ f'_* (g')^* ℱ` for all quasi-coherent `ℱ` and
all `i`.

## Main definitions

* `higherBaseChangeMap`, `higherBaseChangeIso`: the morphism and the isomorphism.

## Main results

* `isIso_higherBaseChangeMap`: **flat base change**.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 02KH, 02N7
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace AlgebraicGeometry
  RingedSpaceModuleAdjunction

universe u

namespace DCAG.AlgebraicGeometry.FlatBaseChangeDerived

attribute [local instance] HasDerivedCategory.standard

variable {X X' S S' : Scheme.{u}} {f : X ⟶ S} {f' : X' ⟶ S'} {g : S' ⟶ S} {g' : X' ⟶ X}

/-- In a cartesian square with flat `g`, the base change `g'` of `g` is flat. -/
private theorem flat_snd_of_isPullback (H : IsPullback g' f' f g) [Flat g] : Flat g' :=
  MorphismProperty.of_isPullback H.flip inferInstance

/-- The inverse image of modules is right exact. -/
theorem preservesFiniteColimits_modulePullback' {A B : Scheme.{u}} (h : A ⟶ B) :
    PreservesFiniteColimits (modulePullback h.toLRSHom.toShHom) :=
  preservesFiniteColimits_modulePullback _

/-- The base change morphism `g^* Rⁱ f_* ℱ ⟶ Rⁱ f'_* (g')^* ℱ` of a cartesian square with `g` flat.
-/
def higherBaseChangeMap (H : IsPullback g' f' f g) [Flat g]
    (F : _root_.SheafOfModules.{u} (structureSheafRing X.toRingedSpace)) (i : ℤ) :
    (modulePullback g.toLRSHom.toShHom).obj
        (((modulePushforward f.toLRSHom.toShHom).rightDerivedPlus i).obj F) ⟶
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedPlus i).obj
        ((modulePullback g'.toLRSHom.toShHom).obj F) :=
  have : Flat g' := MorphismProperty.of_isPullback H.flip inferInstance
  have := preservesFiniteLimits_pullback g
  have := preservesFiniteColimits_modulePullback' g
  (DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso
      (modulePullback g.toLRSHom.toShHom) i).inv.app
      ((modulePushforward f.toLRSHom.toShHom).rightDerivedFunctorPlus.obj
        ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
    (DerivedCategory.Plus.homologyFunctor _ i).map
      ((schemeBaseChange f f' g g' H.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F)) ≫
    (DerivedCategory.Plus.homologyFunctor _ i).map
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedFunctorPlus.map
        (pullbackSingleIso g' F).hom)

/-- **Flat base change.**  Let `f` be quasi-compact and quasi-separated and `g` flat.  Then
`g^* Rⁱ f_* ℱ ⟶ Rⁱ f'_* (g')^* ℱ` is an isomorphism for quasi-coherent `ℱ`. -/
@[stacks 02KH "part (1), in each degree i"]
theorem isIso_higherBaseChangeMap (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (i : ℤ) :
    IsIso (higherBaseChangeMap H F i) := by
  have := flat_snd_of_isPullback H
  have := preservesFiniteLimits_pullback g
  have := preservesFiniteColimits_modulePullback' g
  have h₂ : IsIso ((DerivedCategory.Plus.homologyFunctor _ i).map
      ((schemeBaseChange f f' g g' H.w).app ((DerivedCategory.Plus.singleFunctor _ 0).obj F))) :=
    have := baseChangeIsIso f g f' g' H F
    inferInstance
  exact IsIso.comp_isIso'
    (((DCAG.DerivedFunctor.exactRightDerivedPlusHomologyIso
      (modulePullback g.toLRSHom.toShHom) i).app _).isIso_inv)
    (IsIso.comp_isIso' h₂ ((DerivedCategory.Plus.homologyFunctor _ i).mapIso
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedFunctorPlus.mapIso
        (pullbackSingleIso g' F))).isIso_hom)

/-- The isomorphism `g^* Rⁱ f_* ℱ ≅ Rⁱ f'_* (g')^* ℱ`. -/
def higherBaseChangeIso (H : IsPullback g' f' f g) [Flat g] [QuasiCompact f]
    [QuasiSeparated f] (F : X.Modules) [F.IsQuasicoherent] (i : ℤ) :
    (modulePullback g.toLRSHom.toShHom).obj
        (((modulePushforward f.toLRSHom.toShHom).rightDerivedPlus i).obj F) ≅
      ((modulePushforward f'.toLRSHom.toShHom).rightDerivedPlus i).obj
        ((modulePullback g'.toLRSHom.toShHom).obj F) :=
  have := isIso_higherBaseChangeMap H F i
  asIso (higherBaseChangeMap H F i)

end DCAG.AlgebraicGeometry.FlatBaseChangeDerived
