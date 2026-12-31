/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.Varieties.FunctionFieldEquivalence.Basic
public import SchemeTheory.MorphismsOfSchemes.FibreDimensionBaseChange.Composite
public import SchemeTheory.MoreOnFlatness.Etale.FlatFiniteTypeModules
public import Preliminaries.CommutativeAlgebra.NoetherNormalization.Basic
public import Preliminaries.CommutativeAlgebra.Nagata.Examples
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Witnesses
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityInvertibleKernel
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.TrivialDualityBundleConjugation
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DerivedStalkModel
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinMorphisms.LocalInvertibility
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.GorensteinSchemes.PullbackIsoInvertible
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekChartConsequences

/-!
# Gorenstein morphisms of schemes and invertibility of `f^!𝒪_Y`

A flat morphism of schemes, separated and of finite type over a Noetherian scheme, is Gorenstein if
and only if its relative dualizing complex is invertible.

## Main results

* `DCAG.Duality.isInvertible_iff_forall_exists_isInvertible_restrictFunctor`: invertibility in
  the derived category of a scheme is local for the Zariski topology.
* `DCAG.Duality.isInvertible_relativeDualizingComplexObj_iff`: a flat morphism `f : X ⟶ Y` of
  schemes separated and of finite type over a Noetherian scheme is Gorenstein if and only if
  `f^!𝒪_Y` is invertible.

## References

* [Stacks Project, Tag 0C08](https://stacks.math.columbia.edu/tag/0C08)
* [Stacks Project, Tag 0FPY](https://stacks.math.columbia.edu/tag/0FPY)
-/

public section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.Duality

/-- An object of `D(𝒪_X)` is invertible if and only if every point of `X` has an open
neighbourhood on which it is invertible ([Stacks, Tag 0FPY]). -/
theorem isInvertible_iff_forall_exists_isInvertible_restrictFunctor {X : Scheme.{u}}
    (E : DerivedCategory X.Modules) :
    (letI := Scheme.Modules.derivedMonoidal X; MonoidalCategory.IsInvertible E) ↔
      ∀ x : X, ∃ W : X.Opens, x ∈ W ∧
        letI := Scheme.Modules.derivedMonoidal W.toScheme
        MonoidalCategory.IsInvertible
          ((Scheme.Modules.restrictFunctor W.ι).mapDerivedCategory.obj E) :=
  have : IsIso (⊤ : X.Opens).ι := inferInstanceAs (IsIso X.topIso.hom)
  let (Z : Scheme.{u}) : HasDerivedCategory.{u} (_root_.SheafOfModules.{u}
      (DCAG.SheafOfModules.PullbackIsoTensor.modRingSheaf Z)) :=
    Scheme.Modules.hasDerivedCategory Z
  ⟨fun h _ ↦ ⟨⊤, trivial,
      DCAG.SheafOfModules.PullbackIsoTensor.isInvertible_restrictFunctor (⊤ : X.Opens).ι E h⟩,
    isInvertible_of_forall_exists_isInvertible_restrictFunctor E⟩

/-- Let `S` be Noetherian and `f : X ⟶ Y` a flat morphism of schemes separated and of finite type
over `S`.  Then `f` is Gorenstein if and only if `f^!𝒪_Y` is invertible
([Stacks, Tags 0C08 and 0FPY]). -/
theorem isInvertible_relativeDualizingComplexObj_iff {S : Scheme.{u}}
    [AlgebraicGeometry.IsNoetherian S] {X Y : AlgebraicGeometry.FTS S} (f : X ⟶ Y)
    (j : AlgebraicGeometry.CompactificationOf (Over.mk f.left)) [Flat f.left] :
    (letI := Scheme.Modules.derivedMonoidal X.left;
      MonoidalCategory.IsInvertible (relativeDualizingComplexObj f j)) ↔
      ∀ x : X.left, f.left.IsGorensteinAt (isLocallyNoetherian_fiber_left f) x :=
  (isInvertible_iff_forall_exists_isInvertible_restrictFunctor _).trans
    (forall_congr' fun x ↦ ((isGorensteinAt_iff_exists_isInvertible_upperShriek f j).1 x).symm)

end DCAG.Duality
