/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.Algebra.Category.Grp.Zero
public import Mathlib.Algebra.Homology.DerivedCategory.Ext.EnoughInjectives
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.Functor
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.ColimCoyoneda
public import Mathlib.CategoryTheory.Generator.Preadditive
public import Mathlib.CategoryTheory.Preadditive.Injective.InjectiveObject
public import Mathlib.CategoryTheory.Preadditive.Injective.LiftingProperties
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.HomologicalAlgebra.Homology.InverseLimit
public import Preliminaries.Injectives.KInjective.Enlargement
public import Mathlib.Algebra.Homology.DerivedCategory.Basic
public import Preliminaries.Injectives.KInjective.FunctorialResolution

/-!
# Representatives by complexes of injective objects

In a Grothendieck abelian category every complex, bounded or not, is quasi-isomorphic to a complex
of injective objects.

## Main results

* `DerivedCategory.exists_injective_iso_Q_obj`: every object of the derived category of a
  Grothendieck abelian category is represented by a complex of injective objects.

## Tags

derived category, injective object, K-injective complex
-/

public section

universe w v u

open CategoryTheory

namespace DerivedCategory

variable {A : Type u} [Category.{v} A] [Abelian A] [IsGrothendieckAbelian.{v} A]
  [HasDerivedCategory.{w} A]

/-- Every object of `D(A)` is represented by a complex of injective objects. -/
theorem exists_injective_iso_Q_obj (E : DerivedCategory A) :
    ∃ I : CochainComplex A ℤ, (∀ i, Injective (I.X i)) ∧ Nonempty (Q.obj I ≅ E) := by
  let K := Q.objPreimage E
  let r := (DCAG.Injectives.kInjectiveResolutionInclusion A).app K
  have : IsIso (Q.map r) := (isIso_Q_map_iff_quasiIso _ r).2 inferInstance
  exact ⟨(DCAG.Injectives.kInjectiveResolutionFunctor A).obj K,
    fun _ ↦ inferInstance, ⟨(asIso (Q.map r)).symm ≪≫ Q.objObjPreimageIso E⟩⟩

end DerivedCategory
