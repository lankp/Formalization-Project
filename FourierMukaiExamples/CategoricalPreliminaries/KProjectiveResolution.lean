/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import FourierMukai.ForMathlib.Algebra.Homology.DerivedCategory.KProjectiveCoproducts
public import Mathlib.CategoryTheory.Abelian.Projective.Ext
public import Mathlib.CategoryTheory.Abelian.Projective.Resolution

/-!
# Example: projective resolutions are K-projective resolutions

A projective resolution of an object `X` of an abelian category, as a cochain complex in degrees at
most zero, is a K-projective resolution of `X` in the derived category.  So in a category with
enough projectives every object, in degree zero, has a K-projective resolution, and
`DerivedCategory.KProjectiveResolution` is not vacuous.

## Main definitions

* `FourierMukai.Examples.kProjectiveResolutionOfProjectiveResolution`: the K-projective resolution
  given by a projective resolution.

## Main results

* `FourierMukai.Examples.nonempty_kProjectiveResolution_singleFunctor`: existence with enough
  projectives.
-/

@[expose] public section

open CategoryTheory

universe w v u

namespace FourierMukai.Examples

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]

/-- A projective resolution of `X` is a K-projective resolution of `X`, placed in degree zero of the
derived category. -/
noncomputable def kProjectiveResolutionOfProjectiveResolution {X : C} (R : ProjectiveResolution X) :
    DerivedCategory.KProjectiveResolution ((DerivedCategory.singleFunctor C 0).obj X) where
  complex := R.cochainComplex
  isKProjective := inferInstance
  iso := asIso (DerivedCategory.Q.map R.π') ≪≫
    ((DerivedCategory.singleFunctorIsoCompQ C 0).app X).symm

/-- In an abelian category with enough projectives every object, placed in degree zero of the
derived category, has a K-projective resolution. -/
theorem nonempty_kProjectiveResolution_singleFunctor [EnoughProjectives C] (X : C) :
    Nonempty (DerivedCategory.KProjectiveResolution
      ((DerivedCategory.singleFunctor C 0).obj X)) :=
  ⟨kProjectiveResolutionOfProjectiveResolution (ProjectiveResolution.of X)⟩

end FourierMukai.Examples
