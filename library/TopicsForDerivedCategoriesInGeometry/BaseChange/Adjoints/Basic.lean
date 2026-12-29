/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import TopicsForDerivedCategoriesInGeometry.BaseChange.Adjoints.Defs
public import TopicsForDerivedCategoriesInGeometry.FourierMukaiTheory.IntegralTransform.Characterizations

/-!
# Characterizing lemmas for the integral transform on `D_qc`

Lemmas on the definitions of
`library/TopicsForDerivedCategoriesInGeometry/BaseChange/Adjoints/Defs.lean`: the transform as a
composite of three functors.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry AlgebraicGeometry.Space

namespace DCAG.BaseChange

open DCAG.AlgebraicSpace

open DCAG.Duality

universe u

attribute [local instance 10000] HasDerivedCategory.standard
attribute [local instance 5000] SheafOfModules.instAbelian

variable {B : BigFppfSite.{u}} {S : Scheme.{u}} {hS : B.Contains S}

section Transform

variable {Z Y₁ Y₂ : AlgebraicSpaces B S hS} (p₁ : Z ⟶ Y₁) (p₂ : Z ⟶ Y₂)

/-- The transform on `D_qc` is the composite of `Lp₁^*`, `- ⊗^L K` and `Rp₂_*`. -/
theorem transform_eq (hp₂qc : IsQuasiCompact B S hS p₂.hom) (hp₂qs : IsQuasiSeparated B S hS p₂.hom)
    (K : (Dqc Z).FullSubcategory) : transform p₁ p₂ hp₂qc hp₂qs K =
      pullQc p₁ ⋙ tensorQcRight K ⋙ pushQc p₂ hp₂qc hp₂qs :=
  rfl

/-- The transform on `D_qc` has the values of the functor of the span on `D(𝒪)`. -/
theorem transform_obj_obj (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom) (K : (Dqc Z).FullSubcategory)
    (E : (Dqc Y₁).FullSubcategory) : ((transform p₁ p₂ hp₂qc hp₂qs K).obj E).obj =
      (IntegralTransform.spanTransform p₁ p₂ K.obj).obj E.obj :=
  rfl

/-- The transform on `D_qc` is the restriction of the functor of the span on `D(𝒪)`: the isomorphism
is the identity at each object. -/
def transformCompιIso (hp₂qc : IsQuasiCompact B S hS p₂.hom)
    (hp₂qs : IsQuasiSeparated B S hS p₂.hom) (K : (Dqc Z).FullSubcategory) :
    transform p₁ p₂ hp₂qc hp₂qs K ⋙ (Dqc Y₂).ι ≅
      (Dqc Y₁).ι ⋙ IntegralTransform.spanTransform p₁ p₂ K.obj :=
  Iso.refl _

end Transform

end DCAG.BaseChange
