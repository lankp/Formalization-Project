/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Varieties.BirationalForms.Defs

/-!
# Pullback of forms is semilinear
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)
variable [IsIntegral Z] [IsIntegral Z']
variable (d : ℕ)

/-- Pullback of forms is the map induced by the homomorphism of the function fields. -/
theorem pullbackForms_apply [IsDominant g] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    letI : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
    haveI := isScalarTower_functionFieldMap k f g
    ∀ β, pullbackForms k f g d β =
      KaehlerDifferential.mapExteriorPower k Z.functionField Z'.functionField d β :=
  fun _ ↦ rfl

/-- Pullback of forms is semilinear over the homomorphism of the function fields. -/
theorem pullbackForms_smul [IsDominant g] (c : Z.functionField) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    ∀ β, pullbackForms k f g d (c • β) = g.functionFieldMap c • pullbackForms k f g d β := by
  let : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  let : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  let : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  have := isScalarTower_functionFieldMap k f g
  exact fun β ↦
    ((KaehlerDifferential.mapExteriorPower k Z.functionField Z'.functionField d).map_smul c β).trans
      (algebraMap_smul Z'.functionField c _).symm

end AlgebraicGeometry.Scheme
