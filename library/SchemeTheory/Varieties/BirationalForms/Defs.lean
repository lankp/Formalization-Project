/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Preliminaries.CommutativeAlgebra.DeRham.PolynomialHomotopy
public import SchemeTheory.Varieties.BirationalForms.FunctionField

/-!
# Pullback of forms on the function fields

## Main definitions

* `AlgebraicGeometry.Scheme.pullbackForms`: pullback of forms on the function fields.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)
variable [IsIntegral Z] [IsIntegral Z']
variable (d : ℕ)

/-- Pullback of differential forms along a dominant morphism `g : Z' ⟶ Z` of integral schemes over
`k`, on the function fields. -/
noncomputable def pullbackForms [IsDominant g] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
    ⋀[Z.functionField]^d Ω[Z.functionField⁄k] →+ ⋀[Z'.functionField]^d Ω[Z'.functionField⁄k] :=
  letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  letI : Algebra Z.functionField Z'.functionField := g.functionFieldMap.hom.toAlgebra
  haveI := isScalarTower_functionFieldMap k f g
  (KaehlerDifferential.mapExteriorPower k Z.functionField Z'.functionField d).toAddMonoidHom

end AlgebraicGeometry.Scheme
