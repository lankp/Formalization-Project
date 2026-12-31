/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import SchemeTheory.Schemes.Modules.GenericSheaf.Subsheaf.Defs
public import SchemeTheory.Varieties.RegularForms

/-!
# Canonical forms on a normal variety

## Main definitions

* `AlgebraicGeometry.Scheme.canonicalForms`: this sheaf.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

/-- The sheaf of canonical forms of degree `d` of an integral scheme `Z` over a field `k`: the
subsheaf of the constant sheaf `Ω^d_{k(Z)/k}` whose sections over a nonempty open subset `U` are the
elements that lie in the image of `Ω^d_{𝒪_{Z,z}/k}` for every point `z` of codimension one of
`U`. -/
noncomputable def canonicalForms (k : Type u) [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k))
    [IsIntegral Z] (d : ℕ) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    SheafOfModules.Submodule (genericSheaf Z (⋀[Z.functionField]^d Ω[Z.functionField⁄k])) :=
  letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  stalkwiseSubmodule {z | Order.coheight z = 1}
    (fun z ↦
      letI := algebraStalkOfField k f z
      haveI := isScalarTower_algebraStalkOfField k f z
      (KaehlerDifferential.integralForms k (Z.presheaf.stalk z) Z.functionField d).toAddSubgroup)
    fun z r v hv ↦ by
      let := algebraStalkOfField k f z
      have := isScalarTower_algebraStalkOfField k f z
      rw [algebraMap_smul]
      exact Submodule.smul_mem _ r hv

end AlgebraicGeometry.Scheme
