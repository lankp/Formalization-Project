/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.PropertiesOfSchemes.CohenMacaulay
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.BirationalForms.Basic
public import SchemeTheory.Varieties.CanonicalForms.Defs

/-!
# The pushforward of the canonical forms and pseudo-rational singularities

## Main definitions

* `AlgebraicGeometry.Scheme.pushforwardCanonicalForms`: the pushforward of the canonical forms.
* `AlgebraicGeometry.Scheme.HasPseudoRationalSingularities`: `Z` is Cohen–Macaulay, and the
  canonical forms of `Z` are the pushforward of those of `Z'` for every proper birational `Z' ⟶ Z`
  with `Z'` normal.
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace Opposite
open scoped KaehlerDifferential

namespace AlgebraicGeometry.Scheme

variable (k : Type u) [Field k] {Z Z' : Scheme.{u}} (f : Z ⟶ Spec (.of k)) (g : Z' ⟶ Z)
variable [IsIntegral Z] [IsIntegral Z']
variable (d : ℕ)

/-- The pushforward along a dominant morphism `g : Z' ⟶ Z` of the canonical forms of `Z'`: the
subsheaf of the constant sheaf `Ω^d_{k(Z)/k}` on `Z` whose sections over a nonempty open subset `U`
are the elements whose pullback is a canonical form over `g⁻¹(U)`
(`genericSection_mem_pushforwardCanonicalForms_iff`). -/
noncomputable def pushforwardCanonicalForms [IsDominant g] :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    SheafOfModules.Submodule (genericSheaf Z (⋀[Z.functionField]^d Ω[Z.functionField⁄k])) :=
  letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
  letI : Algebra k Z'.functionField := algebraStalkOfField k (g ≫ f) (genericPoint Z')
  stalkwiseSubmodule Set.univ
    (fun z ↦ ⨅ y : {y : Z' // g y = z ∧ Order.coheight y = 1},
      letI := algebraStalkOfField k (g ≫ f) y.1
      haveI := isScalarTower_algebraStalkOfField k (g ≫ f) y.1
      (KaehlerDifferential.integralForms k (Z'.presheaf.stalk y.1)
        Z'.functionField d).toAddSubgroup.comap (pullbackForms k f g d))
    fun z r β hβ ↦ by
      rw [AddSubgroup.mem_iInf] at hβ ⊢
      rintro ⟨y, rfl, hy⟩
      let := algebraStalkOfField k (g ≫ f) y
      have := isScalarTower_algebraStalkOfField k (g ≫ f) y
      rw [AddSubgroup.mem_comap, pullbackForms_smul, functionFieldMap_algebraMap, algebraMap_smul]
      exact Submodule.smul_mem _ _ (hβ ⟨y, rfl, hy⟩)

omit [IsIntegral Z'] in
/-- **Definition 4.8** (`def:pseudo-rational`).

Source statement: "We say that $Z$ has pseudo-rational singularities if $Z$ is Cohen–Macaulay and
$g_* \omega_{Z'} = \omega_Z$ as subsheaves of the constant sheaf $\Omega^d_{k(Z)/k}$ on $Z$ for
every proper birational morphism $g\colon Z' \to Z$ over $k$ from a normal variety $Z'$ over $k$."

Here `d` is the dimension of `Z`.  A scheme that is proper over a variety is of finite type and
separated over `k`, so `Z'` is a variety when it is integral. -/
@[paper Lan26n "def:pseudo-rational"]
structure HasPseudoRationalSingularities : Prop where
  /-- The scheme is Cohen–Macaulay. -/
  isCohenMacaulay : IsCohenMacaulay Z
  /-- The canonical forms are the pushforward of those of every normal modification. -/
  pushforwardCanonicalForms_eq (Y : Scheme.{u}) (g : Y ⟶ Z) [IsIntegral Y] [IsNormal Y] [IsProper g]
    [IsDominant g] (hg : IsBirational g) :
    pushforwardCanonicalForms k f g d = canonicalForms k f d

end AlgebraicGeometry.Scheme
