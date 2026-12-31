/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.RegularForms

import SchemeTheory.AlgebraicCurves.LinearSystemScheme.CurveFacts
import SchemeTheory.PropertiesOfSchemes.FunctionField.SectionsIntersectionStalks
import SchemeTheory.PropertiesOfSchemes.NormalCodimensionOne
import SchemeTheory.Varieties.Geometrically.ProperGlobalSections

/-!
# Rational functions on a normal proper variety which are regular in codimension one

## Main results

* `AlgebraicGeometry.Scheme.exists_algebraMap_eq_of_forall_coheight_eq_one`: on a normal proper
  variety over an algebraically closed field `k`, a rational function which lies in the local ring
  at every point of codimension one is an element of `k`.

## References

* [Stacks] Stacks Project, Tags 031T and 04L2
-/

@[expose] public section

universe u

open CategoryTheory TopologicalSpace AlgebraicGeometry

namespace AlgebraicGeometry.Scheme

/-- On a normal proper variety over an algebraically closed field `k`, a rational function which
lies in the local ring at every point of codimension one is an element of `k`. -/
theorem exists_algebraMap_eq_of_forall_coheight_eq_one {k : Type u} [Field k] [IsAlgClosed k]
    {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsIntegral Z] [IsNormal Z] [IsProper f]
    (c : Z.functionField)
    (hc : ∀ z : Z, Order.coheight z = 1 →
      c ∈ (algebraMap (Z.presheaf.stalk z) Z.functionField).range) :
    letI : Algebra k Z.functionField := algebraStalkOfField k f (genericPoint Z)
    ∃ a : k, algebraMap k Z.functionField a = c := by
  have : IsLocallyNoetherian Z := LocallyOfFiniteType.isLocallyNoetherian f
  have : IsVariety k f := {}
  have := DCAG.LinearSystemScheme.geometricallyIntegral k f
  have := isIso_globalSections_of_geometricallyIntegral k f
  have : Nonempty (⊤ : Z.Opens) := ⟨⟨genericPoint Z, trivial⟩⟩
  obtain ⟨s, hs⟩ := exists_germToFunctionField_eq_of_forall_mem_range Z ⊤ c fun z ↦
    mem_range_algebraMap_stalk_of_forall_coheight_eq_one z.1 fun y hy _ ↦ hc y hy
  obtain ⟨a, ha⟩ := (ConcreteCategory.bijective_of_isIso
    ((ΓSpecIso (.of k)).inv ≫ f.appTop)).2 s
  exact ⟨a, (congrArg (Z.presheaf.germ ⊤ (genericPoint Z) trivial) ha).trans hs⟩

end AlgebraicGeometry.Scheme
