/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GenericPointSheaf/Sections.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import SchemeTheory.Divisors.GenericPointDecomposition.Defs
public import SchemeTheory.Divisors.GenericPointGluing.GenericPoints

/-!
# Sections of the module at a generic point

## Main results

* `DCAG.AlgebraicGeometry.GenericPointSheaf.subsingleton_genericPointStalkModule_sections`: over an
  open without `η` the module of the generic point `η` has no nonzero section.

## Main definitions

* `DCAG.AlgebraicGeometry.GenericPointSheaf.genericPointStalkModuleSectionsIso`: over an open that
  contains `η` its sections are `𝒪_{X, η}`.
-/

@[expose] public section

open CategoryTheory TopologicalSpace
open AlgebraicGeometry
open scoped AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.GenericPointSheaf

open DCAG.AlgebraicGeometry.GenericPointDecomposition
open DCAG.AlgebraicGeometry.GenericPointGluing

variable {X : Scheme.{u}}

/-- The generic-point contribution has no sections over an open set missing the generic
point. -/
theorem subsingleton_genericPointStalkModule_sections {η : genericPoints X} {U : X.Opens}
    (h : (η : X) ∉ U) : Subsingleton Γ(genericPointStalkModule X η, U) := by
  have he : (X.fromSpecStalk η.1) ⁻¹ᵁ U = ⊥ := fromSpecStalk_preimage_eq_bot η.2 h
  have hsub : Subsingleton
      (Γ(Spec (X.presheaf.stalk η.1), (X.fromSpecStalk η.1) ⁻¹ᵁ U) : Type u) := by
    rw [he]; infer_instance
  exact hsub

/-- Over an open set containing the generic point `η`, the generic-point contribution has the
local ring `𝒪_{X, η}` as its sections. -/
noncomputable def genericPointStalkModuleSectionsIso {η : genericPoints X} {U : X.Opens}
    (hU : (η : X) ∈ U) :
    (Spec (X.presheaf.stalk η.1)).presheaf.obj
        (Opposite.op ((X.fromSpecStalk η.1) ⁻¹ᵁ U)) ≅ X.presheaf.stalk η.1 :=
  eqToIso (congrArg
      (fun V : (Spec (X.presheaf.stalk η.1)).Opens ↦
        (Spec (X.presheaf.stalk η.1)).presheaf.obj (Opposite.op V))
      (fromSpecStalk_preimage_eq_top η.2 hU)) ≪≫
    Scheme.ΓSpecIso (X.presheaf.stalk η.1)

end DCAG.AlgebraicGeometry.GenericPointSheaf
