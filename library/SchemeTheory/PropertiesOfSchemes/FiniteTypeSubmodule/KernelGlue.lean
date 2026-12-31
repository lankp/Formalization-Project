/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FiniteTypeSubmodule/KernelGlue.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs, and revised to its conventions.
-/
module

public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjectAffine
public import SchemeTheory.PropertiesOfSchemes.QuasicoherentLocal
public import SchemeTheory.PropertiesOfSchemes.InvertibleClasses.Basic
public import SchemeTheory.PropertiesOfSchemes.FiniteTypeSubmodule.Affine
public import SchemeTheory.Divisors.ZeroSchemeRegular
public import SchemeTheory.Divisors.ZeroSchemeExactSequence
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import Preliminaries.SheavesOfModules.ClosedPushforward.Basic
public import Preliminaries.ModulesOnSites.Sheaf.PushforwardRightExact
public import Preliminaries.CohomologyOfSheaves.RestrictExact
public import Mathlib.CategoryTheory.Limits.SmallComplete
public import Preliminaries.Topology.OpensMapFinal
public import SchemeTheory.CohomologyOfSchemes.FlatBaseChange.Sections
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import SchemeTheory.Schemes.FunctorialityQuasiCoherent.BasicOpen

/-!
# Sections of a zero module

## Main results

* `DCAG.AlgebraicGeometry.FiniteTypeSubmodule.subsingleton_sections_of_isZero`: a zero module has
  zero sections.
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.FiniteTypeSubmodule

/-- The sections of a zero module over an open are zero. -/
theorem subsingleton_sections_of_isZero {X : Scheme.{u}} {M : X.Modules} (h : IsZero M)
    (U : X.Opens) : Subsingleton Γ(M, U) := by
  have hid : Scheme.Modules.Hom.app (𝟙 M) U = Scheme.Modules.Hom.app (0 : M ⟶ M) U :=
    congrArg (fun φ : M ⟶ M ↦ Scheme.Modules.Hom.app φ U) (h.eq_zero_of_tgt (𝟙 M))
  have hzero : ∀ z : Γ(M, U), z = 0 := by
    intro z
    simpa using congrArg (fun k : Γ(M, U) ⟶ Γ(M, U) ↦ k.hom z) hid
  exact ⟨fun x y ↦ by rw [hzero x, hzero y]⟩

end DCAG.AlgebraicGeometry.FiniteTypeSubmodule
