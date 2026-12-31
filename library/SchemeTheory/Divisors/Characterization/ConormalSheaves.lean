/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RegularIdealSheaf/Characterization/ConormalSheaves.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.CategoryTheory.Limits.EpiMono
public import Mathlib.Topology.Sheaves.LocallySurjective
public import Preliminaries.CommutativeAlgebra.Nakayama
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FiniteTypeLocallySurjective
public import Preliminaries.SheavesOfModules.LocallyFree
public import Preliminaries.SheavesOfModules.Support
public import Preliminaries.SheavesOfModules.SupportedSectionsSheaf
public import Preliminaries.SheavesOnSpaces.Functors.Module.RingedSpace
public import SchemeTheory.Divisors.Basic

/-!
# Generators of an ideal sheaf

Sections that generate an ideal sheaf over an open are sections of it.

## Main results

* `DCAG.AlgebraicGeometry.RegularIdealSheaf.mem_of_isGeneratedByOn`
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory Opposite TopologicalSpace
open DCAG.RingTheory.QuasiRegular
open scoped BigOperators
universe u v

namespace DCAG.AlgebraicGeometry.RegularIdealSheaf

/-- Sections that generate an ideal sheaf over `U` are sections of it over `U`. -/
theorem mem_of_isGeneratedByOn (X : RingedSpace.{u})
    (J : (DCAG.RingedSpace.structureSheafModule X).Submodule) (U : Opens X) {r : ℕ}
    (f : Fin r → X.presheaf.obj (op U)) (h : IsGeneratedByOn X J U f) (i : Fin r) :
    f i ∈ J.obj (op U) := by
  rw [h U le_rfl]
  exact mem_generatedIdealOn X U f i

end DCAG.AlgebraicGeometry.RegularIdealSheaf

end
