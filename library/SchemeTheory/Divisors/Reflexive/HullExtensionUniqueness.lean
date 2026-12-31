/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Divisors/Reflexive/HullExtensionUniqueness.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.Divisors.Meromorphic.AffineSections
public import Mathlib.AlgebraicGeometry.Stalk
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Submodule
public import Preliminaries.HomologicalAlgebra.Abelian.Basic
public import SchemeTheory.Divisors.Meromorphic.TorsionSections
public import SchemeTheory.Divisors.Reflexive.Basic

/-!
# Sections of a torsion-free module on an integral scheme

Let `X` be an integral scheme with generic point `η`. A section of a torsion-free quasi-coherent
`𝒪_X`-module over an open that contains `η` is determined by its germ at `η`.

## Main results

* `AlgebraicGeometry.injective_generic_germ_of_isTorsionFree`: a section of a torsion-free
  quasi-coherent module on an integral scheme is determined by its germ at the generic point
-/

@[expose] public section

open CategoryTheory Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.ReflexiveModules

universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-- A section of a torsion-free quasi-coherent module on an integral scheme is determined by
its germ at the generic point. -/
theorem injective_generic_germ_of_isTorsionFree [IsIntegral X]
    (F : X.Modules) [F.IsQuasicoherent] (hF : IsTorsionFree F) {U : X.Opens}
    (hη : genericPoint X ∈ U) :
    Function.Injective (F.presheaf.germ U (genericPoint X) hη) := by
  have : Nonempty U := ⟨⟨genericPoint X, hη⟩⟩
  intro a b hab
  apply sub_eq_zero.mp
  refine hF U _ ((torsion_section_tfae X F U (a - b)).out 3 2 |>.mp ?_)
  simpa only [map_sub, sub_eq_zero] using hab

end AlgebraicGeometry

end
