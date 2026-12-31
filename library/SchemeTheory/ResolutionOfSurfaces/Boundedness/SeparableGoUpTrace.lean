/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import Mathlib
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Preliminaries.DerivedCategories.DerivedCategory.ExactFunctorBoundedBelow
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Preliminaries.DerivedCategories.Shift.ComputesShift
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Preliminaries.Topology.Dimension.CatenaryOfDimensionFunction
public import SchemeTheory.ChowHomologyAndChernClasses.Modules.StalkBasis
public import SchemeTheory.Divisors.AssociatedPoints
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.Schemes.Points.ModuleStalkSpecialization

/-!
# Generic points and dominant morphisms

Let `π : Y ⟶ X` be a dominant morphism of integral schemes.

## Main results

* `AlgebraicGeometry.SeparableGoUp.map_genericPoint`: the morphism `π` maps the generic point to the
  generic point.
* `AlgebraicGeometry.SeparableGoUp.dominantFunctionFieldMap_germ`: the map of function fields sends
  the germ of a section to the germ of its pullback.

## References

* [Stacks Project, Tag 0AXL](https://stacks.math.columbia.edu/tag/0AXL)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.SeparableGoUp

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

/-- A dominant morphism of integral schemes maps the generic point to the generic point. -/
theorem map_genericPoint [IsIntegral X] [IsIntegral Y] [IsDominant π] :
    π (genericPoint Y) = genericPoint X :=
  ((tfae_isDominant_of_isIntegral π).out 1 2).mp ‹IsDominant π›

/-- The inverse image of an open set that contains the generic point contains the generic point. -/
theorem genericPoint_mem_preimage [IsIntegral X] [IsIntegral Y] [IsDominant π] (U : X.Opens)
    (hU : genericPoint X ∈ U) : genericPoint Y ∈ π ⁻¹ᵁ U := by
  change π (genericPoint Y) ∈ U
  rwa [map_genericPoint π]

/-- The map of function fields sends the germ of a section to the germ of its pullback. -/
theorem dominantFunctionFieldMap_germ [IsIntegral X] [IsIntegral Y] [IsDominant π]
    (U : X.Opens) (hU : genericPoint X ∈ U) (s : Γ(X, U)) :
    dominantFunctionFieldMap π (X.presheaf.germ U (genericPoint X) hU s) =
      Y.presheaf.germ (π ⁻¹ᵁ U) (genericPoint Y) (genericPoint_mem_preimage π U hU)
        (π.app U s) := by
  have : Nonempty U := ⟨⟨_, hU⟩⟩
  have : Nonempty (π ⁻¹ᵁ U) := ⟨⟨_, genericPoint_mem_preimage π U hU⟩⟩
  have h := dominantFunctionFieldMap_germToFunctionField_of_mem π (genericPoint Y) U
    (genericPoint_mem_preimage π U hU) (π ⁻¹ᵁ U) (genericPoint_mem_preimage π U hU) le_rfl s
  rwa [Scheme.Hom.appLE_eq_app] at h

end AlgebraicGeometry.SeparableGoUp
