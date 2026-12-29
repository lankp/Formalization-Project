/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ResolutionOfSurfaces/Boundedness/SeparableGoUpTrace.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.LinearAlgebra.Dimension.Localization
public import Mathlib.RingTheory.Trace.Basic
public import Mathlib.AlgebraicGeometry.FunctionField
public import SchemeTheory.ChowHomologyAndChernClasses.MeromorphicOrder.Stalk
public import Mathlib.Algebra.Module.LocalizedModule.Basic
public import Mathlib.Algebra.Regular.SMul
public import SchemeTheory.Divisors.AssociatedPoints.AffineLocalization
public import SchemeTheory.PropertiesOfSchemes.FunctionField.SectionsIntersectionStalks
public import SchemeTheory.MorphismsOfSchemes.Dominant.FunctionFieldMap
public import SchemeTheory.PropertiesOfSchemes.Normal
public import Preliminaries.ModulesOnSites.Sheaf.GlobalSectionSmul
public import Preliminaries.DerivedCategories.DerivedHomologyLinear
public import Mathlib.CategoryTheory.Abelian.GrothendieckCategory.EnoughInjectives
public import Mathlib.CategoryTheory.Abelian.RightDerived
public import Mathlib.AlgebraicGeometry.Morphisms.Proper
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.MorphismsOfSchemes.AlgebraicGeometry.Morphisms.Birational.Basic
public import Mathlib.RingTheory.Length
public import Mathlib.RingTheory.SimpleModule.Basic
public import Preliminaries.MoreOnAlgebra.DerivedIndexing.Basic
public import Mathlib.Algebra.Order.Floor.Extended
public import Mathlib.Algebra.Order.Interval.Basic
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.SpecialFunctions.Bernstein
public import Mathlib.Analysis.SpecialFunctions.Gamma.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Triangle.Removal
public import Mathlib.Data.NNRat.Floor
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Geometry.Euclidean.Altitude
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.Height.Projectivization
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.SelbergSieve
public import Mathlib.Order.CompletePartialOrder
public import Mathlib.RingTheory.Radical.NatInt
public import Mathlib.Tactic.Echelon.Zsqrtd
public import Mathlib.Tactic.NormNum.Irrational
public import Mathlib.Tactic.NormNum.IsCoprime
public import Mathlib.Tactic.NormNum.IsSquare
public import Mathlib.Tactic.NormNum.LegendreSymbol
public import Mathlib.Tactic.NormNum.ModEq
public import Mathlib.Tactic.NormNum.NatFib
public import Mathlib.Tactic.NormNum.NatLog
public import Mathlib.Tactic.NormNum.NatSqrt
public import Mathlib.Tactic.NormNum.Ordinal
public import Mathlib.Tactic.NormNum.Parity
public import Mathlib.Tactic.NormNum.Prime
public import Mathlib.Tactic.NormNum.RealSqrt
public import Mathlib.Topology.Sheaves.Init
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.PicardGroup
public import Mathlib.RingTheory.RegularLocalRing.Defs
public import Mathlib.RingTheory.SimpleRing.Principal
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The trace of a finite morphism onto a normal integral scheme

Let `π : Y ⟶ X` be a finite surjective morphism of integral schemes with `X` normal, and write
`K` and `L` for the function fields of `X` and `Y`. Then `L / K` is a finite extension, and the
field trace `Trace_{L/K}` carries sections of `π_* 𝒪_Y` to sections of `𝒪_X`: a section `s` of
`𝒪_Y` over `π⁻¹ U` is integral over every local ring `𝒪_{X, x}` with `x ∈ U`, hence so is its
trace, which therefore lies in each `𝒪_{X, x}` and so is a section of `𝒪_X` over `U`.

This is the map `Trace : π_* 𝒪_Y ⟶ 𝒪_X` of the source's proof of [Stacks, Tag 0AXL]; it is
built here with a coefficient, `s ↦ Trace(b s)` for a global function `b` of `Y`, which is the
form in which the proof uses it.

## Main results

* `AlgebraicGeometry.SeparableGoUp.germ_traceHom_app`: the germ at the generic point of the
  value of `traceHom` is the field trace.

## Implementation notes

A section of `𝒪_X` over a nonempty open is determined by its germ at the generic point, and
over the empty open there is only one section; every identity below is checked that way. The
value of the trace on an open is chosen from the characterization of `Γ(X, U)` as the
intersection of the local rings at the points of `U` inside the function field,
`AlgebraicGeometry.exists_germToFunctionField_eq_of_forall_mem_range`.

## References

* [Stacks Project, Tag 0AXL](https://stacks.math.columbia.edu/tag/0AXL)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite

universe u

namespace AlgebraicGeometry.SeparableGoUp

variable {X Y : Scheme.{u}} (π : Y ⟶ X)

/-- A dominant morphism of integral schemes sends the generic point to the generic point. -/
theorem map_genericPoint [IsIntegral X] [IsIntegral Y] [IsDominant π] :
    π (genericPoint Y) = genericPoint X :=
  ((tfae_isDominant_of_isIntegral π).out 1 2).mp ‹IsDominant π›

/-- The inverse image of an open containing the generic point contains the generic point. -/
theorem genericPoint_mem_preimage [IsIntegral X] [IsIntegral Y] [IsDominant π] (U : X.Opens)
    (hU : genericPoint X ∈ U) : genericPoint Y ∈ π ⁻¹ᵁ U := by
  change π (genericPoint Y) ∈ U
  rwa [map_genericPoint π]

/-- The function field map sends the germ of a section to the germ of its pullback. -/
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

end
