/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualExtDepthDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.RingTheory.KrullDimension.Module
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtAndYonedaExtensions
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.YonedaClassMap
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.ExtOneAndVanishing
public import Preliminaries.DerivedCategories.DerivedCategory.Ext.Basic.SplittingAndResolutions
public import Preliminaries.CommutativeAlgebra.Depth.Defs.Defs
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DepthFromExt
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
import all DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtSupportBound


/-!
# Finiteness, support dimension and depth for the dual Ext modules

Let `(A, 𝔪)` be a Noetherian local ring with a normalized dualizing complex `ω_A^•`, and let
`M` be a finite `A`-module. The modules

`Eⁱ = Ext_A^{-i}(M, ω_A^•)`

are the cohomology of the dual of `M`. This file records three of their basic properties:
each `Eⁱ` is a finite `A`-module and vanishes outside the range `0 ≤ i ≤ dim Supp(M)`; the
support of `Eⁱ` has dimension at most `i`; and the depth of `M` is the least `i` with
`Eⁱ ≠ 0`.

## Main results

* `Dualizing.moduleExtInto_degree_range` — `Eⁱ` vanishes unless `0 ≤ i ≤ dim Supp(M)`.

## Implementation notes

The module `Eⁱ` is `Dualizing.moduleExtInto M ω (-i)`, the spelling used throughout the
surrounding files. The dimension of a support takes values in `WithBot ℕ∞`, the dimension
of the empty support being `⊥`; the support-dimension bound therefore reads as a vanishing
statement in negative degrees. Depth takes values in `ℕ∞`, the depth of the zero module
being `⊤`; the description of the depth as an infimum over the degrees of nonvanishing
covers that case as well, both sides then being `⊤`.

## References

* [Stacks Project, Tag 0DWZ](https://stacks.math.columbia.edu/tag/0DWZ)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- The dual Ext modules of a subsingleton module are subsingletons. -/
private theorem subsingleton_moduleExtInto_of_subsingleton {A : Type u} [CommRing A]
    {M : Type (max v u)} [AddCommGroup M] [Module A M] [Subsingleton M]
    (K : DerivedCategory (ModuleCat.{max v u} A)) (n : ℤ) :
    Subsingleton (moduleExtInto M K n) := by
  have hzero : Limits.IsZero
      ((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).obj (ModuleCat.of A M)) :=
    (DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map_isZero
      (ModuleCat.isZero_of_subsingleton (ModuleCat.of A M))
  exact ⟨fun x y => hzero.eq_of_src x y⟩

/-- **Stacks Project, Tag 0DWZ, part (1): degree range.** For a finite module `M` over a
Noetherian local ring with normalized dualizing complex `ω`, the module
`Eⁱ = Ext_A^{-i}(M, ω)` can be nonzero only for `0 ≤ i ≤ dim Supp(M)`; in particular the
dimension of the support of `M` is then a natural number. -/
@[stacks 0DWZ "part (1): Ext^{-i}(M, ω) vanishes outside 0 ≤ i ≤ dim Supp(M)"]
theorem moduleExtInto_degree_range {A : Type u} [CommRing A] [IsNoetherianRing A]
    [IsLocalRing A] {M : Type (max v u)} [AddCommGroup M] [Module A M] [Module.Finite A M]
    (K : DerivedCategory (ModuleCat.{max v u} A))
    (hK : IsNormalizedDualizingComplex.{u, v} K) (i : ℤ)
    (hi : Nontrivial (moduleExtInto M K (-i))) :
    ∃ d : ℕ, Module.supportDim A M = (d : WithBot ℕ∞) ∧ i ∈ Set.Icc 0 (d : ℤ) := by
  have hM : Nontrivial M := by
    by_contra h
    have : Subsingleton M := not_nontrivial_iff_subsingleton.mp h
    exact (not_subsingleton_iff_nontrivial.mpr hi)
      (subsingleton_moduleExtInto_of_subsingleton K (-i))
  obtain ⟨d, hd⟩ := exists_supportDim_eq_nat (A := A) M
  refine ⟨d, hd, ?_⟩
  obtain ⟨hlo, hhi⟩ := ext_degree_mem_Icc_of_nontrivial (A := A) (M := M) K hK d hd (-i) hi
  exact ⟨by omega, by omega⟩

end Dualizing

end
