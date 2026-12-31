/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/Dualizing/DualExtDepthDimension.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs.
-/
module

public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Support
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtDegreeBounds
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.ExtSupportBound
public import Preliminaries.CommutativeAlgebra.CohenMacaulay.Defs

/-!
# Degrees of the Ext modules into a normalized dualizing complex

Let `(A, 𝔪)` be a Noetherian local ring with a normalized dualizing complex `ω`, and let `M` be a
finite `A`-module.  The modules `Eⁱ = Ext_A^{-i}(M, ω)` vanish outside the range
`0 ≤ i ≤ dim Supp(M)`.

## Main results

* `Dualizing.moduleExtInto_degree_range`: `Eⁱ` vanishes unless `0 ≤ i ≤ dim Supp(M)`.

## References

* [Stacks Project, Tag 0DWZ](https://stacks.math.columbia.edu/tag/0DWZ)
-/

@[expose] public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u v

namespace Dualizing

/-- **Stacks Project, Tag 0DWZ, part (1).** For a finite module `M` over a Noetherian local ring
with normalized dualizing complex `ω`, the module `Eⁱ = Ext_A^{-i}(M, ω)` can be nonzero only for
`0 ≤ i ≤ dim Supp(M)`; in particular the dimension of the support of `M` is then a natural
number. -/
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
    exact not_subsingleton_iff_nontrivial.mpr hi
      ⟨((DerivedCategory.singleFunctor (ModuleCat.{max v u} A) 0).map_isZero
        (ModuleCat.isZero_of_subsingleton (ModuleCat.of A M))).eq_of_src⟩
  obtain ⟨d, hd⟩ := Module.exists_supportDim_eq_natCast A M
  obtain ⟨hlo, hhi⟩ := ext_degree_mem_Icc_of_nontrivial (A := A) (M := M) K hK d hd (-i) hi
  exact ⟨d, hd, by lia, by lia⟩

end Dualizing

end
