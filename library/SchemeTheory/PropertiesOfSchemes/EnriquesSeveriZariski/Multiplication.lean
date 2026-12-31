/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/EnriquesSeveriZariski/Multiplication.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings and proofs.
-/
module

public import SchemeTheory.PropertiesOfSchemes.AmpleWire.Basic
public import SchemeTheory.PropertiesOfSchemes.InvertibleStalkFree

/-!
# Germs of a section at its nonvanishing locus

## Main results

* `DCAG.EnriquesSeveriZariski.isStalkBasis_Γgerm_of_mem_nonvanishingLocus`: the germ of a global
  section of an invertible module is a basis of the stalk where the section does not vanish.

## References

* [Stacks Project, Tag 0FD7](https://stacks.math.columbia.edu/tag/0FD7)
* [Stacks Project, Tag 01CY](https://stacks.math.columbia.edu/tag/01CY)
* [Stacks Project, Tag 01CB](https://stacks.math.columbia.edu/tag/01CB)
* [Stacks Project, Tag 01CU](https://stacks.math.columbia.edu/tag/01CU)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite

open scoped TensorProduct

universe u

namespace DCAG.EnriquesSeveriZariski

variable {X : Scheme.{u}}

/-- The germ at `y` of a global section of an invertible module that does not vanish at `y` is a
basis of the stalk. -/
theorem isStalkBasis_Γgerm_of_mem_nonvanishingLocus (M : X.Modules)
    [DCAG.Ample.IsInvertibleModule X M] (σ : Γ(M, ⊤)) {y : X}
    (hy : y ∈ DCAG.Ample.nonvanishingLocus M σ) :
    DCAG.Divisors.IsStalkBasis M y ((M.presheaf.Γgerm y).hom σ) := by
  obtain ⟨V, hyV, b, hb⟩ := DCAG.InvertibleStalk.exists_germ_isStalkBasis M y
  have hco := hb.smul_coord ((M.presheaf.Γgerm y).hom σ)
  rw [DCAG.Ample.mem_nonvanishingLocus_iff, ← hco] at hy
  rw [← hco]
  have h := (DCAG.ModuleStalk.smul_mem_maximalSmul_iff
    (hb.coord ((M.presheaf.Γgerm y).hom σ)) _).not.mp hy
  rw [not_or, not_not] at h
  exact hb.smul_of_isUnit h.1

end DCAG.EnriquesSeveriZariski
