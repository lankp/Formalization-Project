/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Morphisms/Support/Specialization.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Support.AffineOpen

/-!
# Supports are stable under specialization

## Main results

* `AlgebraicGeometry.Scheme.Modules.stableUnderSpecialization_supp`: the support of a quasi-coherent
  module is stable under specialization.

## References

* [Stacks Project, Tag 05AC](https://stacks.math.columbia.edu/tag/05AC)
-/

@[expose] public section

open AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.Modules

/-- The support of a quasi-coherent module on a scheme is stable under specialization ([Stacks, Tag
05AC]). -/
@[stacks 05AC]
lemma stableUnderSpecialization_supp (X : Scheme.{u}) (F : X.Modules)
    [F.IsQuasicoherent] : StableUnderSpecialization (SheafOfModules.supp F) := by
  intro x y hxy hx
  obtain ⟨W, hW, hyW, -⟩ :=
    exists_isAffineOpen_mem_and_subset (U := (⊤ : X.Opens)) (x := y) (by trivial)
  have hxW : x ∈ W := hxy.mem_open W.isOpen hyW
  have hpq : hW.primeIdealOf ⟨x, hxW⟩ ≤ hW.primeIdealOf ⟨y, hyW⟩ :=
    (PrimeSpectrum.le_iff_specializes _ _).mpr <|
      hW.fromSpec.isOpenEmbedding.isInducing.specializes_iff.mp (by
        simpa [hW.fromSpec_primeIdealOf] using hxy)
  exact (mem_support_sections_iff_mem_supp F ⟨W, hW⟩ y hyW).1
    (Module.mem_support_mono hpq ((mem_support_sections_iff_mem_supp F ⟨W, hW⟩ x hxW).2 hx))

end AlgebraicGeometry.Scheme.Modules
