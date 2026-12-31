/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/RingTheory/LocalCohomology/LowDegree/ExactSequence.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules, docstrings, proofs.
-/
module

public import Mathlib.AlgebraicGeometry.StructureSheaf

/-!
# The module of families of fractions

For an open `U` of `Spec A` and an `A`-module `M`, the product of the localizations `M_𝔭`, for
`𝔭 ∈ U`, is a module over the ring of sections of the structure sheaf on `U`.  The universes of `A`
and `M` are independent.

## References

* [Stacks Project, Tag 01HR](https://stacks.math.columbia.edu/tag/01HR)
-/

@[expose] public noncomputable section

open TopologicalSpace AlgebraicGeometry

universe u v

namespace DCAG.LocalCohomology

variable {A : Type u} [CommRing A]

/-- The sections of the structure sheaf on `U` act on families `(m_𝔭)`, `𝔭 ∈ U`, with
`m_𝔭 ∈ M_𝔭`, in each component. -/
instance modulePiLocalizedModule (M : ModuleCat.{v} A) (U : Opens (PrimeSpectrum.Top A)) :
    Module (StructureSheaf.sectionsSubalgebra A U)
      (∀ x : U, LocalizedModule x.1.asIdeal.primeCompl M) :=
  Subsemiring.instModuleSubtypeMem (StructureSheaf.sectionsSubalgebra A U).toSubsemiring

end DCAG.LocalCohomology
