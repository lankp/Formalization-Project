/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/CategoryTheory/Sites/Cohomology/InternalHom/HomComplexBoundedBelow.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings and proofs.
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Preliminaries.CohomologyOnSites.InternalHom.HomComplexFunctoriality
import Preliminaries.Tags.StacksAttribute

/-!
# The internal Hom complex of bounded complexes

Let `(C, O)` be a ringed site and `K`, `M` complexes of `O`-modules. If `K` is concentrated in
degrees `≤ d` and `M` in degrees `≥ b`, then `SheafHom(K, M)` is concentrated in degrees `≥ b - d`.

## Main results

* `AlgebraicGeometry.RingedSite.isStrictlyGE_sheafHomComplex`: this statement.

## References

* [Stacks Project, Tag 0A8Z](https://stacks.math.columbia.edu/tag/0A8Z)
-/

public noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite CochainComplex.HomComplex
open DCAG.SheafOfModules.Tensor (ringSheaf)

universe m u v w

namespace AlgebraicGeometry.RingedSite

variable (X : RingedSite.{u, v, w})

/-- If `K` is concentrated in degrees `≤ d` and `M` in degrees `≥ b`, then `SheafHom(K, M)` is
concentrated in degrees `≥ b - d`. -/
theorem isStrictlyGE_sheafHomComplex
    (K M : CochainComplex (SheafOfModules.{m} (ringSheaf X.O)) ℤ) (d b : ℤ)
    [CochainComplex.IsStrictlyLE K d] [CochainComplex.IsStrictlyGE M b] :
    CochainComplex.IsStrictlyGE (sheafHomComplex X K M).obj (b - d) := by
  rw [CochainComplex.isStrictlyGE_iff]
  intro n hn
  rw [IsZero.iff_id_eq_zero]
  refine SheafHomComplex.hom_ext _ fun U s ↦ Cochain.ext _ _ fun p q hpq ↦ ?_
  rcases lt_or_ge d p with hp | hp
  · exact ((SheafOfModules.overFunctor (ringSheaf X.O) U).map_isZero
      (CochainComplex.isZero_of_isStrictlyLE K d p hp)).eq_of_src _ _
  · exact ((SheafOfModules.overFunctor (ringSheaf X.O) U).map_isZero
      (CochainComplex.isZero_of_isStrictlyGE M b q (by lia))).eq_of_tgt _ _

end AlgebraicGeometry.RingedSite

end
