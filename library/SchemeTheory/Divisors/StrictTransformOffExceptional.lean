/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/StrictTransformOffExceptional.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Preliminaries.CommutativeAlgebra.AffineBlowup.ModelComparison
public import SchemeTheory.Divisors.AdmissibleDominating
public import SchemeTheory.Divisors.AlgebraicGeometry.StrictTransform.Basic
public import SchemeTheory.Divisors.LocallyPrincipalAffineComplement
public import SchemeTheory.Divisors.StrictTransform
public import SchemeTheory.Divisors.StrictTransformModule
public import SchemeTheory.MoreOnFlatness.Morphisms.Flat.FinitePresentationFromDenseOpen
public import SchemeTheory.PropertiesOfSchemes.Divisors.SupportedSections.Basic
import SchemeTheory.Divisors.IteratedBaseChange.Basic
import SchemeTheory.Divisors.Quasicoherent
import SchemeTheory.MoreOnFlatness.Topologies.BlowUpSquares.Shrinking

/-!
# The strict transform away from the exceptional divisor

Let `f : X ⟶ S` and `b : S' ⟶ S` be morphisms of schemes and `E` an ideal sheaf on `S'`. The
inclusion of the strict transform of `X` in `X ×_S S'` is an isomorphism over the complement of the
inverse image of the support of `E`.

## Main results

* `DCAG.StrictTransform.isIso_subschemeι_restrict`
* `DCAG.Blowup.isIso_strictTransformι_restrict`

## References

* [Stacks Project, Tag 080D](https://stacks.math.columbia.edu/tag/080D)
* [Stacks Project, Tag 0815](https://stacks.math.columbia.edu/tag/0815)
* [Stacks Project, Tag 081P](https://stacks.math.columbia.edu/tag/081P)
* [Stacks Project, Tag 02JQ](https://stacks.math.columbia.edu/tag/02JQ)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits

universe u

namespace DCAG.StrictTransform

variable {X S S' : Scheme.{u}} (f : X ⟶ S) (b : S' ⟶ S) (E : S'.IdealSheafData)

/-- If an ideal sheaf vanishes on an open `U`, then the inclusion of its closed subscheme is an
isomorphism over every open of `U`. -/
private theorem isIso_subschemeι_restrict_of_le_ker {Y : Scheme.{u}} {I : Y.IdealSheafData}
    {U V : Y.Opens} (h : I ≤ U.ι.ker) (hV : V ≤ U) : IsIso (I.subschemeι ∣_ V) :=
  (AlgebraicGeometry.restrict_isIso_iff_comap_bot _ V).mpr
    ((AlgebraicGeometry.le_ker_iff_comap_eq_bot _ _).mp
      (h.trans (DCAG.IteratedBaseChange.ker_ι_le_ker_of_range_le _ V.ι
        (by rw [Scheme.Opens.range_ι]; exact hV))))

/-- The inclusion of the strict transform is an isomorphism over every open of the complement of the
inverse image of the support of `E`. -/
theorem isIso_subschemeι_restrict {V : (baseChange f b).Opens}
    (hV : V ≤ exceptionalComplement f b E) :
    IsIso ((ideal f b E).subschemeι ∣_ V) :=
  isIso_subschemeι_restrict_of_le_ker (ideal_eq_ker_ι f b E).le hV

/-- The inclusion of the strict transform is an isomorphism over the complement of the inverse image
of the support of `E`. -/
instance isIso_subschemeι_restrict_exceptionalComplement :
    IsIso ((ideal f b E).subschemeι ∣_ exceptionalComplement f b E) :=
  isIso_subschemeι_restrict f b E le_rfl

end DCAG.StrictTransform

namespace DCAG.Blowup

variable {X S : Scheme.{u}} (f : X ⟶ S) (ℐ : S.IdealSheafData)

/-- For a blowup, the inclusion of the strict transform is an isomorphism over every open that does
not meet the inverse image of the exceptional divisor. -/
theorem isIso_strictTransformι_restrict {V : (blowUpPullback f ℐ).Opens}
    (hV : V ≤ exceptionalPullbackCompl f ℐ) : IsIso (strictTransformι f ℐ ∣_ V) := by
  change IsIso ((strictTransformIdeal f ℐ).subschemeι ∣_ V)
  exact DCAG.StrictTransform.isIso_subschemeι_restrict_of_le_ker
    (strictTransformIdeal_eq_ker f ℐ).le hV

/-- For a blowup, the inclusion of the strict transform is an isomorphism over the complement of the
inverse image of the exceptional divisor. -/
instance isIso_strictTransformι_restrict_exceptionalPullbackCompl :
    IsIso (strictTransformι f ℐ ∣_ exceptionalPullbackCompl f ℐ) :=
  isIso_strictTransformι_restrict f ℐ le_rfl

end DCAG.Blowup

end
