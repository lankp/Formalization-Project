/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/RelativeProj/UniversallyClosed.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import SchemeTheory.ConstructionsOfSchemes.RelativeProj.LocalAtBase
public import SchemeTheory.Divisors.WeilDivisorClass.RelativeProjQuasiCompact
import Preliminaries.Tags.StacksAttribute

/-!
# Universal closedness of a relative `Proj`

Let `𝒜` be a quasi-coherent graded algebra on a scheme `S`, with `𝒜₀` integral over `𝒪_S` and `𝒜` of
finite type over `𝒜₀`. Then the relative `Proj` of `𝒜` is universally closed over `S`.

## Main definitions

* `DCAG.RelativeProj.Situation.IsIntegralInDegreeZero`: the degree zero part is integral over the
  base.

## Main results

* `DCAG.RelativeProj.Situation.universallyClosed_relativeProjToBase_of_isIntegralInDegreeZero`

## References

* [Stacks Project, Tag 07ZZ](https://stacks.math.columbia.edu/tag/07ZZ)
* [Stacks Project, Tag 01WM](https://stacks.math.columbia.edu/tag/01WM)
* [Stacks Project, Tag 07ZX](https://stacks.math.columbia.edu/tag/07ZX)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.RelativeProj.Situation

variable (s : Situation.{u})

/-- Over every affine open `U` of the base, the degree zero part of the section ring is integral
over the functions on `U`. -/
def IsIntegralInDegreeZero : Prop :=
  ∀ U : s.base.Opens, IsAffineOpen U → (s.sectionRingZeroMap U).hom.IsIntegral

/-- If the degree zero part of the graded algebra is integral over the base and the algebra is of
finite type over it, then the relative `Proj` is universally closed. -/
@[stacks 07ZZ]
theorem universallyClosed_relativeProjToBase_of_isIntegralInDegreeZero
    (hint : s.IsIntegralInDegreeZero)
    (hft : s.IsFiniteTypeOverDegreeZero) :
    UniversallyClosed (relativeProjToBase s) := by
  refine (chartData s).prop_toBase_of_comp @UniversallyClosed ?_ ?_
  · intro W
    have := hft W.1 W.2
    infer_instance
  · intro W
    have : IsIntegralHom (Spec.map ((chartData s).base W)) :=
      IsIntegralHom.SpecMap_iff.mpr (hint W.1 W.2)
    infer_instance

end DCAG.RelativeProj.Situation

end
