/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CoherentDevissageGlue/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.CoherenceCriteria.Basic
public import SchemeTheory.CohomologyOfSchemes.CoherentSubquotients.Basic
public import SchemeTheory.CohomologyOfSchemes.FiniteDirectImageCoherent.Basic
public import SchemeTheory.Divisors.TwistedSheaf.PushforwardTwist
public import SchemeTheory.LimitsOfSchemes.AffineClosedUnion.Basic
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme

/-!
# Coherent ideals, image subschemes and supports of direct images

This file proves that the direct image along a finite morphism of a quasi-coherent ideal of the
structure sheaf is coherent, that the closed subscheme cut out by the kernel of a closed immersion
with integral source is integral, with the image of its generic point a generic point of the
support of the kernel, and that a direct image along a closed immersion is supported inside that
support.

## Main results

* `DCAG.AlgebraicGeometry.CoherentDevissageGlue.isIntegral_subscheme_ker`: the closed
  subscheme cut out by the kernel of a closed immersion with integral source is integral.
* `DCAG.AlgebraicGeometry.CoherentDevissageGlue.isGenericPoint_subschemeι_genericPoint`: for
  an ideal sheaf whose closed subscheme is integral, the image of the generic point of that
  subscheme is a generic point of the support.

## References

* [Stacks Project, Tag 01XZ](https://stacks.math.columbia.edu/tag/01XZ)
* [Stacks Project, Tag 01Y1](https://stacks.math.columbia.edu/tag/01Y1)
* [Stacks Project, Tag 01Y6](https://stacks.math.columbia.edu/tag/01Y6)
* [Stacks Project, Tag 01YH](https://stacks.math.columbia.edu/tag/01YH)
* [Stacks Project, Tag 01YI](https://stacks.math.columbia.edu/tag/01YI)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.CoherentDevissageGlue

/-! ### The image subscheme of an integral closed subscheme -/

/-- The closed subscheme cut out by the kernel of a closed immersion with integral source is
integral. -/
instance isIntegral_subscheme_ker {X Z : Scheme.{u}} (i : Z ⟶ X) [IsClosedImmersion i]
    [IsIntegral Z] : IsIntegral i.ker.subscheme :=
  have : Nonempty i.ker.subscheme :=
    ⟨i.toImage (Classical.choice (inferInstance : Nonempty Z))⟩
  isIntegral_of_isOpenImmersion (asIso i.toImage).inv

/-- The image of the generic point of an integral closed subscheme is a generic point of the
support of its ideal. -/
theorem isGenericPoint_subschemeι_genericPoint {X : Scheme.{u}} (I : X.IdealSheafData)
    [IsIntegral I.subscheme] :
    IsGenericPoint (I.subschemeι (genericPoint I.subscheme)) (I.support : Set X) := by
  have hgen : IsGenericPoint (genericPoint I.subscheme) (Set.univ : Set I.subscheme) :=
    (IrreducibleSpace.isIrreducible_univ I.subscheme).isGenericPoint_genericPoint isClosed_univ
  simpa [Set.image_univ, I.range_subschemeι, I.support.isClosed.closure_eq] using
    hgen.image I.subschemeι.continuous

end DCAG.AlgebraicGeometry.CoherentDevissageGlue

end
