/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/FormalFunctions/BaseReesPullback.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.AlgebraicAndFormalGeometry.PuncturedSpectrumPicard.PrincipalPowerSubscheme
public import SchemeTheory.CohomologyOfSchemes.CohomologyGradedReesFinite
public import SchemeTheory.Divisors.ReesPullbackFlat

/-!
# The ideal of an affine base

Let `I` be an ideal of a ring `A`, `Ĩ` its sheaf of ideals on `Spec A` and `f : X ⟶ Spec A` a
morphism of schemes.  The ideal `I 𝒪_X` is the inverse image of `Ĩ`.

## Main definitions

* `specIdealSheaf`: the sheaf of ideals `Ĩ`.

## Main results

* `baseIdealSheaf_eq_comap_specIdealSheaf`: this statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 02O8
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open DCAG.Blowup
open scoped AlgebraicGeometry

universe u

namespace DCAG.Cohomology.FormalFunctions

variable {A : Type u} [CommRing A] (I : Ideal A) (X : Over (Spec (.of A)))

/-! ### The sheaf of ideals on `Spec A` -/

/-- The sheaf of ideals `Ĩ` on `Spec A` of an ideal `I`. -/
abbrev specIdealSheaf : (Spec (.of A)).IdealSheafData :=
  Scheme.IdealSheafData.ofIdealTop (I.map (Scheme.ΓSpecIso (.of A)).inv.hom)

/-! ### The inverse image -/

/-- The ideal `I 𝒪_X` is the inverse image of `Ĩ`. -/
theorem baseIdealSheaf_eq_comap_specIdealSheaf :
    baseIdealSheaf A I X.hom = (specIdealSheaf I).comap X.hom :=
  DCAG.PuncturedSpectrumPicard.baseIdealSheaf_eq_comap A I X.hom

end DCAG.Cohomology.FormalFunctions
