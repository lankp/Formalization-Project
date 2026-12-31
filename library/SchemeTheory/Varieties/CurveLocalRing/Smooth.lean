/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/CurveLocalRing/Smooth.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules; docstrings.
-/
module

public import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
public import Preliminaries.ModulesOnSites.Sheaf.Abelian
public import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.Varieties.CurveLocalRing.EffectiveCartier
public import SchemeTheory.MorphismsOfSchemes.Smooth.FibreRegularity
public import Mathlib.AlgebraicGeometry.Morphisms.Smooth
public import Preliminaries.Tags.StacksAttribute
public import Preliminaries.CommutativeAlgebra.Smooth.InfinitesimalLifting
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.ClosedPointRegularity
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.LocalDimensionCriterion
public import Preliminaries.CommutativeAlgebra.Smooth.RegularLocalRing.SeparableResidueRegular
public import Preliminaries.CommutativeAlgebra.Separable.PerfectField
public import Preliminaries.CommutativeAlgebra.RegularLocalRing.FlatLocalHom
public import Preliminaries.CommutativeAlgebra.KrullDimension.BaseChange
public import Preliminaries.CommutativeAlgebra.RingHom.FinitePresentation
public import Preliminaries.CommutativeAlgebra.Syntomic.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.LocusBaseChange
public import Preliminaries.CommutativeAlgebra.Separable.Defs
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Smoothness at a closed point of a curve

Let `x` be a closed point of a curve `X` over a field `k` whose residue field is separable over `k`.
The curve is smooth at `x` if and only if the local ring `𝒪_{X,x}` is regular, or normal, or a
discrete valuation ring, and if and only if `x` is an effective Cartier divisor.

## Main results

* `AlgebraicGeometry.smoothAt_closedPoint_tfae_of_isCurve_of_isSeparable`: the equivalence.

## References

* [Stacks Project, Tag 0B8Y](https://stacks.math.columbia.edu/tag/0B8Y)
* [Stacks Project, Tag 00TV](https://stacks.math.columbia.edu/tag/00TV)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry

variable (k : Type u) [Field k] {X : Scheme.{u}} (f : X ⟶ Spec (.of k))

/-- **Smoothness at a closed point of a curve, for a separable residue field.** Let `k` be a field,
let `X` be a curve over `k` and let `x` be a closed point of `X` whose residue field is separable
over `k`. Then the following are equivalent: `𝒪_{X,x}` is regular; `𝒪_{X,x}` is normal; `𝒪_{X,x}`
is a discrete valuation ring; the sheaf of ideals of the reduced closed subscheme `{x}` is an
invertible `𝒪_X`-module, which is to say that `x` is an effective Cartier divisor on `X`; and
`X → Spec k` is smooth at `x`. -/
@[stacks 0B8Y "(1), (2), (3), (4), (5) and (6), for κ(x) separable over k",
  ega "IV 17.15.1" "the smoothness item", sga "1 II 5.4" "κ(x)/k separable"]
theorem smoothAt_closedPoint_tfae_of_isCurve_of_isSeparable [IsCurve k f] {x : X}
    (hx : IsClosed ({x} : Set X))
    (hsep : letI : Algebra k (X.residueField x) :=
        ((Scheme.ΓSpecIso (.of k)).inv ≫ f.appTop ≫ X.Γevaluation x).hom.toAlgebra
      Algebra.IsSeparableExtension k (X.residueField x)) :
    List.TFAE [IsRegularLocalRing (X.presheaf.stalk x), IsNormalRing (X.presheaf.stalk x),
      IsDiscreteValuationRing (X.presheaf.stalk x),
      DCAG.Divisors.IsEffectiveCartierDivisor
        (Scheme.IdealSheafData.vanishingIdeal (⟨{x}, hx⟩ : Closeds X)),
      InfinitesimalLifting.SmoothAt f x] := by
  have H := isEffectiveCartierDivisor_closedPoint_tfae_of_isCurve k f hx
  tfae_have 1 ↔ 2 := H.out 1 2
  tfae_have 1 ↔ 3 := H.out 1 3
  tfae_have 1 ↔ 4 := H.out 1 4
  tfae_have 5 ↔ 1 := smoothAt_iff_isRegularLocalRing_stalk f x hsep
  tfae_finish

end AlgebraicGeometry

end
