/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Chow/FlatPullbackCycles/SchemeTheoreticImage.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.OrderOfVanishing
public import Mathlib.AlgebraicGeometry.FunctionField
public import Mathlib.Order.KrullDimension
public import Mathlib.RingTheory.Ideal.Maps
public import Mathlib.RingTheory.OrderOfVanishing.Basic
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.AlgebraicGeometry.AffineSpace
public import Mathlib.AlgebraicGeometry.Birational.RationalMap
public import Mathlib.AlgebraicGeometry.Limits
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.Divisors.Chow.Vocabulary.PrincipalCycle
public import SchemeTheory.ChowHomologyAndChernClasses.GysinConstruction.IntegralComponent
public import Mathlib.FieldTheory.FinTrdeg
public import SchemeTheory.ChowHomologyAndChernClasses.Vocabulary
public import SchemeTheory.ChowHomologyAndChernClasses.RationalEquivalenceDefs
public import Mathlib.Topology.Spectral.Prespectral
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.SchemeTheoreticallyDominant
public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.Topology.LocallyFinite
public import Preliminaries.Topology.Dimension.Codimension
public import Preliminaries.Topology.Dimension.SpecializingSurjection
public import SchemeTheory.MorphismsOfSchemes.Chow.RelativeDimension
public import Mathlib.AlgebraicGeometry.Artinian
public import Mathlib.AlgebraicGeometry.ZariskisMainTheorem
public import SchemeTheory.MorphismsOfSchemes.Dominant.IntegralSchemes
public import SchemeTheory.ChowHomologyAndChernClasses.PrincipalDivisorPushforward.StalkTransport
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Proper pushforward of a principal divisor onto the scheme-theoretic image

Let `p : X ⟶ Y` be a proper morphism over the base, `V ⊆ X` an integral closed subscheme of
delta-dimension `k + 1` and `g` a nonzero rational function on `V`. The dichotomy
`DCAG.Chow.ProperPushforwardKillsPrincipalDivisor` says that the proper pushforward of `div(g)`
along `p` is either zero or the principal divisor of a rational function on the scheme-theoretic
image `V.map p`. This file proves the second alternative when `V.map p` again has
delta-dimension `k + 1`: the pushforward is then the principal divisor of the norm of `g` in the
extension `R(V.map p) ⊆ R(V)` of function fields induced by the restriction
`(V.subschemeι ≫ p).toImage : V ⟶ V.map p`. Consequently the dichotomy holds as soon as the
pushforward vanishes whenever the delta-dimension drops.

It also proves that the scheme-theoretic image of a reduced (resp. irreducible, integral) scheme
under a quasi-compact morphism is reduced (resp. irreducible, integral).

## Main results

* `DCAG.Chow.isReduced_image` — the scheme-theoretic image of a reduced scheme under a
  quasi-compact morphism is reduced.
* `DCAG.Chow.isIntegral_image` — the scheme-theoretic image of an integral scheme under a
  quasi-compact morphism is integral.

## References

* [Stacks Project, Tag 02S2](https://stacks.math.columbia.edu/tag/02S2)
* [Stacks Project, Tag 02RT](https://stacks.math.columbia.edu/tag/02RT)
* [Stacks Project, Tag 02RU](https://stacks.math.columbia.edu/tag/02RU)
* [Stacks Project, Tag 01RV](https://stacks.math.columbia.edu/tag/01RV)
* [Stacks Project, Tag 01W6](https://stacks.math.columbia.edu/tag/01W6)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u

namespace DCAG.Chow

/-! ### The scheme-theoretic image of an integral scheme -/

/-- The kernel ideal sheaf of a quasi-compact morphism out of a reduced scheme is the vanishing
ideal sheaf of its own support. -/
theorem ker_eq_vanishingIdeal_support_of_isReduced {X Y : Scheme.{u}} (f : X ⟶ Y)
    [QuasiCompact f] [IsReduced X] :
    f.ker = Scheme.IdealSheafData.vanishingIdeal f.ker.support := by
  rw [Scheme.IdealSheafData.vanishingIdeal_support]
  refine Scheme.IdealSheafData.ext (funext fun U ↦ ?_)
  rw [Scheme.IdealSheafData.radical_ideal, Scheme.Hom.ker_apply]
  refine (Ideal.radical_eq_iff.mpr ?_).symm
  rw [Ideal.isRadical_iff_quotient_reduced]
  exact isReduced_of_injective (RingHom.kerLift (f.app U).hom) (RingHom.kerLift_injective _)

/-- The scheme-theoretic image of a reduced scheme under a quasi-compact morphism is reduced. -/
theorem isReduced_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsReduced X] :
    IsReduced f.image := by
  rw [show f.image = (Scheme.IdealSheafData.vanishingIdeal f.ker.support).subscheme from
    congrArg Scheme.IdealSheafData.subscheme (ker_eq_vanishingIdeal_support_of_isReduced f)]
  infer_instance

/-- The scheme-theoretic image of an irreducible scheme under a quasi-compact morphism is
irreducible. -/
@[ega "I 9.5.9" "(ii), irreducible case"]
theorem irreducibleSpace_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f]
    [IrreducibleSpace X] : IrreducibleSpace f.image := by
  have hclosure := ((IrreducibleSpace.isIrreducible_univ X).image f.toImage.base
    f.toImage.continuous.continuousOn).closure
  rw [Set.image_univ, (IsDominant.denseRange (f := f.toImage)).closure_range] at hclosure
  exact (irreducibleSpace_def _).mpr hclosure

/-- The scheme-theoretic image of an integral scheme under a quasi-compact morphism is
integral. -/
@[ega "I 9.5.9" "(ii), integral case"]
theorem isIntegral_image {X Y : Scheme.{u}} (f : X ⟶ Y) [QuasiCompact f] [IsIntegral X] :
    IsIntegral f.image :=
  have := irreducibleSpace_image f
  have := isReduced_image f
  isIntegral_of_irreducibleSpace_of_isReduced _

end DCAG.Chow

end
