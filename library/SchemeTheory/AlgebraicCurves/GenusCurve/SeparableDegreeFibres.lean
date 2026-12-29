/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Curves/GenusCurve/SeparableDegreeFibres.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.FieldTheory.SeparableDegree
public import Mathlib.LinearAlgebra.FreeModule.Finite.Matrix
public import SchemeTheory.AlgebraicCurves.GenusCurve.BaseChange
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import SchemeTheory.MorphismsOfSchemes.NagataNormalization.Basic
public import Mathlib.AlgebraicGeometry.Morphisms.UniversallyInjective
public import Mathlib.AlgebraicGeometry.Limits
public import Mathlib.Topology.Irreducible
public import SchemeTheory.PropertiesOfSchemes.Normal
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.RingTheory.Adjoin.Field
public import Mathlib.RingTheory.Etale.QuasiFinite
public import Mathlib.RingTheory.Ideal.Quotient.Basic
public import Mathlib.RingTheory.Localization.FractionRing
public import Mathlib.RingTheory.LocalRing.ResidueField.Fiber
public import Mathlib.RingTheory.Spectrum.Maximal.Basic
public import Mathlib.RingTheory.Spectrum.Prime.Homeomorph
public import Mathlib.RingTheory.TensorProduct.Basic
public import Mathlib.RingTheory.TensorProduct.Maps
public import Preliminaries.Tags.StacksAttribute
public import Mathlib.Data.Set.Card
public import Mathlib.RingTheory.Ideal.HasGoingUp
public import Mathlib.RingTheory.Ideal.MinimalPrime.Basic
public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.LocalRing.Quotient
public import Mathlib.RingTheory.LocalRing.ResidueField.Basic
public import Mathlib.RingTheory.RingHom.PurelyInseparable
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Defs
public import Preliminaries.CommutativeAlgebra.GeometricallyNormal.TFAE
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Basic
public import Mathlib.FieldTheory.IsSepClosed
public import Mathlib.RingTheory.Henselian
public import Mathlib.RingTheory.LocalRing.ResidueField.Instances
public import Mathlib.RingTheory.Polynomial.Subring
public import Preliminaries.CommutativeAlgebra.Henselian.QuasiFinite
public import Preliminaries.CommutativeAlgebra.IntegrallyClosed.Defs
public import Preliminaries.CommutativeAlgebra.Smooth.Normal
public import Preliminaries.MoreOnAlgebra.WeaklyEtale.Descent
public import Preliminaries.CommutativeAlgebra.MinimalPrimes.Reduced
public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.RingTheory.Ideal.MinimalPrime.Localization
public import SchemeTheory.MorphismsOfSchemes.Normalization.TotalFractionRing
public import SchemeTheory.MorphismsOfSchemes.Normalization.Scheme
public import SchemeTheory.MorphismsOfSchemes.AffineAmbientMinimalPrimes.Basic
public import Mathlib.RingTheory.Localization.Integral
public import Mathlib.RingTheory.SurjectiveOnStalks
public import Mathlib.Algebra.Group.Pi.Units
public import Mathlib.RingTheory.Localization.Ideal
public import Mathlib.AlgebraicGeometry.Fiber
public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.AlgebraicGeometry.ResidueField
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Ideal.Over
public import Mathlib.RingTheory.Localization.AtPrime.Basic
public import SchemeTheory.MorphismsOfSchemes.UniversalHomeomorphism.Defs.Integral
public import Mathlib.AlgebraicGeometry.Properties
public import Mathlib.FieldTheory.PurelyInseparable.Basic
public import Mathlib.RingTheory.IntegralClosure.IsIntegralClosure.Basic
public import Mathlib.RingTheory.Nilpotent.Lemmas
public import Preliminaries.CommutativeAlgebra.Henselian.Henselization.Existence
public import Preliminaries.CommutativeAlgebra.Henselian.StrictHenselization.Existence
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Reduction
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.Normal
public import SchemeTheory.MorphismsOfSchemes.NormalizationBaseChange.UniversalProperty
public import SchemeTheory.MorphismsOfSchemes.NormalizationBirational.Basic
public import SchemeTheory.Varieties.Curve.Normalization
public import SchemeTheory.Varieties.Defs.Basic
public import SchemeTheory.Varieties.ProperGeomConnected.Basic
public import SchemeTheory.Varieties.Curve.Defs

/-!
# Separable degree and the fibres of a proper curve over its field of global functions

Let `k` be a field, let `C` be a proper curve over `k`, and let `κ = Γ(C, ⊤)` be its ring of
global regular functions, a finite field extension of `k`. The genus of a proper scheme over a
field, `dim H¹` of its structure sheaf, is unchanged by base change along an arbitrary embedding
of fields; in particular each fibre `C_t` of `C ⟶ Spec κ` over a `k`-embedding `t : κ →ₐ[k] k̄`
has `dim_{k̄} H¹(C_t, 𝒪) = dim_κ H¹(C, 𝒪_C)`. A sum of numbers indexed by the `k`-embeddings of
`κ` into an algebraically closed field, each at most `g`, is at most `[κ : k]_s · g`. Together
these bound the geometric genus of `C/k` by `[κ : k]_s · dim_κ H¹(C, 𝒪_C)`, the inequality of
Stacks 0CE5, given a decomposition of the geometric genus over the fibres and a bound of the
geometric genus of each fibre by its genus.

## Main results

* `AlgebraicGeometry.genus_eq_of_isPullback`: the genus of a proper scheme over a field is
  unchanged by base change along an arbitrary embedding of fields.

## References

* [Stacks Project, Tag 0CE5](https://stacks.math.columbia.edu/tag/0CE5)
* [Stacks Project, Tag 0CE3](https://stacks.math.columbia.edu/tag/0CE3)
* [Stacks Project, Tag 0CDV](https://stacks.math.columbia.edu/tag/0CDV)
* [Stacks Project, Tag 0BY9](https://stacks.math.columbia.edu/tag/0BY9)
* [Stacks Project, Tag 02KH](https://stacks.math.columbia.edu/tag/02KH)
* [Stacks Project, Tag 09HJ](https://stacks.math.columbia.edu/tag/09HJ)
-/

@[expose] public section

open CategoryTheory CategoryTheory.Limits DCAG.AlgebraicGeometry.ProperGeomConnected

universe u

namespace AlgebraicGeometry

/-- The genus of a proper scheme over a field is unchanged by base change along an arbitrary
embedding of fields `φ : κ →+* L`. -/
theorem genus_eq_of_isPullback (κ L : Type u) [Field κ] [Field L] (φ : κ →+* L)
    {X' X : Scheme.{u}} (g' : X' ⟶ X) (p' : X' ⟶ Spec (.of L)) (p : X ⟶ Spec (.of κ))
    (h : IsPullback g' p' p (Spec.map (CommRingCat.ofHom φ))) [IsProper p] :
    genus p' = genus p := by
  let : Algebra κ L := φ.toAlgebra
  exact genus_baseChange κ L g' p' p h

end AlgebraicGeometry

end
