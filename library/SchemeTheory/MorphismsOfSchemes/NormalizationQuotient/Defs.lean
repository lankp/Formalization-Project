/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/NormalizationQuotient/Defs.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Sheaf.Abelian
public import Mathlib.Algebra.Category.ModuleCat.Sheaf.PullbackFree
public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import SchemeTheory.MorphismsOfSchemes.AffinePushforwardStalk.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.CategoryTheory.Presentable.Directed
public import Mathlib.FieldTheory.CardinalEmb
public import Mathlib.FieldTheory.IsAlgClosed.Basic
public import Mathlib.FieldTheory.SeparableDegree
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
public import SchemeTheory.Varieties.NormalizationMono.Basic
public import SchemeTheory.PropertiesOfSchemes.Dimension
public import Preliminaries.SheavesOfModules.Category.ModuleCat.Sheaf.FlatShortExactSequence
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.Basic
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.StalkTensor
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.TorOneAndSkyscraper
public import Preliminaries.CohomologyOfSheaves.KFlat.FlatModuleSheavesAndStalks.FlatIffTorOne
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.EssFiniteType
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.Localization
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.N1Criterion
public import Preliminaries.CommutativeAlgebra.Nagata.Japanese.NagataScheme

/-!
# The normalization quotient of a scheme

Let `X` be a scheme whose quasi-compact opens have finitely many irreducible components and let
`ν : X^ν ⟶ X` be its normalization.  The ring map `𝒪_X ⟶ ν_* 𝒪_{X^ν}` makes `ν_* 𝒪_{X^ν}` a
sheaf of `𝒪_X`-modules, and this file introduces the cokernel of the resulting module map
together with its stalks.  That cokernel is the sheaf whose structure
[Stacks, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)(2) describes.

Everything here is stated over the library's own names — `AlgebraicGeometry.Scheme.normalization`
for the normalization and `DCAG.NormalizationStalkAmbient.normalizationPushforwardStalk` for
the stalk of its pushforward — rather than over a self-contained restatement.

## Main definitions

* `normalizationQuotient` is its cokernel `ν_* 𝒪_{X^ν} / 𝒪_X`, an `𝒪_X`-module.
* `skyscraperModule` is the skyscraper `𝒪_X`-module with a prescribed stalk module at a point.

## Main results

* `ringKrullDim_stalk_le_topologicalKrullDim` bounds the dimension of a local ring by the
  dimension of the scheme.

## Implementation notes

The stalk of the module map is taken with the additive stalk functor
  `DCAG.SheafOfModules.FlatShortExact.stalkF`, whose
exactness is what makes the cokernel's stalk computable; the stalk of the ring map is taken with
`TopCat.Presheaf.stalkFunctor CommRingCat`.  The two agree because the additive stalk of a sheaf
of rings is the stalk of its underlying sheaf of abelian groups: that is
`commRingStalkToAddStalkIso`, which is an instance of commuting a colimit with a forgetful
functor that preserves it, and `normalizationModuleMap_stalkMap_eq_addStalkMap` records that the
module map's additive stalk is literally the ring map's.

`normalizationStalkAlgEquivIntegralClosureSelf` is part (2) of Tag 0C3B composed with
the identification `Frac(A ⧸ nilradical A) ≅ Frac A` available when `A` is reduced, which is
what the one-dimensional statement is applied through: the delta invariant of Tag 0C3T is
defined with `FractionRing A` as the ambient algebra.

## References

* [Stacks Project, Tag 0C1R](https://stacks.math.columbia.edu/tag/0C1R)
* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite
open AlgebraicGeometry

universe u

namespace DCAG.AlgebraicGeometry.NormalizationQuotient

/-- The Krull dimension of a local ring of a scheme is at most the dimension of the scheme. -/
public theorem ringKrullDim_stalk_le_topologicalKrullDim (X : Scheme.{u}) (x : X) :
    ringKrullDim (X.presheaf.stalk x) ≤ topologicalKrullDim X := by
  rw [AlgebraicGeometry.ringKrullDim_stalk_eq_coheight, topologicalKrullDim,
    Order.krullDim_eq_iSup_coheight]
  let e := (irreducibleSetEquivPoints (α := X)).toEquiv
  calc
    (Order.coheight x : WithBot ℕ∞) = (Order.coheight (e.symm x) : WithBot ℕ∞) := by
      simpa [e] using congrArg (fun z : ℕ∞ => (z : WithBot ℕ∞))
        (Order.coheight_orderIso (irreducibleSetEquivPoints (α := X)) (e.symm x))
    _ ≤ ⨆ a : TopologicalSpace.IrreducibleCloseds X, (Order.coheight a : WithBot ℕ∞) :=
      le_iSup (fun a : TopologicalSpace.IrreducibleCloseds X =>
        (Order.coheight a : WithBot ℕ∞)) (e.symm x)

end DCAG.AlgebraicGeometry.NormalizationQuotient

end
