/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAmbientMinimalPrimes/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.MorphismsOfSchemes.Normalization.Affine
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

/-!
# The affine ambient algebra indexed by minimal primes

Over an affine open `U` of a scheme `X` whose quasi-compact opens have finitely many irreducible
components, `normalizationSectionsRingEquivIntegralClosurePiResidueField` describes the sections
of the normalization over the preimage of `U` as the integral closure of `Γ(X, U)` in the product
of the residue fields at the generic points of `X` lying in `U`.  [Stacks, Tag 0C3B] instead names
the product of the residue fields of the minimal primes of `Γ(X, U)`.  This module reindexes the
one product into the other, with no reducedness hypothesis.

## Main results

* `AlgebraicGeometry.IsAffineOpen.residueFieldAlgEquivIdealResidueField`: the residue field of `X`
  at a point of an affine open is the residue field of the corresponding prime of the ring of
  sections.

## Implementation notes

The pointwise comparison does not go through `hU.isoSpec`.  Both residue fields are residue
fields of local rings — `X.residueField x` of the stalk, `Ideal.ResidueField p` of
`Localization.AtPrime p` — and `IsAffineOpen.isLocalization_stalk` already identifies the stalk
with `Localization.AtPrime p` as a `Γ(X, U)`-algebra, so `IsLocalRing.ResidueField.mapEquiv`
transports that identification.  Compatibility with the two structure maps is then definitional,
because `X.evaluation` is the germ followed by the residue map and `algebraMap` into
`Ideal.ResidueField p` is `algebraMap` into `Localization.AtPrime p` followed by the residue map.

The reindexing of the product is `RingEquiv.piCongrRight` for the pointwise isomorphisms followed
by `RingEquiv.piCongrLeft` for the index bijection; the latter is applied through
`Equiv.piCongrLeft_apply_apply`, whose motive has to be supplied explicitly since the fibre
`Ideal.ResidueField p` depends on the primality instance of `p`.

## References

* [Stacks Project, Tag 0C3B](https://stacks.math.columbia.edu/tag/0C3B)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
universe u

namespace AlgebraicGeometry

/-- The residue field of `X` at a point of an affine open `U` is the residue field of the prime
of `Γ(X, U)` that the point determines. -/
public noncomputable def IsAffineOpen.residueFieldAlgEquivIdealResidueField
    {X : Scheme.{u}} {U : X.Opens} (hU : IsAffineOpen U) {η : X} (hη : η ∈ U)
    (p : Ideal Γ(X, U)) [p.IsPrime] (hp : p = (hU.primeIdealOf ⟨η, hη⟩).asIdeal) :
    letI : Algebra Γ(X, U) (X.residueField η) := (X.evaluation U η hη).hom.toAlgebra
    X.residueField η ≃ₐ[Γ(X, U)] p.ResidueField := by
  subst hp
  letI : Algebra Γ(X, U) (X.residueField η) := (X.evaluation U η hη).hom.toAlgebra
  letI := X.presheaf.algebra_section_stalk (⟨η, hη⟩ : U)
  haveI : IsLocalization.AtPrime (X.presheaf.stalk η)
      (hU.primeIdealOf ⟨η, hη⟩).asIdeal := hU.isLocalization_stalk ⟨η, hη⟩
  let e := IsLocalization.algEquiv (hU.primeIdealOf ⟨η, hη⟩).asIdeal.primeCompl
    (X.presheaf.stalk η) (Localization.AtPrime (hU.primeIdealOf ⟨η, hη⟩).asIdeal)
  exact AlgEquiv.ofRingEquiv (f := IsLocalRing.ResidueField.mapEquiv e.toRingEquiv)
    (fun a => congrArg
      (IsLocalRing.residue (Localization.AtPrime (hU.primeIdealOf ⟨η, hη⟩).asIdeal))
      (e.commutes a))

end AlgebraicGeometry

end
