/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/AffineAmbientMinimalPrimes/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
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
# Residue fields at points of an affine open

## Main definitions

* `AlgebraicGeometry.IsAffineOpen.residueFieldAlgEquivIdealResidueField`: the residue field at a
  point of an affine open is that of the corresponding prime.

## References

* [Stacks Project, Tag 01J7](https://stacks.math.columbia.edu/tag/01J7)
-/

@[expose] public noncomputable section

open CategoryTheory TopologicalSpace Opposite
universe u

namespace AlgebraicGeometry

/-- The residue field of `X` at a point of an affine open `U` is the residue field of the
corresponding prime of `Γ(X, U)`. -/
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
