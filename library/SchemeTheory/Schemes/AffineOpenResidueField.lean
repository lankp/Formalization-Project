/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Scheme/AffineOpenResidueField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.AffineScheme
public import Mathlib.AlgebraicGeometry.ResidueField

/-!
# Residue fields at the points of an affine open

## Main definitions

* `AlgebraicGeometry.residueFieldEquivOfAffineOpen`: the residue field of a scheme `X` at a point
  `x` of an affine open `U` is the residue field of `Γ(X, U)` at the prime ideal of `x`.
-/

@[expose] public section

universe u

namespace AlgebraicGeometry

/-- The residue field of `X` at a point `x` of an affine open `U` is the residue field of `Γ(X, U)`
at the prime ideal of `x`. -/
noncomputable def residueFieldEquivOfAffineOpen
    {X : Scheme.{u}} (U : X.Opens) (hU : IsAffineOpen U) (x : X) (hx : x ∈ U) :
    X.residueField x ≃+* (hU.primeIdealOf ⟨x, hx⟩).asIdeal.ResidueField := by
  let p := (hU.primeIdealOf ⟨x, hx⟩).asIdeal
  let : Algebra Γ(X, U) (X.presheaf.stalk x) := (X.presheaf.germ U x hx).hom.toAlgebra
  have : IsLocalization p.primeCompl (X.presheaf.stalk x) := hU.isLocalization_stalk ⟨x, hx⟩
  exact IsLocalRing.ResidueField.mapEquiv
    (IsLocalization.algEquiv p.primeCompl (X.presheaf.stalk x)
      (Localization.AtPrime p)).toRingEquiv

end AlgebraicGeometry
