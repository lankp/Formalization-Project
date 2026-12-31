/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/GorensteinSchemes/StructureSheafDualizing.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names, docstrings, proofs.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingComplexScheme
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.GorensteinRingDualizing
public import Preliminaries.MoreOnAlgebra.Dualizing.FlatLocalGorenstein
public import Preliminaries.MoreOnAlgebra.Dualizing.GorensteinTransport
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import SchemeTheory.PropertiesOfSchemes.Duality.GorensteinSchemes.Basic

/-!
# The rings of sections of a Gorenstein scheme

A scheme is Gorenstein when it is locally Noetherian and its local rings are Gorenstein
[Stacks, Tag 0AWW].  The ring of sections over an affine open of such a scheme is a Gorenstein ring.

## Main results

* `DCAG.Duality.isGorensteinRing_sections`: the ring `Γ(X, U)` of an affine open `U` of a Gorenstein
  scheme `X` is Gorenstein.

## References

* [Stacks Project, Tag 0AWW](https://stacks.math.columbia.edu/tag/0AWW)
-/

@[expose] public noncomputable section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Duality

variable {X : Scheme.{u}}

/-- The ring of sections over an affine open of a Gorenstein scheme is a Gorenstein ring. -/
theorem isGorensteinRing_sections [AlgebraicGeometry.IsGorenstein X] (U : X.Opens)
    (hU : IsAffineOpen U) [IsNoetherianRing Γ(X, U)] :
    Dualizing.IsGorensteinRing Γ(X, U) := by
  intro p hp
  obtain ⟨y, hy⟩ : ∃ y : U, hU.primeIdealOf y = ⟨p, hp⟩ :=
    ⟨hU.isoSpec.inv ⟨p, hp⟩, Scheme.inv_hom_apply hU.isoSpec _⟩
  let : Algebra Γ(X, U) (X.presheaf.stalk y.1) :=
    X.presheaf.algebra_section_stalk ⟨y.1, y.2⟩
  have : IsLocalization.AtPrime (X.presheaf.stalk y.1) p := by
    have h := hU.isLocalization_stalk y
    rwa [hy] at h
  exact Dualizing.isGorensteinLocalRing_of_ringEquiv
    (IsLocalization.algEquiv p.primeCompl (Localization.AtPrime p)
      (X.presheaf.stalk y.1)).toRingEquiv
    (AlgebraicGeometry.IsGorenstein.isGorensteinLocalRing y.1)

end DCAG.Duality

end
