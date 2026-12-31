/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.DualizingComplexes.PolynomialBaseChange.IsDualizingComplex
public import Preliminaries.MoreOnAlgebra.Essential
public import Preliminaries.MoreOnAlgebra.Module.Injective.Polynomial
public import Preliminaries.MoreOnAlgebra.TorAmplitude.ExtendScalars
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedUniqueness
public import Preliminaries.MoreOnAlgebra.Dualizing.Gorenstein
public import Preliminaries.Tags.Attribute
import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.NormalizedShift

/-!
# Dualizing complexes of Gorenstein and of regular local rings

A dualizing complex of a Noetherian local ring is unique up to isomorphism and shift.  Hence every
dualizing complex of a regular local ring `A` is isomorphic to `A[-n]` for an integer `n`.

## Main results

* `Dualizing.IsDualizingComplex.exists_iso_shift`: two dualizing complexes of a Noetherian local
  ring differ by a shift.
* `Dualizing.IsDualizingComplex.exists_iso_single`: a dualizing complex of a Gorenstein local ring
  is the ring in one degree.
* `Dualizing.IsDualizingComplex.exists_iso_single_of_isRegularLocalRing`: the same for a regular
  local ring.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0A7F, 0AWX, 0FNT.
-/

public section

open CategoryTheory

attribute [local instance] HasDerivedCategory.standard

universe u

namespace Dualizing.IsDualizingComplex

variable {A : Type u} [CommRing A]

/-- Two dualizing complexes of a Noetherian local ring differ by a shift.  Both have a normalized
shift, and a normalized dualizing complex is unique up to isomorphism (AxiomMath's
`Dualizing.IsNormalizedDualizingComplex.nonempty_iso`, [Stacks, Tags 0A7F and 0FNT]). -/
theorem exists_iso_shift [IsNoetherianRing A] [IsLocalRing A]
    {K L : DerivedCategory (ModuleCat.{u} A)} (hK : IsDualizingComplex K)
    (hL : IsDualizingComplex L) : ∃ n : ℤ, Nonempty (K ≅ L⟦n⟧) := by
  obtain ⟨a, ha⟩ := exists_isNormalizedDualizingComplex_shift.{u, u} K hK
  obtain ⟨b, hb⟩ := exists_isNormalizedDualizingComplex_shift.{u, u} L hL
  obtain ⟨e⟩ := ha.nonempty_iso hb
  exact ⟨-b + a, ⟨(shiftNegShift K a).symm ≪≫ (shiftFunctor _ a).mapIso e ≪≫
    ((shiftFunctorAdd _ (-b) a).app L).symm⟩⟩

/-- A dualizing complex of a Gorenstein local ring is the ring, placed in one degree. -/
theorem exists_iso_single [IsNoetherianRing A] [IsLocalRing A] (hA : IsGorensteinLocalRing A)
    {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsDualizingComplex K) :
    ∃ n : ℤ, Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj
      (ModuleCat.of A A)) := by
  obtain ⟨n, ⟨e⟩⟩ := hK.exists_iso_shift hA
  exact ⟨-n, ⟨e ≪≫ ((DerivedCategory.singleFunctors (ModuleCat.{u} A)).shiftIso
    n (-n) 0 (by lia)).app _⟩⟩

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), regular local rings: a dualizing complex of
a regular local ring `A` is isomorphic to `A`, placed in one degree.

Source statement: "A dualizing complex of a regular local ring $A$ is isomorphic to $A[n]$ for an
integer $n$."

The integer of the print is the negative of the degree here.  A regular local ring is Gorenstein by
AxiomMath's `Dualizing.IsRegularLocalRing.isGorensteinLocalRing` ([Stacks, Tag 0AWX]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, regular local rings)"]
theorem exists_iso_single_of_isRegularLocalRing [IsRegularLocalRing A]
    {K : DerivedCategory (ModuleCat.{u} A)} (hK : IsDualizingComplex K) :
    ∃ n : ℤ, Nonempty (K ≅ (DerivedCategory.singleFunctor (ModuleCat.{u} A) n).obj
      (ModuleCat.of A A)) :=
  exists_iso_single (IsRegularLocalRing.isGorensteinLocalRing A) hK

end Dualizing.IsDualizingComplex
