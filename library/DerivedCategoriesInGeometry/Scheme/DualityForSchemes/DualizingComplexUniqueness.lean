/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.AlgebraicGeometry.Duality.DualizingComplexUniqueness
import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingModuleInvertibleTwist
public import Preliminaries.ModulesOnSites.Sheaf.RingSheafProductFactor
public import Preliminaries.Tags.Attribute

/-!
# Uniqueness of dualizing complexes on connected schemes

## Main results

* `DCAG.Duality.exists_isInvertibleModule_tensor_iso_of_isDualizingComplex`: two dualizing
  complexes on a connected locally Noetherian scheme differ by an invertible sheaf and a shift.

## References

* [Lan26m] P. Lank, *Bondal–Orlov localization for klt type singularities*, Reminder 9.7 (1).
* [Stacks Project](https://stacks.math.columbia.edu), Tags 0ATP, 0FPG.
-/

public section

open CategoryTheory MonoidalCategory AlgebraicGeometry

universe u

namespace DCAG.Duality

attribute [local instance 10000] HasDerivedCategory.standard

/-- **Reminder 9.7 (1)** (`remind:vanishing-dualizing`), uniqueness of dualizing complexes.

Source statement: "On a connected Noetherian scheme, a dualizing complex is unique up to tensoring
with an invertible sheaf and shifting".

The scheme `W` is only locally Noetherian; the sheaf `ℒ` placed in degree `m` is the shift
$\mathcal{L}[-m]$.  The derived category is Mathlib's `HasDerivedCategory.standard`, on which
AxiomMath has the derived tensor product.  The theorem combines AxiomMath's
`DCAG.Duality.exists_isInvertible_tensor_iso_of_isDualizingComplex` ([Stacks, Tag 0ATP]) with
`DCAG.Cohomology.InvertibleDerived.exists_isInvertibleModule_iso_singleFunctor`
([Stacks, Tag 0FPG]). -/
@[paper Lan26m "remind:vanishing-dualizing" "(1, uniqueness)"]
theorem exists_isInvertibleModule_tensor_iso_of_isDualizingComplex {W : Scheme.{u}}
    [IsLocallyNoetherian W] [ConnectedSpace W] (K K' : DerivedCategory W.Modules)
    (hK : IsDualizingComplex K) (hK' : IsDualizingComplex K') :
    letI := Scheme.Modules.derivedMonoidal W
    ∃ (m : ℤ) (ℒ : W.Modules), DCAG.SheafOfModules.Tensor.IsInvertibleModule W.sheaf ℒ ∧
      Nonempty (K' ≅ K ⊗ (DerivedCategory.singleFunctor W.Modules m).obj ℒ) := by
  obtain ⟨L, hL, ⟨e⟩⟩ := exists_isInvertible_tensor_iso_of_isDualizingComplex K K' hK hK'
  have : ConnectedSpace W.toRingedSpace.carrier := inferInstanceAs (ConnectedSpace W)
  obtain ⟨m, ℒ, hℒ, ⟨eL⟩⟩ :=
    DCAG.Cohomology.InvertibleDerived.exists_isInvertibleModule_iso_singleFunctor
      (X := W.toRingedSpace) (fun x ↦ (inferInstance : IsLocalRing (W.presheaf.stalk x))) L hL
  let := Scheme.Modules.derivedMonoidal W
  exact ⟨m, ℒ, hℒ, ⟨e ≪≫ whiskerLeftIso K eL⟩⟩

end DCAG.Duality
