/-
Copyright (c) 2026 Pat Lank. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pat Lank
-/
module

public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.OverField.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex

/-!
# The dualizing sheaf of a proper scheme over a field

For a proper scheme `Z` over a field, `f^! 𝒪` is the right adjoint of `Rf_*` at the structure sheaf,
so the dualizing sheaf `ω_Z` is the relative dualizing module `DCAG.Duality.relativeDualizingModule`
of `Z` over the field ([Stacks, Tag 0AWI]).

## Main results

* `DCAG.FieldKernels.nonempty_dualizingSheaf_iso_relativeDualizingModule`: the statement.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tags 0AA0, 0AWI, 0AWJ.
-/

@[expose] public section

universe u

open CategoryTheory AlgebraicGeometry DCAG.Duality

-- The files of AxiomMath on the twisted inverse image use this locally small derived category.
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

namespace DCAG.FieldKernels

variable {k : Type u} [Field k] {Z : Scheme.{u}} (f : Z ⟶ Spec (.of k)) [IsProper f]

/-- The dualizing sheaf of a proper scheme over a field is its relative dualizing module. -/
theorem nonempty_dualizingSheaf_iso_relativeDualizingModule :
    Nonempty (dualizingSheaf f ≅ relativeDualizingModule f
      (isQuasicoherent_homology_derivedPushforward_of_qcqs f)
      (DerivedPushforward.derivedStructureSheaf (Spec (.of k)))) := by
  let c := DCAG.DerivedModel.schemeModulesComparison Z
  let K := ((UpperShriek.nagata.shriek f (isShriekable_of_field f)).obj
    (derivedStructureSheafPlus (Spec (.of k)))).obj.obj
  let n : ℤ := -(natDim Z : ℤ)
  let e₁ := (DCAG.DerivedModel.modelHomologyFunctorIso (HasDerivedCategory.standard _)
    (Scheme.Modules.hasDerivedCategory Z) n).app (c.inverse.obj K)
  let e₂ := (Scheme.Modules.schemeModulesComparisonFunctorIso Z).symm.app (c.inverse.obj K) ≪≫
    c.counitIso.app K ≪≫
    (ObjectProperty.ι _).mapIso ((UpperShriek.shriekOfIsoOfIsProper nagataCompactification f
      (isShriekable_of_field f)).app (derivedStructureSheafPlus (Spec (.of k))))
  exact ⟨e₁.symm ≪≫ (@DerivedCategory.homologyFunctor Z.Modules _ _
    (Scheme.Modules.hasDerivedCategory Z) n).mapIso e₂⟩

end DCAG.FieldKernels
