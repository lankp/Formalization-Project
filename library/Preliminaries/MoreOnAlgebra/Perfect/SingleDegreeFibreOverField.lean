/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/Homology/Perfect/SingleDegreeFibreOverField.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import Preliminaries.MoreOnAlgebra.DerivedCategory.MapHomologyIso
public import Preliminaries.MoreOnAlgebra.ExtendScalars.Flat
public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.Perfect.SingleDegreeFibre
public import Preliminaries.MoreOnAlgebra.Perfect.MinimalRepresentative.PrincipalNeighbourhood
import Preliminaries.Tags.EgaSgaAttribute

/-!
# Dimension and extension of scalars along a homomorphism of fields

## Main results

* `finrank_extendScalars_of_field`: extension of scalars along a homomorphism of fields preserves
  the dimension of a finite-dimensional vector space.
-/

@[expose] public noncomputable section

open CategoryTheory CategoryTheory.Limits CochainComplex.DerivedExtensionScalars

universe u v

attribute [local instance] HasDerivedCategory.standard

namespace DCAG.Perfect

variable {R : Type u} [CommRing R]

/-- Extension of scalars along a homomorphism of fields preserves the dimension of a
finite-dimensional vector space. -/
@[ega "IV 2.5.8.9" "partial"]
theorem finrank_extendScalars_of_field {k l : Type u} [Field k] [Field l] (φ : k →+* l)
    (M : ModuleCat.{max v u} k) [Module.Finite k M] :
    Module.finrank l ((ModuleCat.extendScalars.{u, u, max v u} φ).obj M) = Module.finrank k M := by
  let e : M ≅ ModuleCat.of k (ULift.{v} (Fin (Module.finrank k M) → k)) :=
    ((Module.finBasis k M).equivFun.trans ULift.moduleEquiv.symm).toModuleIso
  obtain ⟨e'⟩ := extendScalars_standard_free_iso.{u, v} φ (Module.finrank k M)
  rw [(((ModuleCat.extendScalars.{u, u, max v u} φ).mapIso e ≪≫ e').toLinearEquiv).finrank_eq]
  simp

end DCAG.Perfect

end
