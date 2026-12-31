/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/TwistedInverseImageFTS/NormalizedProper.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.DualizingModuleOverField
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.NormalizedOnOpensOfShriek
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.ProperOverField.DualizingComplex
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.RelativeDualizing.DualizingModelSliceSite
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.Formalism
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.TwistedInverseImageFTS.OpenImmersionComposition
public import DerivedCategoriesInGeometry.Scheme.DualityForSchemes.UpperShriekPullbackComparisonCanonical
public import DerivedCategoriesInGeometry.Scheme.DualizingComplexes.UpperShriek.GorensteinFibres
public import Preliminaries.SheavesOnSpaces.RingedSpace.PushforwardStructureSheaf
public import SchemeTheory.Descent.QuasiCoherent.FpqcEffective

/-!
# The dualizing complex of the spectrum of a field

For a field `k` the structure sheaf, in degree zero, is a dualizing complex on `Spec k`. For a
proper morphism `f : X ⟶ Y` of schemes over a base, the declaration
`DCAG.Duality.UpperShriek.twistedInverseImageObjIsoOfIsProper` compares the dualizing complexes of
`X` and `Y`.

## Main results

* `DCAG.Duality.isDualizingComplex_derivedStructureSheafPlus_of_field`: `k[0]` is a dualizing
  complex on `Spec k`.
-/

@[expose] public noncomputable section

attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open AlgebraicGeometry CategoryTheory TopologicalSpace

universe u w w'

namespace DCAG.Duality

/-! ### Schemes of finite type over a field -/

section Field

variable {k : Type u} [Field k]

/-- `k[0]` is a dualizing complex on `Spec(k)`. -/
theorem isDualizingComplex_derivedStructureSheafPlus_of_field (k : Type u) [Field k] :
    haveI := isNoetherian_spec_of_field k
    IsDualizingComplex (derivedStructureSheafPlus (Spec (.of k))).obj.obj := by
  have := isNoetherian_spec_of_field k
  exact isDualizingComplex_of_iso ((ObjectProperty.ι _).mapIso
    ((twistedInverseImageIdIso (Spec (.of k))
      (isQuasicoherent_homology_derivedPushforward_of_qcqs (𝟙 _))).app _))
    (isDualizingComplex_relativeDualizingComplex_of_isProper (𝟙 (Spec (.of k))))

end Field

end DCAG.Duality
