/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Duality/CompactGeneration/AffineCompactObject.lean
Changed: reduced to the declarations that this library needs, and revised to its conventions.
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import DerivedCategoriesInGeometry.Scheme.DerivedCategoriesOfSchemes.AffineDerivedEquivalence
public import Preliminaries.CohomologyOfSheaves.PseudoCoherence.Basic
public import Preliminaries.CohomologyOfSheaves.PushforwardClosedImmersion
public import Preliminaries.DerivedCategories.CompactObjects.CompactGenerators
public import Preliminaries.DerivedCategories.DerivableOfInverts
public import Preliminaries.DerivedCategories.Duality.QuasiCoherentPushforwardAdjoint
public import Preliminaries.MoreOnAlgebra.DerivedCategory.CompactObjects
public import Preliminaries.MoreOnAlgebra.Duality.CompactGeneration
public import Preliminaries.MoreOnAlgebra.Perfect.Characterizing
public import Preliminaries.MoreOnAlgebra.Perfect.FibreCriterion.FibreCohomologyVanishing
public import Preliminaries.MoreOnAlgebra.PseudoCoherent.Ext
public import SchemeTheory.MoreOnMorphisms.PseudoCoherent.ClosedImmersion

/-!
# The structure sheaf is a compact object of `D_QCoh(𝒪_{Spec R})`

For a commutative ring `R`, the object `𝒪_{Spec R}[0]` of `D_QCoh(𝒪_{Spec R})` is compact: morphisms
out of it commute with direct sums ([Stacks, Tag 07LS]).

## Main results

* `AlgebraicGeometry.isCompactObject_derivedTildeUnit`: `𝒪_{Spec R}[0]` is a compact object of
  `D_QCoh(𝒪_{Spec R})`, as the class `CategoryTheory.IsCompactObject`.

## References

* [Stacks Project, Tag 06Z0](https://stacks.math.columbia.edu/tag/06Z0)
* [Stacks Project, Tag 07LS](https://stacks.math.columbia.edu/tag/07LS)
* [Stacks Project, Tag 09IS](https://stacks.math.columbia.edu/tag/09IS)
* [Stacks Project, Tag 0A9R](https://stacks.math.columbia.edu/tag/0A9R)
* [Stacks Project, Tag 0A9U](https://stacks.math.columbia.edu/tag/0A9U)
-/

@[expose] public noncomputable section

attribute [local instance] ModuleCat.hasDerivedCategory
attribute [local instance] AlgebraicGeometry.Scheme.Modules.hasDerivedCategory

open CategoryTheory CategoryTheory.Limits CategoryTheory.ObjectProperty Opposite

universe u

namespace AlgebraicGeometry

variable (R : CommRingCat.{u})

/-! ### Compactness -/

/-- `𝒪_{Spec R}[0]` is a compact object of `D_QCoh(𝒪_{Spec R})`: under the equivalence with `D(R)`
of [Stacks, Tag 06Z0] it corresponds to `R[0]`. -/
theorem isCompactObject_derivedTildeUnit :
    IsCompactObject.{u} ((derivedTilde R).obj
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R))) := by
  have hreg : IsCompactObject.{u} (ModuleCat.of R R) :=
    DCAG.Perfect.isCompactObject_regularModule
  have hsingle : IsCompactObject.{u}
      ((DerivedCategory.singleFunctor (ModuleCat.{u} R) 0).obj (ModuleCat.of R R)) :=
    DCAG.Perfect.isCompactObject_derived_single _ 0
  exact (isCompactObject_iff_isCompactObject_obj (derivedTilde R) _).1 hsingle

end AlgebraicGeometry
