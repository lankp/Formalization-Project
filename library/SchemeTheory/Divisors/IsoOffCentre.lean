/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/IsoOffCentre.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import Mathlib.RingTheory.GradedAlgebra.Homogeneous.Subsemiring
public import Preliminaries.SheavesOfModules.Sites.Modules.TensorProduct.Basic
public import Preliminaries.SheavesOfModules.StalkExactness
public import SchemeTheory.AlgebraicAndFormalGeometry.AdicInverseSystem.Sections
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.AdicQuotientSystem
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.IdealPowerQuasicoherent
public import SchemeTheory.AlgebraicAndFormalGeometry.Completion.Quasicoherent.IdealPowerMultiple
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.Basic
public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.Divisors.IsomorphismOffCenter.Basic
public import SchemeTheory.LocalCohomology.LowDegree
public import SchemeTheory.LocalCohomology.UniformCohomologyBound
public import SchemeTheory.MorphismsOfSchemes.QuasiSeparated.LocalizedRestriction
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap
public import SchemeTheory.PropertiesOfSchemes.ResolutionsAndBounds.FiniteTypeSubobjects
import Preliminaries.Tags.EgaSgaAttribute

/-!
# A blowup away from its center

The blowup of a scheme in an ideal sheaf `I` is an isomorphism over the complement of the support of
`I`.

## Main results

* `AlgebraicGeometry.isIso_blowUpToBase_restrict_compl_support`

## References

* [Stacks Project, Tag 02OS](https://stacks.math.columbia.edu/tag/02OS)
* [Stacks Project, Tag 0G5W](https://stacks.math.columbia.edu/tag/0G5W)
-/

@[expose] public noncomputable section

namespace AlgebraicGeometry

open CategoryTheory CategoryTheory.Limits TopologicalSpace Opposite DirectSum

universe u

/-- The blowup in `I` is an isomorphism over the complement of the support of `I`. -/
@[sga "7 XVIII 2.1" "more general"]
instance isIso_blowUpToBase_restrict_compl_support {X : Scheme.{u}}
    (I : X.IdealSheafData) : IsIso (blowUpToBase I ∣_ I.support.compl) :=
  isIso_blowUp_restrict_compl_support I

end AlgebraicGeometry

end
