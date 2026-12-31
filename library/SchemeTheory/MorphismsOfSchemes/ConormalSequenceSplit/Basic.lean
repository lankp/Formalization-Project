/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/ConormalSequenceSplit/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: reduced to the declarations that this library needs; names of modules.
-/
module

public import SchemeTheory.Schemes.FactorizationCriterion
public import SchemeTheory.Divisors.Immersion
public import Preliminaries.CommutativeAlgebra.Flat.ProjectiveOfIntegralFibresQuotient
public import SchemeTheory.Descent.QuasiCoherent.PullbackSections
public import Preliminaries.SheavesOnSpaces.Topologies.InverseImageRingedSpace
public import SchemeTheory.MorphismsOfSchemes.Differentials.Functoriality
import Preliminaries.Tags.StacksAttribute

/-!
# A section of a morphism is an immersion

## Main results

* `DCAG.ConormalSequenceSplit.isImmersion_of_section`: a morphism with a left inverse is an
  immersion.

## References

* [Stacks Project, Tag 0474](https://stacks.math.columbia.edu/tag/0474)
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.ConormalSequenceSplit

open AlgebraicGeometry.Scheme.Hom

variable {Z X S : Scheme.{u}}

/-- A section of a morphism of schemes is an immersion ([Stacks, Tag 01KT]). -/
@[ega "IV 16.2.3" "partial"]
theorem isImmersion_of_section (p : X ⟶ S) (s : S ⟶ X) (hs : s ≫ p = 𝟙 S) : IsImmersion s := by
  have : IsImmersion (s ≫ p) := by
    rw [hs]
    infer_instance
  exact IsImmersion.of_comp s p

end DCAG.ConormalSequenceSplit

end
