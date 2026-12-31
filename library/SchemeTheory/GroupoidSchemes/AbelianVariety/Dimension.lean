/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/GroupScheme/AbelianVariety/ZPowFiniteLocallyFree.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

import Preliminaries.Topology.Specialization.Lifting
import Preliminaries.MoreOnAlgebra.Concatenation.QuasiRegularAppend
import Preliminaries.ModulesOnSites.Sheaf.GlobalPresentationOfPresentation
import Preliminaries.ModulesOnSites.Sheaf.Abelian
import AlgebraicSpaceTheory.PropertiesOfAlgebraicSpaces.Spaces.QuasicoherentClosure
public import SchemeTheory.GroupoidSchemes.AbelianVariety
public import SchemeTheory.GroupoidSchemes.OverField.AbelianVariety
import SchemeTheory.Varieties.TwistedSheaf.Dimension

/-!
# The dimension of an abelian variety

The Krull dimension of an abelian variety over a field is a natural number.

## Main results

* `DCAG.Groupoids.topologicalKrullDim_eq_abelianVarietyDimension`: the Krull dimension of `A` is
  `abelianVarietyDimension A`.
-/

@[expose] public section

open AlgebraicGeometry CategoryTheory

universe u

namespace DCAG.Groupoids

variable {k : Type u} [Field k] (A : Over (Spec (.of k))) [GrpObj A]

/-- The Krull dimension of an abelian variety `A` is the natural number
`abelianVarietyDimension A`. -/
theorem topologicalKrullDim_eq_abelianVarietyDimension [AlgebraicGeometry.IsAbelianVariety k A] :
    topologicalKrullDim A.left = (abelianVarietyDimension A : WithBot ℕ∞) := by
  have htop := topologicalKrullDim_ne_top_of_isProper k A.hom
  have hbot : topologicalKrullDim A.left ≠ ⊥ := fun h ↦
    (not_isEmpty_of_nonempty A.left) ((topologicalKrullDim_eq_bot_iff_isEmpty _).mp h)
  obtain ⟨m, hm⟩ := WithBot.ne_bot_iff_exists.mp hbot
  have hmtop : m ≠ ⊤ := by rintro rfl; exact htop hm.symm
  obtain ⟨n, rfl⟩ := ENat.ne_top_iff_exists.mp hmtop
  simp [abelianVarietyDimension, ← hm]

end DCAG.Groupoids

end
