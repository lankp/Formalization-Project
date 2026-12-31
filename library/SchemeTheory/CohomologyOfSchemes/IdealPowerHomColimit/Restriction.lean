/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/IdealPowerHomColimit/Restriction.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import SchemeTheory.CohomologyOfSchemes.InjectiveQcoh.IdealPowerQuasicoherent
public import SchemeTheory.PropertiesOfSchemes.LocalCohomology.CanonicalSectionsMap

/-!
# A sheaf of ideals away from its support

## Main results

* `ideal_eq_top_of_disjoint_support`: on an affine open disjoint from its support, a quasi-coherent
  sheaf of ideals is the unit ideal.

## References

* [Stacks Project](https://stacks.math.columbia.edu), Tag 01YB
-/

@[expose] public section

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace
open DCAG.AlgebraicGeometry.IdealPower
open DCAG.LocalCohomology
open scoped AlgebraicGeometry

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- On an affine open disjoint from its support, a quasi-coherent sheaf of ideals is the unit ideal.
-/
lemma ideal_eq_top_of_disjoint_support (I : X.IdealSheafData) (U : X.affineOpens)
    (hU : Disjoint (U.1 : Set X) (I.support : Set X)) : I.ideal U = ⊤ := by
  apply PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp
  apply (Set.image_eq_empty (f := U.2.fromSpec)).mp
  rw [U.2.fromSpec_image_zeroLocus, ← I.coe_support_inter]
  ext x
  simp only [Set.mem_inter_iff, Set.mem_empty_iff_false, iff_false]
  exact fun h ↦ Set.disjoint_left.mp hU h.2 h.1

end AlgebraicGeometry.Scheme.IdealSheafData

end
