/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Limits/ReducedInducedSubscheme.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names of modules, docstrings and
proofs.
-/
module

public import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
public import Mathlib.RingTheory.Ideal.Quotient.Nilpotent
import Preliminaries.Tags.EgaSgaAttribute

/-!
# The reduced induced closed subscheme on a closed subset

The closed subscheme that the vanishing ideal sheaf of a closed subset `Z` cuts out is reduced and
has the underlying set `Z`.

## Main results

* `AlgebraicGeometry.Scheme.IdealSheafData.isReduced_subscheme`: a closed subscheme whose ideals on
  the affine opens are radical is reduced.  Instances: the radical of an ideal sheaf, and the
  vanishing ideal sheaf of a closed subset.
* `AlgebraicGeometry.Scheme.IdealSheafData.range_subschemeι_vanishingIdeal`
* `AlgebraicGeometry.Scheme.IdealSheafData.irreducibleSpace_subscheme`

## References

* [Stacks Project, Tag 01J3](https://stacks.math.columbia.edu/tag/01J3)
-/

@[expose] public section

open CategoryTheory TopologicalSpace

universe u

namespace AlgebraicGeometry.Scheme.IdealSheafData

variable {X : Scheme.{u}}

/-- If the ideals of an ideal sheaf `I` on the affine opens are radical, then the closed subscheme
that `I` cuts out is reduced. -/
theorem isReduced_subscheme (I : X.IdealSheafData)
    (hI : ∀ U : X.affineOpens, (I.ideal U).IsRadical) : IsReduced I.subscheme := by
  have (i : I.subschemeCover.openCover.I₀) : IsReduced (I.subschemeCover.openCover.X i) := by
    have : _root_.IsReduced (I.subschemeCover.X i) :=
      (Ideal.isRadical_iff_quotient_reduced (I.ideal i)).mp (hI i)
    exact inferInstanceAs (IsReduced (Spec (I.subschemeCover.X i)))
  exact .of_openCover _ I.subschemeCover.openCover

/-- The closed subscheme cut out by the radical of an ideal sheaf is reduced. -/
@[ega "I 5.1.2" "more general"]
instance isReduced_subscheme_radical (I : X.IdealSheafData) : IsReduced I.radical.subscheme :=
  I.radical.isReduced_subscheme fun U ↦ by
    rw [radical_ideal]; exact Ideal.radical_isRadical _

/-- The closed subscheme cut out by the vanishing ideal sheaf of a closed subset is reduced. -/
@[ega "I 5.1.2" "reducedness",
  ega "I 5.2.1" "(b) reduced, closed case",
  ega "I 5.1.3" "more general",
  ega "I 5.5.4" "partial",
  ega "II 6.5.1" "partial",
  ega "IV 3.4.1" "partial",
  ega "IV 4.9.4" "partial", sga "3 XV 3.2" "partial", sga "6 X 1.1.2" "reducedness of Z(x)"]
instance isReduced_subscheme_vanishingIdeal (Z : Closeds X) :
    IsReduced (vanishingIdeal Z).subscheme :=
  isReduced_subscheme _ fun U ↦ by
    rw [vanishingIdeal_ideal]; exact PrimeSpectrum.isRadical_vanishingIdeal _

/-- The reduced induced closed subscheme on a closed subset `Z` has underlying set `Z`. -/
@[simp]
theorem range_subschemeι_vanishingIdeal (Z : Closeds X) :
    Set.range (vanishingIdeal Z).subschemeι = Z :=
  (range_subschemeι _).trans (coe_support_vanishingIdeal Z)

/-- A closed subscheme supported on an irreducible closed subset is irreducible. -/
theorem irreducibleSpace_subscheme (X : Scheme.{u}) (I : X.IdealSheafData)
    (hirr : IsIrreducible (Set.range I.subschemeι)) : IrreducibleSpace I.subscheme := by
  have hemb : Topology.IsEmbedding I.subschemeι.base := IsPreimmersion.isEmbedding I.subschemeι
  let h : I.subscheme ≃ₜ Set.range I.subschemeι.base := hemb.toHomeomorph
  have : IrreducibleSpace (Set.range I.subschemeι.base) := by
    rw [← isIrreducible_iff_irreducibleSpace]; exact hirr
  exact h.symm.surjective.irreducibleSpace h.symm.continuous

end AlgebraicGeometry.Scheme.IdealSheafData
