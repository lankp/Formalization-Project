/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Cohomology/InjectiveQcoh/Basic.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to the declarations that
this library needs; names of modules.
-/
module

public import Mathlib.AlgebraicGeometry.Modules.Sheaf
public import Preliminaries.Tags.StacksAttribute
public import SchemeTheory.CohomologyOfSchemes.ResolutionsAndBounds.ProductIdealSheaf

/-!
# Ideals with support in a closed subset

Let `X` be a scheme.

## Main results

* `AlgebraicGeometry.ideal_eq_top_of_le_compl_support`: the sections of a quasi-coherent ideal over
  an affine open which does not meet its support are the unit ideal.
* `AlgebraicGeometry.coe_support_openComplementIdeal`: the support of the ideal of the reduced
  complement of an open.

## References

* [Stacks Project, Tag 01QO](https://stacks.math.columbia.edu/tag/01QO)
-/

@[expose] public section

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
universe u

namespace AlgebraicGeometry

variable {X : Scheme.{u}}

/-! ### The complement of the closed subscheme attached to a sheaf of ideals -/

/-- The sections of a quasi-coherent ideal over an affine open which does not meet its support are
the unit ideal. -/
public lemma ideal_eq_top_of_le_compl_support (I : X.IdealSheafData) (V : X.affineOpens)
    (hV : (V : Set X) ⊆ ((I.support : Set X))ᶜ) : I.ideal V = ⊤ := by
  refine PrimeSpectrum.zeroLocus_empty_iff_eq_top.mp (Set.eq_empty_of_forall_notMem fun p hp => ?_)
  have himg : V.2.fromSpec p ∈
      X.zeroLocus ((I.ideal V : Ideal Γ(X, V)) : Set Γ(X, V)) ∩ (V : Set X) :=
    (V.2.fromSpec_image_zeroLocus _) ▸ ⟨p, hp, rfl⟩
  have hsupp : V.2.fromSpec p ∈ (I.support : Set X) ∩ (V : Set X) :=
    (I.coe_support_inter V) ▸ himg
  exact hV hsupp.2 hsupp.1

/-- The support of `Scheme.IdealSheafData.complementIdeal U` is the complement of `U`. -/
@[simp]
public lemma coe_support_openComplementIdeal (U : X.Opens) :
    (((Scheme.IdealSheafData.complementIdeal U).support : Closeds X) : Set X) = ((U : Set X))ᶜ :=
  Scheme.IdealSheafData.coe_support_vanishingIdeal _

end AlgebraicGeometry

end

end
