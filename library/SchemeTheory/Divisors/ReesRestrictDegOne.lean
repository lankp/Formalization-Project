/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Blowup/ReesRestrictDegOne.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.Existence
public import SchemeTheory.Divisors.ReesSheafData

/-!
# Restriction of the elements of degree one of the Rees algebra

Let `ℐ` be a quasi-coherent ideal sheaf on a scheme and `U ≤ V` affine opens. The restriction from
`V` to `U` maps sections of `ℐ` to sections of `ℐ`, and it is compatible with their inclusion in
degree one of the Rees algebra.

## Main results

* `DCAG.Blowup.reesRestrict_reesDegOne`

## References

* [Stacks Project, Tag 01NO](https://stacks.math.columbia.edu/tag/01NO)
-/

@[expose] public noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial

universe u

namespace DCAG.Blowup

variable {S : Scheme.{u}} (ℐ : S.IdealSheafData)

/-- The restriction of a section of `ℐ` to a smaller affine open is a section of `ℐ`. -/
theorem sheafRestrict_mem_ideal {U V : S.affineOpens} (h : U ≤ V) (a : ℐ.ideal V) :
    (sheafRestrict h).hom (a : Γ(S, V.1)) ∈ ℐ.ideal U := by
  rw [← ℐ.map_ideal h]
  exact Ideal.mem_map_of_mem _ a.2

/-- The restriction of Rees algebras maps the element of degree one given by a section of `ℐ` to
that given by its restriction. -/
theorem reesRestrict_reesDegOne {U V : S.affineOpens} (h : U ≤ V) (a : ℐ.ideal V) :
    reesRestrict ℐ h (reesDegOne (ℐ.ideal V) a.2)
      = reesDegOne (ℐ.ideal U) (sheafRestrict_mem_ideal ℐ h a) :=
  Subtype.ext (by rw [coe_reesRestrict, coe_reesDegOne, coe_reesDegOne, map_monomial])

end DCAG.Blowup

end
