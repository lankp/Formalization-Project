/-
From AxiomMath/Stacks (https://github.com/AxiomMath/Stacks), commit f56a316:
StacksFrontier/AlgebraicGeometry/Size/BlowupContains.lean
Released under Apache 2.0 license as described in the file LICENSE.
Changed by Pat Lank: revised to the conventions of this library; reduced to what this library needs;
names, docstrings and proofs.
-/
module

public import SchemeTheory.Divisors.Size.Blowup

/-!
# Blowups in a big fppf site

If a scheme belongs to a big fppf site, then so does the relative `Proj` of the Rees algebra of a
quasi-coherent ideal on it, since its size is not larger.

## Main results

* `AlgebraicGeometry.BigFppfSite.contains_relativeProj_reesSituation`

## References

* [Stacks Project, Tag 01OG](https://stacks.math.columbia.edu/tag/01OG)
* [Stacks Project, Tag 021R](https://stacks.math.columbia.edu/tag/021R)
* [Stacks Project, Tag 085Q](https://stacks.math.columbia.edu/tag/085Q)
-/

@[expose] public section

universe u

namespace AlgebraicGeometry.BigFppfSite

/-- If a big fppf site contains `X`, then it contains the relative `Proj` of the Rees algebra of a
quasi-coherent ideal on `X`. -/
theorem contains_relativeProj_reesSituation (B : BigFppfSite.{u}) {X : Scheme.{u}}
    (hX : B.Contains X) (ℐ : X.IdealSheafData) :
    B.Contains (DCAG.Blowup.reesSituation ℐ).relativeProj :=
  lt_of_le_of_lt (DCAG.Blowup.size_relativeProj_reesSituation_le ℐ) hX

end AlgebraicGeometry.BigFppfSite

end
